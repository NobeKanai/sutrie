#!/usr/bin/env python3
"""
Formal SMT Verification Suite for sutrie's x86-64 Plan 9 Assembly (search_amd64.s).

This verifier directly parses search_amd64.go and search_amd64.s (eliminating
manual transcription gaps) and uses the Z3 SMT solver (QF_BV / AUFBV) to prove
mathematical correctness, memory safety, ABI0 compliance, ISA tier purity, and
VZEROUPPER discipline across all 11 assembly functions.

Usage:
    python3 verification/verify_asm.py              # defaults to max(1, cpus//2) workers
    python3 verification/verify_asm.py -j 8         # run with 8 parallel worker processes
    python3 verification/verify_asm.py -j 8 -v      # verbose per-subtask progress
"""

from __future__ import annotations

import argparse
import concurrent.futures
import os
import re
import sys
import time
from dataclasses import dataclass, field
from typing import Any, Callable, Dict, List, Optional, Set, Tuple

import z3


# ---------------------------------------------------------------------------
# 1. Parser for Go assembly declarations (search_amd64.go) and Plan 9 (.s)
# ---------------------------------------------------------------------------

@dataclass
class GoFuncDecl:
    name: str
    params: List[Tuple[str, str]]
    returns: List[Tuple[str, str]]
    arg_offsets: Dict[str, Tuple[int, int]] = field(default_factory=dict)
    frame_size: int = 0


GO_TYPE_LAYOUT: Dict[str, Tuple[int, int]] = {
    "uint32": (4, 4),
    "int32": (4, 4),
    "byte": (1, 1),
    "uint8": (1, 1),
    "int": (8, 8),
    "uint64": (8, 8),
    "*byte": (8, 8),
    "*int32": (8, 8),
    "*uint64": (8, 8),
}


def align_up(offset: int, align: int) -> int:
    return (offset + align - 1) & ~(align - 1)


def parse_param_list(text: str, default_prefix: str = "ret") -> List[Tuple[str, str]]:
    text = text.strip()
    if not text:
        return []
    if " " not in text and "," not in text:
        return [(default_prefix, text)]
    parts = [p.strip() for p in text.split(",")]
    raw: List[Tuple[Optional[str], Optional[str]]] = []
    for p in parts:
        toks = p.split()
        if len(toks) == 1:
            raw.append((toks[0], None))
        elif len(toks) == 2:
            raw.append((toks[0], toks[1]))
        else:
            raise ValueError(f"Unsupported param syntax: {p!r}")
    cur_ty: Optional[str] = None
    out: List[Tuple[str, str]] = []
    for name, ty in reversed(raw):
        if ty is not None:
            cur_ty = ty
        assert cur_ty is not None and name is not None
        out.append((name, cur_ty))
    out.reverse()
    return out


def parse_go_decls(go_path: str) -> Dict[str, GoFuncDecl]:
    decls: Dict[str, GoFuncDecl] = {}
    pat = re.compile(r"^func\s+(\w+)\(([^)]*)\)\s*(.*)$")
    with open(go_path, "r", encoding="utf-8") as f:
        for line in f:
            line = line.strip()
            if not line.startswith("func ") or "{" in line:
                continue
            m = pat.match(line)
            if not m:
                continue
            name, params_s, ret_s = m.group(1), m.group(2), m.group(3).strip()
            if ret_s.startswith("(") and ret_s.endswith(")"):
                ret_s = ret_s[1:-1]
            params = parse_param_list(params_s)
            returns = parse_param_list(ret_s)
            decl = GoFuncDecl(name=name, params=params, returns=returns)
            off = 0
            for pname, pty in params:
                sz, al = GO_TYPE_LAYOUT[pty]
                off = align_up(off, al)
                decl.arg_offsets[pname] = (off, sz)
                off += sz
            if returns:
                off = align_up(off, 8)
                for rname, rty in returns:
                    sz, al = GO_TYPE_LAYOUT[rty]
                    off = align_up(off, al)
                    decl.arg_offsets[rname] = (off, sz)
                    off += sz
            decl.frame_size = off
            decls[name] = decl
    return decls


@dataclass
class AsmInsn:
    line_no: int
    op: str
    args: List[str]
    raw: str


@dataclass
class AsmFunc:
    name: str
    line_no: int
    flags: str
    local_bytes: int
    arg_bytes: int
    insns: List[AsmInsn] = field(default_factory=list)
    labels: Dict[str, int] = field(default_factory=dict)


def parse_plan9_asm(asm_path: str) -> Dict[str, AsmFunc]:
    funcs: Dict[str, AsmFunc] = {}
    cur: Optional[AsmFunc] = None
    text_pat = re.compile(r"^TEXT\s+·(\w+)\(SB\),\s*(\w+),\s*\$(\d+)-(\d+)")
    with open(asm_path, "r", encoding="utf-8") as f:
        for line_no, raw_line in enumerate(f, 1):
            code = raw_line.split("//", 1)[0].strip()
            if not code or code.startswith("#"):
                continue
            m = text_pat.match(code)
            if m:
                cur = AsmFunc(
                    name=m.group(1),
                    line_no=line_no,
                    flags=m.group(2),
                    local_bytes=int(m.group(3)),
                    arg_bytes=int(m.group(4)),
                )
                funcs[cur.name] = cur
                continue
            assert cur is not None, f"Line {line_no} outside TEXT: {raw_line}"
            if code.endswith(":"):
                lbl = code[:-1].strip()
                cur.labels[lbl] = len(cur.insns)
                continue
            parts = code.split(None, 1)
            op = parts[0]
            args = [a.strip() for a in parts[1].split(",")] if len(parts) > 1 else []
            cur.insns.append(AsmInsn(line_no=line_no, op=op, args=args, raw=code))
    return funcs


# ---------------------------------------------------------------------------
# 2. Static Structural Proofs: ABI0, Frame Pointer, ISA Purity, VZEROUPPER
# ---------------------------------------------------------------------------

ISA_CLASS: Dict[str, str] = {
    "MOVQ": "BASE", "MOVL": "BASE", "MOVBLZX": "BASE", "LEAL": "BASE", "LEAQ": "BASE",
    "ADDL": "BASE", "ADDQ": "BASE", "SUBL": "BASE", "SUBQ": "BASE",
    "INCL": "BASE", "INCQ": "BASE", "DECL": "BASE", "DECQ": "BASE",
    "ANDL": "BASE", "ANDQ": "BASE", "ORL": "BASE", "ORQ": "BASE",
    "XORL": "BASE", "XORQ": "BASE", "IMULQ": "BASE",
    "SHLL": "BASE", "SHLQ": "BASE", "SHRL": "BASE", "SHRQ": "BASE",
    "TESTL": "BASE", "TESTQ": "BASE", "CMPL": "BASE", "CMPQ": "BASE", "CMPB": "BASE",
    "BTQ": "BASE", "BSFL": "BASE", "BSFQ": "BASE",
    "JMP": "BASE", "JE": "BASE", "JZ": "BASE", "JNE": "BASE", "JNZ": "BASE",
    "JL": "BASE", "JLE": "BASE", "JGE": "BASE", "JA": "BASE", "JAE": "BASE",
    "JBE": "BASE", "JNC": "BASE", "RET": "BASE",
    "MOVD": "SSE2", "PUNPCKLBW": "SSE2", "PUNPCKLWL": "SSE2", "PSHUFD": "SSE2",
    "MOVOU": "SSE2", "PCMPEQB": "SSE2", "PMOVMSKB": "SSE2",
    "CPUID": "CPUID", "XGETBV": "XGETBV",
    "TZCNTL": "BMI1", "TZCNTQ": "BMI1",
    "PDEPQ": "BMI2",
    "VPBROADCASTB": "AVX2", "VMOVDQU": "AVX2", "VPCMPEQB": "AVX2",
    "VPMOVMSKB": "AVX2", "VZEROUPPER": "AVX2",
}

FP_OP_RE = re.compile(r"^(\w+)\+(\d+)\(FP\)$")

EXPECTED_MAX_ISA: Dict[str, Set[str]] = {
    "cpuid": {"BASE", "CPUID"},
    "xgetbv": {"BASE", "XGETBV"},
    "indexByteSSE2Asm": {"BASE", "SSE2"},
    "indexByteHybridAVX2Asm": {"BASE", "SSE2", "BMI1", "AVX2"},
    "selectPairBMI2Asm": {"BASE", "BMI1", "BMI2"},
    "searchFusedHybridAVX2BMI2Asm": {"BASE", "SSE2", "BMI1", "BMI2", "AVX2"},
    "searchFusedSSE2BMI2Asm": {"BASE", "SSE2", "BMI1", "BMI2"},
    "searchFusedNoBMI2Asm": {"BASE", "SSE2"},
    "searchPrefixFusedHybridAVX2BMI2Asm": {"BASE", "SSE2", "BMI1", "BMI2", "AVX2"},
    "searchPrefixFusedSSE2BMI2Asm": {"BASE", "SSE2", "BMI1", "BMI2"},
    "searchPrefixFusedNoBMI2Asm": {"BASE", "SSE2"},
}


def verify_static_properties(decls: Dict[str, GoFuncDecl], funcs: Dict[str, AsmFunc]) -> None:
    assert set(decls.keys()) == set(funcs.keys()), (
        f"Mismatch between Go decls and asm funcs: {set(decls.keys()) ^ set(funcs.keys())}"
    )

    for name, fn in funcs.items():
        decl = decls[name]
        assert fn.local_bytes == 0, f"{name}: expected $0 local frame, got ${fn.local_bytes}"
        assert fn.arg_bytes == decl.frame_size, (
            f"{name}: asm arg frame {fn.arg_bytes} != Go ABI0 {decl.frame_size}"
        )
        op_width = {"MOVQ": 8, "CMPQ": 8, "SUBQ": 8, "MOVL": 4, "MOVBLZX": 1}
        for ins in fn.insns:
            assert ins.op in ISA_CLASS, f"{name}:{ins.line_no}: unknown opcode {ins.op}"
            cls = ISA_CLASS[ins.op]
            assert cls in EXPECTED_MAX_ISA[name], (
                f"{name}:{ins.line_no}: opcode {ins.op} ({cls}) violates tier ISA {EXPECTED_MAX_ISA[name]}"
            )
            if ins.args:
                dst = ins.args[-1]
                if ins.op not in {"CMPL", "CMPQ", "CMPB", "TESTL", "TESTQ", "BTQ",
                                  "JMP", "JE", "JZ", "JNE", "JNZ", "JL", "JLE",
                                  "JGE", "JA", "JAE", "JBE", "JNC"}:
                    assert dst != "BP", f"{name}:{ins.line_no}: clobbers frame pointer BP!"
            for a in ins.args:
                m = FP_OP_RE.match(a)
                if m:
                    sym, off = m.group(1), int(m.group(2))
                    assert sym in decl.arg_offsets, f"{name}:{ins.line_no}: unknown FP symbol {sym}"
                    exp_off, exp_sz = decl.arg_offsets[sym]
                    assert off == exp_off, (
                        f"{name}:{ins.line_no}: {sym}+{off}(FP) != expected +{exp_off}(FP)"
                    )
                    if ins.op in op_width:
                        assert op_width[ins.op] == exp_sz, (
                            f"{name}:{ins.line_no}: {ins.op} width {op_width[ins.op]} != {sym} size {exp_sz}"
                        )

        # CFG Dataflow Proof of VZEROUPPER completeness
        n = len(fn.insns)
        dirty_in: List[Set[bool]] = [set() for _ in range(n)]
        dirty_in[0].add(False)
        worklist = [0]
        cond_jumps = {"JE", "JZ", "JNE", "JNZ", "JL", "JLE", "JGE", "JA", "JAE", "JBE", "JNC"}
        while worklist:
            idx = worklist.pop()
            ins = fn.insns[idx]
            for d in list(dirty_in[idx]):
                if ins.op == "RET":
                    assert not d, (
                        f"{name}:{ins.line_no}: RET reachable with dirty YMM upper bits (missing VZEROUPPER)!"
                    )
                    continue
                if ins.op == "VZEROUPPER":
                    d_out = False
                elif ISA_CLASS[ins.op] == "AVX2":
                    d_out = True
                else:
                    d_out = d
                succs: List[int] = []
                if ins.op == "JMP":
                    succs.append(fn.labels[ins.args[0]])
                elif ins.op in cond_jumps:
                    succs.append(fn.labels[ins.args[0]])
                    if idx + 1 < n:
                        succs.append(idx + 1)
                else:
                    if idx + 1 < n:
                        succs.append(idx + 1)
                for s in succs:
                    if d_out not in dirty_in[s]:
                        dirty_in[s].add(d_out)
                        worklist.append(s)


# ---------------------------------------------------------------------------
# 3. Exact x86-64 Bit-Vector Symbolic Execution Engine over Z3
# ---------------------------------------------------------------------------

def z3_select1_val(word: z3.BitVecRef, rank7: z3.BitVecRef) -> Tuple[z3.BitVecRef, z3.BitVecRef]:
    """
    Exact 64-bit select1(word, rank) and popcnt(word) using 7-bit running popcount.
    For any rank < popcnt(word), returns the unique bit index i in [0, 63] such that
    word[i] == 1 and popcnt(word & ((1<<i)-1)) == rank.
    """
    k = z3.BitVecVal(0, 7)
    pos = z3.BitVecVal(64, 64)
    for i in range(64):
        bi = z3.Extract(i, i, word)
        pos = z3.If(z3.And(bi == 1, k == rank7), z3.BitVecVal(i, 64), pos)
        k = k + z3.ZeroExt(6, bi)
    return pos, k


def z3_select1_byte(byte_val: z3.BitVecRef, rank3: z3.BitVecRef) -> z3.BitVecRef:
    """Exact 8-bit select1(byte_val, rank) matching sutrie.go's init() precomp table."""
    k = z3.BitVecVal(0, 4)
    pos = z3.BitVecVal(0, 8)
    for i in range(8):
        bi = z3.Extract(i, i, byte_val)
        pos = z3.If(z3.And(bi == 1, k == z3.ZeroExt(1, rank3)), z3.BitVecVal(i, 8), pos)
        k = k + z3.ZeroExt(3, bi)
    return pos


def z3_tzcnt(x: z3.BitVecRef, width: int) -> z3.BitVecRef:
    """Exact bit-vector TZCNT(x): smallest i in [0, width) with bit i == 1, else width."""
    res = z3.BitVecVal(width, width)
    for i in range(width - 1, -1, -1):
        res = z3.If(z3.Extract(i, i, x) == 1, z3.BitVecVal(i, width), res)
    return res


def z3_pdep64(src: z3.BitVecRef, mask: z3.BitVecRef) -> z3.BitVecRef:
    """Exact Intel SDM semantics of PDEP r64, r64, r64 (deposits src bits at mask positions)."""
    src_s = z3.simplify(src)
    k = z3.BitVecVal(0, 7)
    out_bits = []
    if z3.is_bv_value(src_s):
        sv = src_s.as_long()
        set_positions = [j for j in range(64) if (sv >> j) & 1]
        for i in range(64):
            mi = z3.Extract(i, i, mask)
            if len(set_positions) == 1:
                sb = z3.If(k == set_positions[0], z3.BitVecVal(1, 1), z3.BitVecVal(0, 1))
            elif set_positions:
                sb = z3.If(z3.Or([k == j for j in set_positions]), z3.BitVecVal(1, 1), z3.BitVecVal(0, 1))
            else:
                sb = z3.BitVecVal(0, 1)
            out_bits.append(z3.If(mi == 1, sb, z3.BitVecVal(0, 1)))
            k = k + z3.ZeroExt(6, mi)
    else:
        for i in range(64):
            mi = z3.Extract(i, i, mask)
            sb = z3.Extract(0, 0, z3.LShR(src_s, z3.ZeroExt(57, k)))
            out_bits.append(z3.If(mi == 1, sb, z3.BitVecVal(0, 1)))
            k = k + z3.ZeroExt(6, mi)
    return z3.Concat(*reversed(out_bits))


REG64_NAMES = {
    "AX", "BX", "CX", "DX", "SI", "DI", "BP", "SP",
    "R8", "R9", "R10", "R11", "R12", "R13", "R14", "R15",
}
REG8_TO_64 = {"AL": "AX", "BL": "BX", "CL": "CX", "DL": "DX"}
MEM_RE = re.compile(r"^(-?\d+)?\((\w+)\)(?:\((\w+)\*(\d+)\))?$")


# Optional uninterpreted hardware intrinsics mode (for compositional cut proofs)
PDEP64_UF = z3.Function("PDEP64", z3.BitVecSort(64), z3.BitVecSort(64), z3.BitVecSort(64))
TZCNT64_UF = z3.Function("TZCNT64", z3.BitVecSort(64), z3.BitVecSort(64))


@dataclass
class SymState:
    regs: Dict[str, z3.BitVecRef]
    xmm: Dict[str, z3.BitVecRef]
    ymm: Dict[str, z3.BitVecRef]
    fp: Dict[str, z3.BitVecRef]
    # mem_name -> (Z3 Array OR concrete Dict[int, BitVec] / custom lookup, elem_bytes, max_elems)
    mems: Dict[str, Tuple[Any, int, z3.BitVecRef]]
    base_addrs: Dict[int, str]
    ptr_tags: Dict[str, int] = field(default_factory=dict)
    abstract_pdep: bool = False  # If True, PDEPQ/TZCNTQ emit PDEP64_UF/TZCNT64_UF for cut-rule wiring proof
    zf: z3.BoolRef = field(default_factory=lambda: z3.BoolVal(False))
    cf: z3.BoolRef = field(default_factory=lambda: z3.BoolVal(False))
    sf_lt_signed: z3.BoolRef = field(default_factory=lambda: z3.BoolVal(False))
    sf_le_signed: z3.BoolRef = field(default_factory=lambda: z3.BoolVal(False))
    sf_ge_signed: z3.BoolRef = field(default_factory=lambda: z3.BoolVal(False))
    uf_a: z3.BoolRef = field(default_factory=lambda: z3.BoolVal(False))
    uf_ae: z3.BoolRef = field(default_factory=lambda: z3.BoolVal(False))
    uf_be: z3.BoolRef = field(default_factory=lambda: z3.BoolVal(False))
    obligations: List[Tuple[str, z3.BoolRef]] = field(default_factory=list)
    path_cond: List[z3.BoolRef] = field(default_factory=list)

    def sync_ptr_tags(self) -> None:
        for r, v in self.regs.items():
            if r not in self.ptr_tags and z3.is_bv_value(v):
                t = v.as_long() >> 48
                if t in self.base_addrs:
                    self.ptr_tags[r] = t
        for k, v in self.fp.items():
            fk = "fp:" + k
            if fk not in self.ptr_tags and z3.is_bv_value(v):
                t = v.as_long() >> 48
                if t in self.base_addrs:
                    self.ptr_tags[fk] = t

    def clone(self) -> "SymState":
        return SymState(
            regs=dict(self.regs),
            xmm=dict(self.xmm),
            ymm=dict(self.ymm),
            fp=dict(self.fp),
            mems=dict(self.mems),
            base_addrs=dict(self.base_addrs),
            ptr_tags=dict(self.ptr_tags),
            abstract_pdep=self.abstract_pdep,
            zf=self.zf, cf=self.cf,
            sf_lt_signed=self.sf_lt_signed, sf_le_signed=self.sf_le_signed,
            sf_ge_signed=self.sf_ge_signed,
            uf_a=self.uf_a, uf_ae=self.uf_ae, uf_be=self.uf_be,
            obligations=list(self.obligations),
            path_cond=list(self.path_cond),
        )


def make_base_ptr(tag_id: int) -> z3.BitVecRef:
    return z3.BitVecVal(tag_id << 48, 64)


def resolve_addr_with_tag(st: SymState, op: str) -> Tuple[Optional[int], z3.BitVecRef]:
    m_scale_only = re.match(r"^\((\w+)\*(\d+)\)$", op)
    if m_scale_only:
        idx_r, scale = m_scale_only.group(1), int(m_scale_only.group(2))
        return None, st.regs[idx_r] * z3.BitVecVal(scale, 64)
    m = MEM_RE.match(op)
    assert m, f"Cannot parse memory operand: {op!r}"
    disp = int(m.group(1)) if m.group(1) else 0
    base_reg = m.group(2)
    tag = st.ptr_tags.get(base_reg)
    base = st.regs[base_reg]
    addr = base + z3.BitVecVal(disp, 64)
    if m.group(3):
        idx = st.regs[m.group(3)]
        scale = int(m.group(4))
        addr = addr + idx * z3.BitVecVal(scale, 64)
    return tag, addr


def resolve_addr(st: SymState, op: str) -> z3.BitVecRef:
    _, addr = resolve_addr_with_tag(st, op)
    return addr


def mem_read(st: SymState, addr: z3.BitVecRef, width_bytes: int, loc: str, tag_id: Optional[int] = None) -> z3.BitVecRef:
    if tag_id is None:
        tag_bv = z3.simplify(z3.Extract(63, 48, addr))
        assert z3.is_bv_value(tag_bv), f"{loc}: symbolic pointer base tag not resolvable: {addr}"
        tag_id = tag_bv.as_long()
    mem_name = st.base_addrs[tag_id]
    backing, elem_sz, max_elems = st.mems[mem_name]
    offset = z3.simplify(addr - make_base_ptr(tag_id))
    total_bytes = max_elems * z3.BitVecVal(elem_sz, 64)
    in_bounds = z3.And(
        z3.UGE(offset, 0),
        z3.ULE(offset + z3.BitVecVal(width_bytes, 64), total_bytes),
        z3.ULE(offset, offset + z3.BitVecVal(width_bytes, 64)),
    )
    st.obligations.append((f"{loc}: mem_read({mem_name}, width={width_bytes}) in-bounds", in_bounds))

    if mem_name == "precomp" and width_bytes == 1:
        return z3_select1_byte(z3.Extract(7, 0, offset), z3.Extract(10, 8, offset))

    # Pure-BV direct map lookup avoids pulling Z3 out of QF_BV into AUFBV!
    if callable(backing):
        return backing(offset, width_bytes)

    if elem_sz == width_bytes:
        idx = z3.simplify(z3.LShR(offset, {1: 0, 4: 2, 8: 3}[elem_sz]))
        return z3.simplify(z3.Select(backing, idx))
    elif elem_sz == 1:
        bytes_list = [z3.simplify(z3.Select(backing, offset + z3.BitVecVal(i, 64))) for i in range(width_bytes)]
        return z3.Concat(*reversed(bytes_list)) if width_bytes > 1 else bytes_list[0]
    else:
        raise ValueError(f"Unsupported mem read width {width_bytes} on {mem_name} (elem_sz={elem_sz})")


def eval_src(st: SymState, op: str, width: int, loc: str) -> z3.BitVecRef:
    if op.startswith("$"):
        val = int(op[1:], 0)
        return z3.BitVecVal(val & ((1 << width) - 1), width)
    if op in REG64_NAMES:
        return z3.Extract(width - 1, 0, st.regs[op]) if width < 64 else st.regs[op]
    if op in REG8_TO_64:
        return z3.Extract(7, 0, st.regs[REG8_TO_64[op]])
    m_fp = FP_OP_RE.match(op)
    if m_fp:
        v = st.fp[m_fp.group(1)]
        return z3.Extract(width - 1, 0, v) if v.size() > width else (
            z3.ZeroExt(width - v.size(), v) if v.size() < width else v
        )
    if "(" in op:
        tag, addr = resolve_addr_with_tag(st, op)
        return mem_read(st, addr, width // 8, loc, tag)
    raise ValueError(f"{loc}: unsupported src operand {op!r}")


def write_dst(st: SymState, op: str, val: z3.BitVecRef, width: int, loc: str) -> None:
    if op in REG64_NAMES:
        if width == 32:
            st.regs[op] = z3.ZeroExt(32, z3.Extract(31, 0, val))
        elif width == 64:
            st.regs[op] = val
        else:
            raise ValueError(f"{loc}: unexpected GPR write width {width}")
        return
    m_fp = FP_OP_RE.match(op)
    if m_fp:
        st.fp[m_fp.group(1)] = val
        return
    raise ValueError(f"{loc}: unsupported dst operand {op!r}")


def set_cmp_flags(st: SymState, lhs: z3.BitVecRef, rhs: z3.BitVecRef) -> None:
    st.zf = lhs == rhs
    st.sf_lt_signed = lhs < rhs
    st.sf_le_signed = lhs <= rhs
    st.sf_ge_signed = lhs >= rhs
    st.uf_a = z3.UGT(lhs, rhs)
    st.uf_ae = z3.UGE(lhs, rhs)
    st.uf_be = z3.ULE(lhs, rhs)


def exec_insn(st: SymState, ins: AsmInsn) -> None:
    op = ins.op
    a = ins.args
    loc = f"L{ins.line_no}({ins.raw})"

    if op == "MOVQ":
        write_dst(st, a[1], eval_src(st, a[0], 64, loc), 64, loc)
        if a[1] in REG64_NAMES:
            src_tag = None
            if a[0] in REG64_NAMES:
                src_tag = st.ptr_tags.get(a[0])
            else:
                m_fp = FP_OP_RE.match(a[0])
                if m_fp:
                    src_tag = st.ptr_tags.get("fp:" + m_fp.group(1))
            if src_tag is not None:
                st.ptr_tags[a[1]] = src_tag
            else:
                st.ptr_tags.pop(a[1], None)
    elif op == "MOVL":
        write_dst(st, a[1], eval_src(st, a[0], 32, loc), 32, loc)
        if a[1] in REG64_NAMES:
            st.ptr_tags.pop(a[1], None)
    elif op == "MOVBLZX":
        v8 = eval_src(st, a[0], 8, loc)
        write_dst(st, a[1], z3.ZeroExt(24, v8), 32, loc)
    elif op == "LEAL":
        addr = resolve_addr(st, a[0])
        write_dst(st, a[1], z3.Extract(31, 0, addr), 32, loc)
    elif op == "LEAQ":
        tag, addr = resolve_addr_with_tag(st, a[0])
        write_dst(st, a[1], addr, 64, loc)
        if a[1] in REG64_NAMES:
            if tag is not None:
                st.ptr_tags[a[1]] = tag
            else:
                st.ptr_tags.pop(a[1], None)
    elif op == "ADDL":
        v = z3.simplify(eval_src(st, a[1], 32, loc) + eval_src(st, a[0], 32, loc))
        write_dst(st, a[1], v, 32, loc)
        st.zf = v == 0
    elif op == "ADDQ":
        v = z3.simplify(eval_src(st, a[1], 64, loc) + eval_src(st, a[0], 64, loc))
        write_dst(st, a[1], v, 64, loc)
        st.zf = v == 0
    elif op == "SUBL":
        lhs = eval_src(st, a[1], 32, loc)
        rhs = eval_src(st, a[0], 32, loc)
        v = z3.simplify(lhs - rhs)
        write_dst(st, a[1], v, 32, loc)
        set_cmp_flags(st, lhs, rhs)
        st.zf = v == 0
    elif op == "SUBQ":
        lhs = eval_src(st, a[1], 64, loc)
        rhs = eval_src(st, a[0], 64, loc)
        v = z3.simplify(lhs - rhs)
        write_dst(st, a[1], v, 64, loc)
        set_cmp_flags(st, lhs, rhs)
        st.zf = v == 0
    elif op == "INCL":
        v = z3.simplify(eval_src(st, a[0], 32, loc) + z3.BitVecVal(1, 32))
        write_dst(st, a[0], v, 32, loc)
        st.zf = v == 0
    elif op == "INCQ":
        v = z3.simplify(eval_src(st, a[0], 64, loc) + z3.BitVecVal(1, 64))
        write_dst(st, a[0], v, 64, loc)
        st.zf = v == 0
    elif op == "DECL":
        v = z3.simplify(eval_src(st, a[0], 32, loc) - z3.BitVecVal(1, 32))
        write_dst(st, a[0], v, 32, loc)
        st.zf = v == 0
    elif op == "DECQ":
        v = z3.simplify(eval_src(st, a[0], 64, loc) - z3.BitVecVal(1, 64))
        write_dst(st, a[0], v, 64, loc)
        st.zf = v == 0
    elif op == "ANDL":
        v = eval_src(st, a[1], 32, loc) & eval_src(st, a[0], 32, loc)
        write_dst(st, a[1], v, 32, loc)
        st.zf = v == 0
    elif op == "ANDQ":
        v = eval_src(st, a[1], 64, loc) & eval_src(st, a[0], 64, loc)
        write_dst(st, a[1], v, 64, loc)
        st.zf = v == 0
    elif op == "ORL":
        v = eval_src(st, a[1], 32, loc) | eval_src(st, a[0], 32, loc)
        write_dst(st, a[1], v, 32, loc)
        st.zf = v == 0
    elif op == "ORQ":
        v = eval_src(st, a[1], 64, loc) | eval_src(st, a[0], 64, loc)
        write_dst(st, a[1], v, 64, loc)
        st.zf = v == 0
    elif op == "XORL":
        v = eval_src(st, a[1], 32, loc) ^ eval_src(st, a[0], 32, loc)
        write_dst(st, a[1], v, 32, loc)
        st.zf = v == 0
    elif op == "XORQ":
        v = eval_src(st, a[1], 64, loc) ^ eval_src(st, a[0], 64, loc)
        write_dst(st, a[1], v, 64, loc)
        st.zf = v == 0
    elif op == "IMULQ":
        v = eval_src(st, a[1], 64, loc) * eval_src(st, a[0], 64, loc)
        write_dst(st, a[1], v, 64, loc)
    elif op == "SHLL":
        cnt = z3.simplify(z3.ZeroExt(24, eval_src(st, a[0], 8, loc)) & z3.BitVecVal(31, 32))
        v = z3.simplify(eval_src(st, a[1], 32, loc) << cnt)
        write_dst(st, a[1], v, 32, loc)
    elif op == "SHLQ":
        cnt = z3.simplify(z3.ZeroExt(56, eval_src(st, a[0], 8, loc)) & z3.BitVecVal(63, 64))
        v = z3.simplify(eval_src(st, a[1], 64, loc) << cnt)
        write_dst(st, a[1], v, 64, loc)
    elif op == "SHRL":
        cnt = z3.simplify(z3.ZeroExt(24, eval_src(st, a[0], 8, loc)) & z3.BitVecVal(31, 32))
        v = z3.simplify(z3.LShR(eval_src(st, a[1], 32, loc), cnt))
        write_dst(st, a[1], v, 32, loc)
    elif op == "SHRQ":
        cnt = z3.simplify(z3.ZeroExt(56, eval_src(st, a[0], 8, loc)) & z3.BitVecVal(63, 64))
        v = z3.simplify(z3.LShR(eval_src(st, a[1], 64, loc), cnt))
        write_dst(st, a[1], v, 64, loc)
    elif op == "TESTL":
        v = eval_src(st, a[0], 32, loc) & eval_src(st, a[1], 32, loc)
        st.zf = v == 0
    elif op == "TESTQ":
        v = eval_src(st, a[0], 64, loc) & eval_src(st, a[1], 64, loc)
        st.zf = v == 0
    elif op == "CMPL":
        set_cmp_flags(st, eval_src(st, a[0], 32, loc), eval_src(st, a[1], 32, loc))
    elif op == "CMPQ":
        set_cmp_flags(st, eval_src(st, a[0], 64, loc), eval_src(st, a[1], 64, loc))
    elif op == "CMPB":
        set_cmp_flags(st, eval_src(st, a[0], 8, loc), eval_src(st, a[1], 8, loc))
    elif op == "BTQ":
        assert a[1] in REG64_NAMES, f"{loc}: BTQ destination must be GPR"
        bit_idx = eval_src(st, a[0], 64, loc) & z3.BitVecVal(63, 64)
        word = eval_src(st, a[1], 64, loc)
        st.cf = z3.Extract(0, 0, z3.LShR(word, bit_idx)) == 1
    elif op == "BSFL":
        src = eval_src(st, a[0], 32, loc)
        st.obligations.append((f"{loc}: BSFL operand != 0", src != 0))
        write_dst(st, a[1], z3_tzcnt(src, 32), 32, loc)
    elif op == "BSFQ":
        src = eval_src(st, a[0], 64, loc)
        st.obligations.append((f"{loc}: BSFQ operand != 0", src != 0))
        write_dst(st, a[1], z3_tzcnt(src, 64), 64, loc)
    elif op == "TZCNTL":
        src = eval_src(st, a[0], 32, loc)
        write_dst(st, a[1], z3_tzcnt(src, 32), 32, loc)
    elif op == "TZCNTQ":
        src = eval_src(st, a[0], 64, loc)
        res = TZCNT64_UF(src) if st.abstract_pdep else z3_tzcnt(src, 64)
        write_dst(st, a[1], res, 64, loc)
    elif op == "PDEPQ":
        mask = eval_src(st, a[0], 64, loc)
        src = eval_src(st, a[1], 64, loc)
        res = PDEP64_UF(src, mask) if st.abstract_pdep else z3_pdep64(src, mask)
        write_dst(st, a[2], res, 64, loc)
    elif op == "MOVD":
        v32 = eval_src(st, a[0], 32, loc)
        st.xmm[a[1]] = z3.ZeroExt(96, v32)
    elif op == "PUNPCKLBW":
        x, y = st.xmm[a[1]], st.xmm[a[0]]
        lanes = []
        for i in range(8):
            lanes.append(z3.Extract(8 * i + 7, 8 * i, x))
            lanes.append(z3.Extract(8 * i + 7, 8 * i, y))
        st.xmm[a[1]] = z3.Concat(*reversed(lanes))
    elif op == "PUNPCKLWL":
        x, y = st.xmm[a[1]], st.xmm[a[0]]
        lanes = []
        for i in range(4):
            lanes.append(z3.Extract(16 * i + 15, 16 * i, x))
            lanes.append(z3.Extract(16 * i + 15, 16 * i, y))
        st.xmm[a[1]] = z3.Concat(*reversed(lanes))
    elif op == "PSHUFD":
        imm = int(a[0][1:], 0)
        src = st.xmm[a[1]]
        dwords = [z3.Extract(32 * i + 31, 32 * i, src) for i in range(4)]
        out = [dwords[(imm >> (2 * i)) & 3] for i in range(4)]
        st.xmm[a[2]] = z3.Concat(*reversed(out))
    elif op == "MOVOU":
        st.xmm[a[1]] = eval_src(st, a[0], 128, loc)
    elif op == "PCMPEQB":
        s, d = st.xmm[a[0]], st.xmm[a[1]]
        lanes = [
            z3.If(z3.Extract(8 * i + 7, 8 * i, s) == z3.Extract(8 * i + 7, 8 * i, d),
                  z3.BitVecVal(0xFF, 8), z3.BitVecVal(0, 8))
            for i in range(16)
        ]
        st.xmm[a[1]] = z3.Concat(*reversed(lanes))
    elif op == "PMOVMSKB":
        x = st.xmm[a[0]]
        bits_l = [z3.Extract(8 * i + 7, 8 * i + 7, x) for i in range(16)]
        write_dst(st, a[1], z3.ZeroExt(16, z3.Concat(*reversed(bits_l))), 32, loc)
    elif op == "VPBROADCASTB":
        b0 = z3.Extract(7, 0, st.xmm[a[0]])
        st.ymm[a[1]] = z3.Concat(*([b0] * 32))
    elif op == "VMOVDQU":
        st.ymm[a[1]] = eval_src(st, a[0], 256, loc)
    elif op == "VPCMPEQB":
        s1, s2 = st.ymm[a[0]], st.ymm[a[1]]
        lanes = [
            z3.If(z3.Extract(8 * i + 7, 8 * i, s1) == z3.Extract(8 * i + 7, 8 * i, s2),
                  z3.BitVecVal(0xFF, 8), z3.BitVecVal(0, 8))
            for i in range(32)
        ]
        st.ymm[a[2]] = z3.Concat(*reversed(lanes))
    elif op == "VPMOVMSKB":
        y = st.ymm[a[0]]
        bits_l = [z3.Extract(8 * i + 7, 8 * i + 7, y) for i in range(32)]
        write_dst(st, a[1], z3.Concat(*reversed(bits_l)), 32, loc)
    elif op == "VZEROUPPER":
        pass
    else:
        raise ValueError(f"{loc}: unhandled opcode {op}")


def branch_cond(st: SymState, op: str) -> z3.BoolRef:
    if op in ("JE", "JZ"):
        return st.zf
    if op in ("JNE", "JNZ"):
        return z3.Not(st.zf)
    if op == "JL":
        return st.sf_lt_signed
    if op == "JLE":
        return st.sf_le_signed
    if op == "JGE":
        return st.sf_ge_signed
    if op == "JA":
        return st.uf_a
    if op == "JAE":
        return st.uf_ae
    if op == "JBE":
        return st.uf_be
    if op == "JNC":
        return z3.Not(st.cf)
    raise ValueError(f"Unknown branch op: {op}")


def make_solver(pure_bv: bool = False) -> z3.Solver:
    return z3.SolverFor("QF_BV") if pure_bv else z3.Solver()


def prove_unsat(solver: z3.Solver, prop_name: str, extra: Optional[z3.BoolRef] = None) -> None:
    solver.push()
    if extra is not None:
        solver.add(extra)
    res = solver.check()
    if res != z3.unsat:
        m = solver.model() if res == z3.sat else None
        solver.pop()
        raise AssertionError(f"PROOF FAILED for {prop_name}: result={res}, counterexample={m}")
    solver.pop()


def check_obligations(st: SymState, base_assumptions: List[z3.BoolRef], context: str, pure_bv: bool = False) -> None:
    s = make_solver(pure_bv)
    s.add(*base_assumptions)
    s.add(*st.path_cond)
    for desc, obl in st.obligations:
        prove_unsat(s, f"{context} :: obligation [{desc}]", z3.Not(obl))


def run_symbolic_paths(
    fn: AsmFunc,
    init_state: SymState,
    base_assumptions: List[z3.BoolRef],
    start_pc: int = 0,
    stop_pcs: Optional[Set[int]] = None,
    max_steps: int = 500,
    pure_bv: bool = False,
    covered: Optional[Set[int]] = None,
) -> List[Tuple[int, SymState]]:
    stop_pcs = stop_pcs or set()
    init_state.sync_ptr_tags()
    finished: List[Tuple[int, SymState]] = []
    work: List[Tuple[int, SymState, int]] = [(start_pc, init_state, 0)]
    cond_jumps = {"JE", "JZ", "JNE", "JNZ", "JL", "JLE", "JGE", "JA", "JAE", "JBE", "JNC"}

    while work:
        pc, st, steps = work.pop()
        while True:
            if pc in stop_pcs:
                finished.append((pc, st))
                break
            assert steps < max_steps, f"{fn.name}: symbolic execution exceeded {max_steps} steps at pc={pc}"
            ins = fn.insns[pc]
            if covered is not None:
                covered.add(pc)
            if ins.op == "RET":
                finished.append((pc, st))
                break
            if ins.op == "JMP":
                pc = fn.labels[ins.args[0]]
                steps += 1
                continue
            if ins.op in cond_jumps:
                cond = z3.simplify(branch_cond(st, ins.op))
                target = fn.labels[ins.args[0]]
                if z3.is_true(cond):
                    pc = target
                    steps += 1
                    continue
                if z3.is_false(cond):
                    pc = pc + 1
                    steps += 1
                    continue
                s = make_solver(pure_bv)
                s.add(*base_assumptions)
                s.add(*st.path_cond)
                t_sat = s.check(cond) == z3.sat
                f_sat = s.check(z3.Not(cond)) == z3.sat
                if t_sat and f_sat:
                    st_t = st.clone()
                    st_t.path_cond.append(cond)
                    work.append((target, st_t, steps + 1))
                    st.path_cond.append(z3.Not(cond))
                    pc = pc + 1
                    steps += 1
                    continue
                elif t_sat:
                    st.path_cond.append(cond)
                    pc = target
                    steps += 1
                    continue
                elif f_sat:
                    st.path_cond.append(z3.Not(cond))
                    pc = pc + 1
                    steps += 1
                    continue
                else:
                    break
            exec_insn(st, ins)
            pc += 1
            steps += 1
    return finished


def fresh_regs() -> Dict[str, z3.BitVecRef]:
    return {r: z3.BitVecVal(0, 64) for r in REG64_NAMES}


def make_bv_mem_lookup(entries: List[Tuple[z3.BitVecRef, z3.BitVecRef]], elem_sz: int, default_bits: int):
    """
    Pure-QF_BV memory accessor for small symbolic maps (avoids AUFBV array theory
    entirely so Z3 bit-blasts orders of magnitude faster!).
    """
    shift = {1: 0, 4: 2, 8: 3}[elem_sz]

    def lookup(offset: z3.BitVecRef, width_bytes: int) -> z3.BitVecRef:
        assert width_bytes == elem_sz
        idx = z3.simplify(z3.LShR(offset, shift))
        # Fast syntactic exact-match check (eliminates ITEs completely!)
        for k, v in entries:
            if z3.eq(idx, z3.simplify(k)):
                return v
        res = z3.BitVecVal(0, default_bits)
        for k, v in reversed(entries):
            res = z3.If(idx == k, v, res)
        return res

    return lookup


# ---------------------------------------------------------------------------
# 4. Parallelizable Worker Tasks (top-level functions for Windows spawn safety)
# ---------------------------------------------------------------------------

def _load_funcs(repo_root: str) -> Tuple[Dict[str, GoFuncDecl], Dict[str, AsmFunc]]:
    go_path = os.path.join(repo_root, "search_amd64.go")
    asm_path = os.path.join(repo_root, "search_amd64.s")
    return parse_go_decls(go_path), parse_plan9_asm(asm_path)


# Type alias for worker return: (summary_message, {func_name: set_of_executed_pcs})
TaskResult = Tuple[str, Dict[str, Set[int]]]


def task_static_and_precomp(repo_root: str) -> TaskResult:
    decls, funcs = _load_funcs(repo_root)
    verify_static_properties(decls, funcs)
    for b in range(256):
        rank = 0
        for bit in range(8):
            if b & (1 << bit):
                val = z3.simplify(z3_select1_byte(z3.BitVecVal(b, 8), z3.BitVecVal(rank, 3)))
                assert val.as_long() == bit
                rank += 1
    return ("Proof 1-4: ABI0 layout, BP preservation, ISA tier purity, CFG VZEROUPPER, 2048-entry precomp", {})


def _find_insn_pc(fn: AsmFunc, start_pc: int, op: str) -> int:
    for pc in range(start_pc, len(fn.insns)):
        if fn.insns[pc].op == op:
            return pc
    raise ValueError(f"{fn.name}: opcode {op} not found after pc={start_pc}")


def _assert_regs_preserved(s: z3.Solver, end_st: SymState, saved: Dict[str, z3.BitVecRef], ctx: str) -> None:
    for r, orig_v in saved.items():
        prove_unsat(s, f"{ctx}: live register {r} preserved across cut", end_st.regs[r] != orig_v)


def _fresh_fused_live_regs(prefix: str) -> Dict[str, z3.BitVecRef]:
    """Symbolic sentinel values for live registers carried across fused loop cuts."""
    return {
        "R8": z3.BitVec(f"{prefix}_live_R8", 64),
        "R9": z3.BitVec(f"{prefix}_live_R9", 64),
        "R10": z3.BitVec(f"{prefix}_live_R10", 64),
        "R11": z3.BitVec(f"{prefix}_live_R11", 64),
        "R14": z3.BitVec(f"{prefix}_live_R14", 64),
        "R15": z3.BitVec(f"{prefix}_live_R15", 64),
        "BX": z3.BitVec(f"{prefix}_live_BX", 64),
    }


def task_prove_fused_prologues(repo_root: str) -> TaskResult:
    """
    Prove all 6 fused function prologues (pc=0 -> *_char_loop and sLen == 0 -> RET):
      - Every ABI0 argument loads into the exact expected GPR
      - Search functions initialize BX = -1 and return (-1, fc, ac) when sLen == 0
      - SearchPrefix functions initialize ret = 0, compute R15 = sPtr + sLen, and return 0 when sLen == 0
    """
    _, funcs = _load_funcs(repo_root)
    cov_all: Dict[str, Set[int]] = {}

    search_prologues = [
        ("searchFusedHybridAVX2BMI2Asm", "sfh_char_loop"),
        ("searchFusedSSE2BMI2Asm", "sfs_char_loop"),
        ("searchFusedNoBMI2Asm", "nb_char_loop"),
    ]
    for fname, loop_lbl in search_prologues:
        fn = funcs[fname]
        cov: Set[int] = set()
        nodes_p = z3.BitVec(f"{fname}_p_nodes", 64)
        bits_p = z3.BitVec(f"{fname}_p_bits", 64)
        ranks_p = z3.BitVec(f"{fname}_p_ranks", 64)
        sl_p = z3.BitVec(f"{fname}_p_sl", 64)
        fc = z3.BitVec(f"{fname}_p_fc", 32)
        ac = z3.BitVec(f"{fname}_p_ac", 32)
        s_p = z3.BitVec(f"{fname}_p_s", 64)
        s_len = z3.BitVec(f"{fname}_p_slen", 64)

        st = SymState(
            regs=fresh_regs(), xmm={}, ymm={},
            fp={
                "nodes": nodes_p, "bits": bits_p, "ranks": ranks_p, "sl": sl_p,
                "firstChild": fc, "afterLastChild": ac, "sPtr": s_p, "sLen": s_len,
            },
            mems={}, base_addrs={},
        )
        assump = [s_len >= 0, s_len < (1 << 30)]
        loop_pc = fn.labels[loop_lbl]
        paths = run_symbolic_paths(fn, st, assump, start_pc=0, stop_pcs={loop_pc}, pure_bv=True, covered=cov)
        assert len(paths) == 2, f"{fname} prologue: expected 2 paths (sLen==0, sLen>0), got {len(paths)}"
        for end_pc, end_st in paths:
            s = make_solver(pure_bv=True)
            s.add(*assump, *end_st.path_cond)
            if end_pc == loop_pc:
                prove_unsat(s, f"{fname} prologue: enters loop iff sLen != 0", s_len == 0)
                prove_unsat(s, f"{fname} prologue: R8 == nodes", end_st.regs["R8"] != nodes_p)
                prove_unsat(s, f"{fname} prologue: R9 == bits", end_st.regs["R9"] != bits_p)
                prove_unsat(s, f"{fname} prologue: R10 == ranks", end_st.regs["R10"] != ranks_p)
                prove_unsat(s, f"{fname} prologue: R11 == sl", end_st.regs["R11"] != sl_p)
                prove_unsat(s, f"{fname} prologue: R12 == fc", end_st.regs["R12"] != z3.ZeroExt(32, fc))
                prove_unsat(s, f"{fname} prologue: R13 == ac", end_st.regs["R13"] != z3.ZeroExt(32, ac))
                prove_unsat(s, f"{fname} prologue: R14 == sPtr", end_st.regs["R14"] != s_p)
                prove_unsat(s, f"{fname} prologue: R15 == sLen", end_st.regs["R15"] != s_len)
                prove_unsat(s, f"{fname} prologue: BX == -1", z3.Extract(31, 0, end_st.regs["BX"]) != z3.BitVecVal(-1 & 0xFFFFFFFF, 32))
            else:
                prove_unsat(s, f"{fname} prologue: early RET iff sLen == 0", s_len != 0)
                prove_unsat(s, f"{fname} prologue: outNode == -1", end_st.fp["outNode"] != z3.BitVecVal(-1 & 0xFFFFFFFF, 32))
                prove_unsat(s, f"{fname} prologue: outFirst == fc", end_st.fp["outFirst"] != fc)
                prove_unsat(s, f"{fname} prologue: outAfter == ac", end_st.fp["outAfter"] != ac)
        cov_all[fname] = cov

    prefix_prologues = [
        ("searchPrefixFusedHybridAVX2BMI2Asm", "sph_char_loop"),
        ("searchPrefixFusedSSE2BMI2Asm", "sps_char_loop"),
        ("searchPrefixFusedNoBMI2Asm", "spnb_char_loop"),
    ]
    for fname, loop_lbl in prefix_prologues:
        fn = funcs[fname]
        cov = set()
        nodes_p = z3.BitVec(f"{fname}_p_nodes", 64)
        bits_p = z3.BitVec(f"{fname}_p_bits", 64)
        ranks_p = z3.BitVec(f"{fname}_p_ranks", 64)
        sl_p = z3.BitVec(f"{fname}_p_sl", 64)
        fc = z3.BitVec(f"{fname}_p_fc", 32)
        ac = z3.BitVec(f"{fname}_p_ac", 32)
        s_p = z3.BitVec(f"{fname}_p_s", 64)
        s_len = z3.BitVec(f"{fname}_p_slen", 64)

        st = SymState(
            regs=fresh_regs(), xmm={}, ymm={},
            fp={
                "nodes": nodes_p, "bits": bits_p, "ranks": ranks_p, "sl": sl_p,
                "firstChild": fc, "afterLastChild": ac, "sPtr": s_p, "sLen": s_len,
            },
            mems={}, base_addrs={},
        )
        assump = [s_len >= 0, s_len < (1 << 30)]
        loop_pc = fn.labels[loop_lbl]
        paths = run_symbolic_paths(fn, st, assump, start_pc=0, stop_pcs={loop_pc}, pure_bv=True, covered=cov)
        assert len(paths) == 2
        for end_pc, end_st in paths:
            s = make_solver(pure_bv=True)
            s.add(*assump, *end_st.path_cond)
            prove_unsat(s, f"{fname} prologue: ret initialized to 0", end_st.fp["ret"] != 0)
            if end_pc == loop_pc:
                prove_unsat(s, f"{fname} prologue: enters loop iff sLen != 0", s_len == 0)
                prove_unsat(s, f"{fname} prologue: R8 == nodes", end_st.regs["R8"] != nodes_p)
                prove_unsat(s, f"{fname} prologue: R9 == bits", end_st.regs["R9"] != bits_p)
                prove_unsat(s, f"{fname} prologue: R10 == ranks", end_st.regs["R10"] != ranks_p)
                prove_unsat(s, f"{fname} prologue: R11 == sl", end_st.regs["R11"] != sl_p)
                prove_unsat(s, f"{fname} prologue: R12 == fc", end_st.regs["R12"] != z3.ZeroExt(32, fc))
                prove_unsat(s, f"{fname} prologue: R13 == ac", end_st.regs["R13"] != z3.ZeroExt(32, ac))
                prove_unsat(s, f"{fname} prologue: R14 == sPtr", end_st.regs["R14"] != s_p)
                prove_unsat(s, f"{fname} prologue: R15 == sPtr + sLen", end_st.regs["R15"] != s_p + s_len)
            else:
                prove_unsat(s, f"{fname} prologue: early RET iff sLen == 0", s_len != 0)
        cov_all[fname] = cov

    return ("Fused prologues (all 6 funcs: ABI0 register binding & sLen==0 exit)", cov_all)


def z3_popcnt8(b: z3.BitVecRef) -> z3.BitVecRef:
    return z3.Sum([z3.ZeroExt(7, z3.Extract(i, i, b)) for i in range(8)])


def task_prove_bmi2_word_select_and_nextbit(args: Tuple[str, str, str, str, str, str, str, str, str, str, int, int]) -> TaskResult:
    """
    Compositional proof for a BMI2 function on bit slice [b_start, b_end):
      - Lemma A (b_start == 0): PDEPQ + TZCNTQ operand wiring + live-register preservation.
      - Lemma B (all b1 in [b_start, b_end)): Exact QF_BV next-bit proof over ALL 2^64 words,
        including fp["p2"] verification for selectPairBMI2Asm, live-register preservation,
        and a 2-word zero-skip loopback proof when b1 == 63!
    """
    (repo_root, fname, found_lbl, next_lbl, bits_r, ranks_r, nth_r, p1_r, p2_r, bit1_r, b_start, b_end) = args
    _, funcs = _load_funcs(repo_root)
    fn = funcs[fname]
    cov: Set[int] = set()
    is_fused = fname != "selectPairBMI2Asm"

    found_pc = fn.labels[found_lbl]
    next_pc = fn.labels[next_lbl]
    cut_pc = _find_insn_pc(fn, found_pc, "SHRQ")
    stop_after_next = {l_pc for l_name, l_pc in fn.labels.items() if l_name.endswith("have_pair")}

    # --- Lemma A: Universal operand & wiring proof for PDEPQ + TZCNTQ (all words & rem in 0..63) ---
    if b_start == 0:
        word = z3.BitVec(f"{fname}_w_all", 64)
        rem = z3.BitVec(f"{fname}_rem_all", 8)
        word_idx = z3.BitVec(f"{fname}_l_all", 32)
        base_rank = z3.BitVec(f"{fname}_br_all", 32)
        nth = base_rank + z3.ZeroExt(24, rem) + 1
        idx64 = z3.ZeroExt(32, word_idx)

        bits_mem = make_bv_mem_lookup([(idx64, word)], 8, 64)
        ranks_mem = make_bv_mem_lookup([(idx64, base_rank)], 4, 32)
        st = SymState(
            regs=fresh_regs(), xmm={}, ymm={}, fp={},
            mems={"bits": (bits_mem, 8, idx64 + 2), "ranks": (ranks_mem, 4, idx64 + 2)},
            base_addrs={1: "bits", 2: "ranks"},
            abstract_pdep=True,
        )
        saved_live: Dict[str, z3.BitVecRef] = {}
        if is_fused:
            live = _fresh_fused_live_regs(f"{fname}_la")
            for r in ("R8", "R11", "R14", "R15", "BX"):
                st.regs[r] = live[r]
                saved_live[r] = live[r]
        st.regs[bits_r] = make_base_ptr(1)
        st.regs[ranks_r] = make_base_ptr(2)
        st.regs["SI"] = idx64
        st.regs[nth_r] = z3.ZeroExt(32, nth)
        if is_fused:
            saved_live[bits_r] = st.regs[bits_r]
            saved_live[ranks_r] = st.regs[ranks_r]

        assumptions = [z3.ULT(word_idx, 1 << 25), z3.ULT(rem, 64)]
        paths = run_symbolic_paths(fn, st, assumptions, start_pc=found_pc, stop_pcs={cut_pc}, pure_bv=False, covered=cov)
        assert len(paths) == 1
        _, end_st = paths[0]
        check_obligations(end_st, assumptions, f"{fname}@LemmaA", pure_bv=False)
        s = z3.Solver()
        s.add(*assumptions, *end_st.path_cond)

        expected_bit1 = TZCNT64_UF(PDEP64_UF(z3.BitVecVal(1, 64) << z3.ZeroExt(56, rem), word))
        prove_unsat(s, f"{fname}: bit1 == TZCNT64(PDEP64(1<<rem, word))",
                    end_st.regs[bit1_r] != expected_bit1)
        expected_p1 = z3.ZeroExt(32, (word_idx << 6) + z3.Extract(31, 0, expected_bit1))
        prove_unsat(s, f"{fname}: p1 == (l<<6)+bit1", end_st.regs[p1_r] != expected_p1)
        if fname == "selectPairBMI2Asm":
            prove_unsat(s, f"{fname}: p1 FP return slot exact",
                        end_st.fp["p1"] != z3.Extract(31, 0, expected_p1))
        if is_fused:
            _assert_regs_preserved(s, end_st, saved_live, f"{fname}@LemmaA")

    # --- Lemma B: Exact QF_BV next-bit proof for all b1 in [b_start, b_end) and ALL 2^64 words ---
    word_reg = "R11" if fname == "selectPairBMI2Asm" else "AX"
    for b1 in range(b_start, b_end):
        word = z3.BitVec(f"{fname}_wb_{b1}", 64)
        word_next = z3.BitVec(f"{fname}_wnb_{b1}", 64)
        word_idx = z3.BitVec(f"{fname}_lb_{b1}", 32)
        idx64 = z3.ZeroExt(32, word_idx)
        bits_mem = make_bv_mem_lookup([(idx64, word), (idx64 + 1, word_next)], 8, 64)

        st = SymState(
            regs=fresh_regs(), xmm={}, ymm={}, fp={},
            mems={"bits": (bits_mem, 8, idx64 + 2)},
            base_addrs={1: "bits"},
        )
        saved_live = {}
        if is_fused:
            live = _fresh_fused_live_regs(f"{fname}_lb_{b1}")
            for r in ("R8", "R10", "R11", "R14", "R15", "BX"):
                st.regs[r] = live[r]
                saved_live[r] = live[r]
        st.regs[bits_r] = make_base_ptr(1)
        if is_fused:
            saved_live[bits_r] = st.regs[bits_r]
        st.regs["SI"] = idx64
        st.regs[word_reg] = word
        if fname == "selectPairBMI2Asm":
            st.regs["R13"] = word
        st.regs[bit1_r] = z3.BitVecVal(b1, 64)
        p1_val = z3.ZeroExt(32, word_idx << 6) + z3.BitVecVal(b1, 64)
        st.regs[p1_r] = p1_val

        assumptions = [z3.ULT(word_idx, (1 << 25) - 2), z3.Extract(b1, b1, word) == 1, word_next != 0]
        if b1 == 63:
            has_higher = z3.BoolVal(False)
            next_bit_in_word = z3.BitVecVal(64, 64)
        else:
            has_higher = z3.Or(*[z3.Extract(j, j, word) == 1 for j in range(b1 + 1, 64)])
            next_bit_in_word = z3.BitVecVal(64, 64)
            for j in range(63, b1, -1):
                next_bit_in_word = z3.If(z3.Extract(j, j, word) == 1, z3.BitVecVal(j, 64), next_bit_in_word)

        stop_pcs = {next_pc} | stop_after_next
        paths = run_symbolic_paths(fn, st, assumptions, start_pc=cut_pc, stop_pcs=stop_pcs, pure_bv=True, covered=cov)
        expected_paths = 1 if b1 == 63 else 2
        assert len(paths) == expected_paths, f"{fname} b1={b1}: got {len(paths)} paths"

        for end_pc, end_st in paths:
            check_obligations(end_st, assumptions, f"{fname}(b1={b1})@LemmaB", pure_bv=True)
            s = make_solver(pure_bv=True)
            s.add(*assumptions, *end_st.path_cond)
            if end_pc == next_pc:
                prove_unsat(s, f"{fname}(b1={b1}): jumps to next_word iff no higher bit", has_higher)
                paths2 = run_symbolic_paths(fn, end_st, assumptions, start_pc=end_pc, stop_pcs=stop_after_next, pure_bv=True, covered=cov)
                assert len(paths2) == 1
                _, st2 = paths2[0]
                check_obligations(st2, assumptions, f"{fname}(b1={b1})@next_word", pure_bv=True)
                s2 = make_solver(pure_bv=True)
                s2.add(*assumptions, *st2.path_cond)
                exp_p2 = z3.ZeroExt(32, (word_idx + 1) << 6) + z3_tzcnt(word_next, 64)
                prove_unsat(s2, f"{fname}(b1={b1}): next_word p2 exact", st2.regs[p2_r] != exp_p2)
                if fname == "selectPairBMI2Asm":
                    prove_unsat(s2, f"{fname}(b1={b1}): next_word fp[p2] exact",
                                st2.fp["p2"] != z3.Extract(31, 0, exp_p2))
                if is_fused:
                    _assert_regs_preserved(s2, st2, saved_live, f"{fname}(b1={b1})@next_word")
            else:
                prove_unsat(s, f"{fname}(b1={b1}): stays in same word iff higher bit set", z3.Not(has_higher))
                exp_p2 = z3.ZeroExt(32, word_idx << 6) + next_bit_in_word
                prove_unsat(s, f"{fname}(b1={b1}): same-word p2 exact", end_st.regs[p2_r] != exp_p2)
                if fname == "selectPairBMI2Asm":
                    prove_unsat(s, f"{fname}(b1={b1}): same-word fp[p2] exact",
                                end_st.fp["p2"] != z3.Extract(31, 0, exp_p2))
                if is_fused:
                    _assert_regs_preserved(s, end_st, saved_live, f"{fname}(b1={b1})@same_word")

        # Multi-word zero-skip loopback proof (b1 == 63: bits[l+1] == 0, bits[l+2] != 0)
        if b1 == 63:
            word_z2 = z3.BitVec(f"{fname}_wn2", 64)
            bits_mem2 = make_bv_mem_lookup([(idx64, word), (idx64 + 1, z3.BitVecVal(0, 64)), (idx64 + 2, word_z2)], 8, 64)
            st_z = SymState(
                regs=fresh_regs(), xmm={}, ymm={}, fp={},
                mems={"bits": (bits_mem2, 8, idx64 + 3)},
                base_addrs={1: "bits"},
            )
            st_z.regs[bits_r] = make_base_ptr(1)
            st_z.regs["SI"] = idx64
            st_z.regs[p1_r] = p1_val
            assump_z = [z3.ULT(word_idx, (1 << 25) - 3), word_z2 != 0]
            paths_z = run_symbolic_paths(fn, st_z, assump_z, start_pc=next_pc, stop_pcs=stop_after_next, pure_bv=True, covered=cov)
            assert len(paths_z) == 1
            _, st_z2 = paths_z[0]
            check_obligations(st_z2, assump_z, f"{fname}@next_word_2skip", pure_bv=True)
            sz = make_solver(pure_bv=True)
            sz.add(*assump_z, *st_z2.path_cond)
            exp_p2_2 = z3.ZeroExt(32, (word_idx + 2) << 6) + z3_tzcnt(word_z2, 64)
            prove_unsat(sz, f"{fname}: 2-word zero-skip p2 exact", st_z2.regs[p2_r] != exp_p2_2)
            if fname == "selectPairBMI2Asm":
                prove_unsat(sz, f"{fname}: 2-word zero-skip fp[p2] exact",
                            st_z2.fp["p2"] != z3.Extract(31, 0, exp_p2_2))

    return (f"BMI2 PDEP+TZCNT wiring & next-bit: {fname} bits [{b_start}..{b_end-1}] (∀2^64 words)", {fname: cov})


def task_prove_broadword_select_and_nextbit(args: Tuple[str, str, str, str, str, int, int]) -> TaskResult:
    """
    4-Stage Compositional QF_BV proof for Tier-C No-BMI2 Broadword select64 + BSFQ next-bit
    with live-register preservation and 2-word zero-skip loopback proof.
    """
    repo_root, fname, found_lbl, next_lbl, have_lbl, b_start, b_end = args
    _, funcs = _load_funcs(repo_root)
    fn = funcs[fname]
    cov: Set[int] = set()

    found_pc = fn.labels[found_lbl]
    next_pc = fn.labels[next_lbl]
    have_pc = fn.labels[have_lbl]

    imul1_pc = _find_insn_pc(fn, found_pc, "IMULQ")
    cut_pc = -1
    for pc in range(imul1_pc + 1, next_pc):
        ins = fn.insns[pc]
        if ins.op == "SHRQ" and ins.args == ["$1", "R12"]:
            cut_pc = pc - 1
            break
    assert cut_pc > imul1_pc, f"{fname}: could not locate Broadword next-bit cut point"

    if b_start == 0:
        # --- Stage 1: SWAR byte popcount (found_lbl -> imul1_pc) ∀ 2^64 words ---
        word = z3.BitVec(f"{fname}_swar_w", 64)
        rem = z3.BitVec(f"{fname}_swar_rem", 8)
        word_idx = z3.BitVec(f"{fname}_swar_l", 32)
        base_rank = z3.BitVec(f"{fname}_swar_br", 32)
        nth = base_rank + z3.ZeroExt(24, rem) + 1
        idx64 = z3.ZeroExt(32, word_idx)

        bits_mem = make_bv_mem_lookup([(idx64, word)], 8, 64)
        ranks_mem = make_bv_mem_lookup([(idx64, base_rank)], 4, 32)
        st1 = SymState(
            regs=fresh_regs(), xmm={}, ymm={}, fp={},
            mems={"bits": (bits_mem, 8, idx64 + 2), "ranks": (ranks_mem, 4, idx64 + 2)},
            base_addrs={1: "bits", 2: "ranks"},
        )
        live1 = _fresh_fused_live_regs(f"{fname}_s1")
        saved1 = {r: live1[r] for r in ("R8", "R11", "R14", "R15", "BX")}
        for r, v in saved1.items():
            st1.regs[r] = v
        st1.regs["R9"] = make_base_ptr(1)
        st1.regs["R10"] = make_base_ptr(2)
        saved1["R9"] = st1.regs["R9"]
        saved1["R10"] = st1.regs["R10"]
        st1.regs["SI"] = idx64
        st1.regs["DX"] = z3.ZeroExt(32, nth)
        assump1 = [z3.ULT(word_idx, 1 << 25), z3.ULT(rem, 64)]

        paths1 = run_symbolic_paths(fn, st1, assump1, start_pc=found_pc, stop_pcs={imul1_pc}, pure_bv=True, covered=cov)
        assert len(paths1) == 1
        _, end1 = paths1[0]
        check_obligations(end1, assump1, f"{fname}@Stage1", pure_bv=True)
        s1 = make_solver(pure_bv=True)
        s1.add(*assump1)
        for j in range(8):
            lane_ax = z3.Extract(8 * j + 7, 8 * j, end1.regs["AX"])
            lane_w = z3.Extract(8 * j + 7, 8 * j, word)
            prove_unsat(s1, f"{fname}@Stage1: byte {j} == popcnt8(word_byte_{j})", lane_ax != z3_popcnt8(lane_w))
        prove_unsat(s1, f"{fname}@Stage1: R12 == word", end1.regs["R12"] != word)
        prove_unsat(s1, f"{fname}@Stage1: CX == rem", end1.regs["CX"] != z3.ZeroExt(56, rem))
        prove_unsat(s1, f"{fname}@Stage1: R13 == 0x0101010101010101",
                    end1.regs["R13"] != z3.BitVecVal(0x0101010101010101, 64))
        _assert_regs_preserved(s1, end1, saved1, f"{fname}@Stage1")

        # --- Stage 2: Prefix-sum IMULQ $0x0101... (imul1_pc -> imul1_pc + 1) ∀ p_j ∈ [0..8] ---
        p = [z3.BitVec(f"{fname}_p_{j}", 8) for j in range(8)]
        st2 = SymState(regs=fresh_regs(), xmm={}, ymm={}, fp={}, mems={}, base_addrs={})
        st2.regs["AX"] = z3.Concat(*reversed(p))
        st2.regs["R13"] = z3.BitVecVal(0x0101010101010101, 64)
        cov.add(imul1_pc)
        exec_insn(st2, fn.insns[imul1_pc])
        s2 = make_solver(pure_bv=True)
        for j in range(8):
            s2.add(z3.ULE(p[j], 8))
        running = z3.BitVecVal(0, 8)
        for j in range(8):
            running = running + p[j]
            lane_s = z3.Extract(8 * j + 7, 8 * j, st2.regs["AX"])
            prove_unsat(s2, f"{fname}@Stage2: prefix_sum byte {j} == sum(p[0..{j}])", lane_s != running)

        # --- Stage 3: Branchless byte selection + shift + precomp (imul1_pc + 1 -> cut_pc) ---
        p3 = [z3.BitVec(f"{fname}_p3_{j}", 8) for j in range(8)]
        S = []
        acc = z3.BitVecVal(0, 8)
        for j in range(8):
            acc = acc + p3[j]
            S.append(acc)
        k_rem = z3.BitVec(f"{fname}_krem", 8)
        word3 = z3.BitVec(f"{fname}_w3", 64)
        word_idx3 = z3.BitVec(f"{fname}_l3", 32)

        st3 = SymState(
            regs=fresh_regs(), xmm={}, ymm={},
            fp={"precompPtr": make_base_ptr(3)},
            mems={"precomp": (None, 1, z3.BitVecVal(2048, 64))},
            base_addrs={3: "precomp"},
        )
        live3 = _fresh_fused_live_regs(f"{fname}_s3")
        saved3 = {r: live3[r] for r in ("R8", "R9", "R10", "R11", "R14", "R15", "BX")}
        for r, v in saved3.items():
            st3.regs[r] = v
        st3.regs["AX"] = z3.Concat(*reversed(S))
        st3.regs["CX"] = z3.ZeroExt(56, k_rem)
        st3.regs["R12"] = word3
        st3.regs["R13"] = z3.BitVecVal(0x0101010101010101, 64)
        st3.regs["SI"] = z3.ZeroExt(32, word_idx3)

        assump3 = [z3.ULT(word_idx3, 1 << 25), z3.ULT(k_rem, S[7])]
        for j in range(8):
            assump3.append(z3.ULE(p3[j], 8))

        paths3 = run_symbolic_paths(fn, st3, assump3, start_pc=imul1_pc + 1, stop_pcs={cut_pc}, pure_bv=True, covered=cov)
        assert len(paths3) == 1
        _, end3 = paths3[0]
        check_obligations(end3, assump3, f"{fname}@Stage3", pure_bv=True)

        exp_bit1 = z3.BitVecVal(0, 64)
        for j in range(7, -1, -1):
            prev_s = z3.BitVecVal(0, 8) if j == 0 else S[j - 1]
            in_byte_j = z3.And(z3.ULE(prev_s, k_rem), z3.ULT(k_rem, S[j]))
            rem_in_j = z3.Extract(2, 0, k_rem - prev_s)
            byte_j = z3.Extract(8 * j + 7, 8 * j, word3)
            bit_in_j = z3.ZeroExt(56, z3_select1_byte(byte_j, rem_in_j)) + z3.BitVecVal(8 * j, 64)
            exp_bit1 = z3.If(in_byte_j, bit_in_j, exp_bit1)

        s3 = make_solver(pure_bv=True)
        s3.add(*assump3)
        prove_unsat(s3, f"{fname}@Stage3: bit1 == precomp[rem_in_j<<8 | byte_j] + 8*j", end3.regs["AX"] != exp_bit1)
        exp_p1 = z3.ZeroExt(32, word_idx3 << 6) + exp_bit1
        prove_unsat(s3, f"{fname}@Stage3: DX == (l<<6) + bit1", end3.regs["DX"] != exp_p1)
        prove_unsat(s3, f"{fname}@Stage3: R12 preserved as word", end3.regs["R12"] != word3)
        _assert_regs_preserved(s3, end3, saved3, f"{fname}@Stage3")

    # --- Stage 4 (Lemma B): Exact QF_BV BSFQ same-word / next-word p2 finding ---
    for b1 in range(b_start, b_end):
        word = z3.BitVec(f"{fname}_wb_{b1}", 64)
        word_next = z3.BitVec(f"{fname}_wnb_{b1}", 64)
        word_idx = z3.BitVec(f"{fname}_lb_{b1}", 32)
        idx64 = z3.ZeroExt(32, word_idx)
        bits_mem = make_bv_mem_lookup([(idx64, word), (idx64 + 1, word_next)], 8, 64)

        st = SymState(
            regs=fresh_regs(), xmm={}, ymm={}, fp={},
            mems={"bits": (bits_mem, 8, idx64 + 2)},
            base_addrs={1: "bits"},
        )
        live_b = _fresh_fused_live_regs(f"{fname}_lb_{b1}")
        saved_b = {r: live_b[r] for r in ("R8", "R10", "R11", "R14", "R15", "BX")}
        for r, v in saved_b.items():
            st.regs[r] = v
        st.regs["R9"] = make_base_ptr(1)
        saved_b["R9"] = st.regs["R9"]
        st.regs["SI"] = idx64
        st.regs["R12"] = word
        st.regs["AX"] = z3.BitVecVal(b1, 64)
        p1_val = z3.ZeroExt(32, word_idx << 6) + z3.BitVecVal(b1, 64)
        st.regs["DX"] = p1_val

        assumptions = [z3.ULT(word_idx, (1 << 25) - 2), z3.Extract(b1, b1, word) == 1, word_next != 0]
        if b1 == 63:
            has_higher = z3.BoolVal(False)
            next_bit_in_word = z3.BitVecVal(64, 64)
        else:
            has_higher = z3.Or(*[z3.Extract(j, j, word) == 1 for j in range(b1 + 1, 64)])
            next_bit_in_word = z3.BitVecVal(64, 64)
            for j in range(63, b1, -1):
                next_bit_in_word = z3.If(z3.Extract(j, j, word) == 1, z3.BitVecVal(j, 64), next_bit_in_word)

        paths = run_symbolic_paths(fn, st, assumptions, start_pc=cut_pc, stop_pcs={next_pc, have_pc}, pure_bv=True, covered=cov)
        expected_paths = 1 if b1 == 63 else 2
        assert len(paths) == expected_paths

        for end_pc, end_st in paths:
            check_obligations(end_st, assumptions, f"{fname}(b1={b1})@LemmaB", pure_bv=True)
            s = make_solver(pure_bv=True)
            s.add(*assumptions, *end_st.path_cond)
            if end_pc == next_pc:
                prove_unsat(s, f"{fname}(b1={b1}): next_word iff no higher bit", has_higher)
                paths2 = run_symbolic_paths(fn, end_st, assumptions, start_pc=end_pc, stop_pcs={have_pc}, pure_bv=True, covered=cov)
                assert len(paths2) == 1
                _, st2 = paths2[0]
                check_obligations(st2, assumptions, f"{fname}(b1={b1})@next_word", pure_bv=True)
                s2 = make_solver(pure_bv=True)
                s2.add(*assumptions, *st2.path_cond)
                exp_p2 = z3.ZeroExt(32, (word_idx + 1) << 6) + z3_tzcnt(word_next, 64)
                prove_unsat(s2, f"{fname}(b1={b1}): next_word p1 exact", st2.regs["R12"] != p1_val)
                prove_unsat(s2, f"{fname}(b1={b1}): next_word p2 exact", st2.regs["R13"] != exp_p2)
                _assert_regs_preserved(s2, st2, saved_b, f"{fname}(b1={b1})@next_word")
            else:
                prove_unsat(s, f"{fname}(b1={b1}): same-word iff higher bit set", z3.Not(has_higher))
                exp_p2 = z3.ZeroExt(32, word_idx << 6) + next_bit_in_word
                prove_unsat(s, f"{fname}(b1={b1}): same-word p1 exact", end_st.regs["R12"] != p1_val)
                prove_unsat(s, f"{fname}(b1={b1}): same-word p2 exact", end_st.regs["R13"] != exp_p2)
                _assert_regs_preserved(s, end_st, saved_b, f"{fname}(b1={b1})@same_word")

        # Multi-word zero-skip loopback proof (b1 == 63: bits[l+1] == 0, bits[l+2] != 0)
        if b1 == 63:
            word_z2 = z3.BitVec(f"{fname}_wn2", 64)
            bits_mem2 = make_bv_mem_lookup([(idx64, word), (idx64 + 1, z3.BitVecVal(0, 64)), (idx64 + 2, word_z2)], 8, 64)
            st_z = SymState(
                regs=fresh_regs(), xmm={}, ymm={}, fp={},
                mems={"bits": (bits_mem2, 8, idx64 + 3)},
                base_addrs={1: "bits"},
            )
            st_z.regs["R9"] = make_base_ptr(1)
            st_z.regs["SI"] = idx64
            st_z.regs["DX"] = p1_val
            assump_z = [z3.ULT(word_idx, (1 << 25) - 3), word_z2 != 0]
            paths_z = run_symbolic_paths(fn, st_z, assump_z, start_pc=next_pc, stop_pcs={have_pc}, pure_bv=True, covered=cov)
            assert len(paths_z) == 1
            _, st_z2 = paths_z[0]
            check_obligations(st_z2, assump_z, f"{fname}@next_word_2skip", pure_bv=True)
            sz = make_solver(pure_bv=True)
            sz.add(*assump_z, *st_z2.path_cond)
            exp_p2_2 = z3.ZeroExt(32, (word_idx + 2) << 6) + z3_tzcnt(word_z2, 64)
            prove_unsat(sz, f"{fname}: 2-word zero-skip p1 exact", st_z2.regs["R12"] != p1_val)
            prove_unsat(sz, f"{fname}: 2-word zero-skip p2 exact", st_z2.regs["R13"] != exp_p2_2)

    return (f"Broadword Stage1-3 & BSFQ next-bit: {fname} bits [{b_start}..{b_end-1}] (∀2^64 words)", {fname: cov})


def task_prove_index_byte(args: Tuple[str, str, int]) -> TaskResult:
    repo_root, fname, length = args
    _, funcs = _load_funcs(repo_root)
    fn = funcs[fname]
    cov: Set[int] = set()

    buf_bytes = [z3.BitVec(f"{fname}_b_{length}_{i}", 8) for i in range(length + 32)]
    target = z3.BitVec(f"{fname}_t_{length}", 8)

    def buf_lookup(offset: z3.BitVecRef, width_bytes: int) -> z3.BitVecRef:
        off_s = z3.simplify(offset)
        assert z3.is_bv_value(off_s), f"expected concrete offset in indexByte, got {off_s}"
        o = off_s.as_long()
        chunk = [buf_bytes[o + i] for i in range(width_bytes)]
        return z3.Concat(*reversed(chunk)) if width_bytes > 1 else chunk[0]

    st = SymState(
        regs=fresh_regs(), xmm={}, ymm={},
        fp={"ptr": make_base_ptr(1), "length": z3.BitVecVal(length, 32), "b": target},
        mems={"buf": (buf_lookup, 1, z3.BitVecVal(length + 32, 64))},
        base_addrs={1: "buf"},
    )
    paths = run_symbolic_paths(fn, st, [], start_pc=0, pure_bv=True, covered=cov)
    assert len(paths) >= 1

    spec = z3.BitVecVal(-1 & 0xFFFFFFFF, 32)
    for i in range(length - 1, -1, -1):
        spec = z3.If(buf_bytes[i] == target, z3.BitVecVal(i, 32), spec)

    for _, end_st in paths:
        check_obligations(end_st, [], f"{fname}(len={length})", pure_bv=True)
        s = make_solver(pure_bv=True)
        s.add(*end_st.path_cond)
        prove_unsat(s, f"{fname}(len={length}) == indexByteSpec", end_st.fp["ret"] != spec)

    return (f"indexByte: {fname}(len={length}, {len(paths)} paths, ∀bytes+padding)", {fname: cov})


def task_prove_rank_scan(args: Tuple[str, str, Any, str, str, str, str, bool]) -> TaskResult:
    repo_root, fname, start_spec, found_lbl, ranks_r, sl_r, nth_r, from_entry = args
    _, funcs = _load_funcs(repo_root)
    fn = funcs[fname]
    cov: Set[int] = set()
    is_fused = not from_entry

    if from_entry:
        start_pc = 0
    else:
        start_pc = fn.labels[start_spec]
        if start_spec.endswith("after_leaf"):
            start_pc += 2
    found_pc = fn.labels[found_lbl]

    spans = (0, 1, 2, 7, 8, 9, 17, 25)
    for span in spans:
        ranks_bv = [z3.BitVec(f"{fname}_r_{span}_{j}", 32) for j in range(span + 2)]
        nth = z3.BitVec(f"{fname}_nth_{span}", 32)
        bucket = z3.LShR(nth, 5)
        b64 = z3.ZeroExt(32, bucket)

        ranks_mem = make_bv_mem_lookup([(z3.BitVecVal(j, 64), ranks_bv[j]) for j in range(span + 2)], 4, 32)
        sl_mem = make_bv_mem_lookup([(b64, z3.BitVecVal(0, 32)), (b64 + 1, z3.BitVecVal(span, 32))], 4, 32)

        assumptions = [
            nth >= 1, nth <= (1 << 30),
            ranks_bv[0] < nth, nth <= ranks_bv[span + 1],
        ]
        for j in range(span + 1):
            assumptions.append(ranks_bv[j] >= 0)
            assumptions.append(ranks_bv[j] <= ranks_bv[j + 1])
            assumptions.append(ranks_bv[j + 1] <= (1 << 30))

        st = SymState(
            regs=fresh_regs(), xmm={}, ymm={},
            fp={"bits": make_base_ptr(3), "ranks": make_base_ptr(1), "sl": make_base_ptr(2), "nth": nth},
            mems={"ranks": (ranks_mem, 4, z3.BitVecVal(span + 2, 64)), "sl": (sl_mem, 4, b64 + 2)},
            base_addrs={1: "ranks", 2: "sl"},
        )
        saved_live: Dict[str, z3.BitVecRef] = {}
        if is_fused:
            live = _fresh_fused_live_regs(f"{fname}_rs_{span}")
            for r in ("R8", "R9", "R14", "R15"):
                st.regs[r] = live[r]
                saved_live[r] = live[r]
        st.regs[ranks_r] = make_base_ptr(1)
        st.regs[sl_r] = make_base_ptr(2)
        st.regs["BX"] = z3.ZeroExt(32, nth - 1)
        if is_fused:
            saved_live[ranks_r] = st.regs[ranks_r]
            saved_live[sl_r] = st.regs[sl_r]
            saved_live["BX"] = st.regs["BX"]

        paths = run_symbolic_paths(fn, st, assumptions, start_pc=start_pc, stop_pcs={found_pc}, pure_bv=True, covered=cov)
        assert len(paths) >= 1
        for _, end_st in paths:
            check_obligations(end_st, assumptions, f"{fname}(span={span})", pure_bv=True)
            s = make_solver(pure_bv=True)
            s.add(*assumptions, *end_st.path_cond)
            si = end_st.regs["SI"]
            r_si = ranks_mem(si * 4, 4)
            r_si1 = ranks_mem((si + 1) * 4, 4)
            prove_unsat(
                s, f"{fname}(span={span}): 0<=SI<=span & ranks[SI] < nth <= ranks[SI+1]",
                z3.Not(z3.And(z3.ULE(si, span), r_si < nth, nth <= r_si1)),
            )
            if is_fused:
                _assert_regs_preserved(s, end_st, saved_live, f"{fname}(span={span})@rankScan")

    return (f"Rank scan loop (sl32+scan8+scan1): {fname} spans={list(spans)}", {fname: cov})


def task_prove_fused_search_step(args: Tuple[str, str, str, str, str, str, str]) -> TaskResult:
    """
    Prove complete single-character step, AVX2/SSE2 loops & boundaries (deg=0,1,16,17,32,33),
    *_notfound -> RET epilogue, child-range update, loop-back (sLen > 1) & exit (sLen == 1),
    and live-register preservation for a fused Search function!
    """
    repo_root, fname, loop_lbl, sel_lbl, have_lbl, nf_lbl, done_lbl = args
    _, funcs = _load_funcs(repo_root)
    fn = funcs[fname]
    cov: Set[int] = set()

    for deg in (0, 1, 16, 17, 32, 33):
        node_bytes = [z3.BitVec(f"{fname}_n_{deg}_{i}", 8) for i in range(deg + 32)]
        b_char = z3.BitVec(f"{fname}_c_{deg}", 8)
        fc = z3.BitVec(f"{fname}_fc_{deg}", 32)
        fc64 = z3.ZeroExt(32, fc)
        ac = fc + z3.BitVecVal(deg, 32)

        def nodes_lookup(offset: z3.BitVecRef, width_bytes: int) -> z3.BitVecRef:
            rel = z3.simplify(z3.Extract(31, 0, offset) - fc)
            assert z3.is_bv_value(rel), f"{fname}: expected concrete rel offset, got {rel}"
            o = rel.as_long()
            chunk = [node_bytes[o + i] for i in range(width_bytes)]
            return z3.Concat(*reversed(chunk)) if width_bytes > 1 else chunk[0]

        def s_lookup(offset: z3.BitVecRef, width_bytes: int) -> z3.BitVecRef:
            assert width_bytes == 1
            return b_char

        st = SymState(
            regs=fresh_regs(), xmm={}, ymm={}, fp={},
            mems={
                "nodes": (nodes_lookup, 1, z3.ZeroExt(32, ac) + 32),
                "s": (s_lookup, 1, z3.BitVecVal(1, 64)),
            },
            base_addrs={1: "nodes", 2: "s"},
        )
        live = _fresh_fused_live_regs(f"{fname}_st_{deg}")
        st.regs["R8"] = make_base_ptr(1)
        st.regs["R9"] = live["R9"]
        st.regs["R10"] = live["R10"]
        st.regs["R11"] = live["R11"]
        st.regs["R12"] = fc64
        st.regs["R13"] = z3.ZeroExt(32, ac)
        st.regs["R14"] = make_base_ptr(2)
        st.regs["R15"] = live["R15"]
        saved_live = {"R8": st.regs["R8"], "R9": live["R9"], "R10": live["R10"], "R11": live["R11"], "R15": live["R15"]}

        assumptions = [z3.ULT(fc, (1 << 30) - 64)]
        # Stop at sel_lbl on hit; let miss run ALL THE WAY through *_notfound -> RET!
        paths = run_symbolic_paths(fn, st, assumptions, start_pc=fn.labels[loop_lbl], stop_pcs={fn.labels[sel_lbl]}, pure_bv=True, covered=cov)
        assert len(paths) >= 1

        rel_spec = z3.BitVecVal(-1 & 0xFFFFFFFF, 32)
        for i in range(deg - 1, -1, -1):
            rel_spec = z3.If(node_bytes[i] == b_char, z3.BitVecVal(i, 32), rel_spec)

        for end_pc, end_st in paths:
            check_obligations(end_st, assumptions, f"{fname}(deg={deg})", pure_bv=True)
            s = make_solver(pure_bv=True)
            s.add(*assumptions, *end_st.path_cond)
            if end_pc != fn.labels[sel_lbl]:
                # Reached RET via *_notfound!
                prove_unsat(s, f"{fname}(deg={deg}): notfound iff absent",
                            rel_spec != z3.BitVecVal(-1 & 0xFFFFFFFF, 32))
                prove_unsat(s, f"{fname}(deg={deg}): notfound outNode == -1",
                            end_st.fp["outNode"] != z3.BitVecVal(-1 & 0xFFFFFFFF, 32))
                prove_unsat(s, f"{fname}(deg={deg}): notfound outFirst == 0", end_st.fp["outFirst"] != 0)
                prove_unsat(s, f"{fname}(deg={deg}): notfound outAfter == 0", end_st.fp["outAfter"] != 0)
            else:
                prove_unsat(s, f"{fname}(deg={deg}): found node k == fc + indexByte",
                            z3.Extract(31, 0, end_st.regs["BX"]) != fc + rel_spec)
                prove_unsat(s, f"{fname}(deg={deg}): sPtr advanced by 1",
                            end_st.regs["R14"] != make_base_ptr(2) + 1)
                _assert_regs_preserved(s, end_st, saved_live, f"{fname}(deg={deg})@hit")

    # Child-range update, loop-back (sLen > 1) AND exit (sLen == 1) from have_lbl
    k = z3.BitVec(f"{fname}_k", 32)
    p1 = z3.BitVec(f"{fname}_p1", 32)
    p2 = z3.BitVec(f"{fname}_p2", 32)
    rem_len = z3.BitVec(f"{fname}_remlen", 64)
    live2 = _fresh_fused_live_regs(f"{fname}_hp")
    st2 = SymState(regs=fresh_regs(), xmm={}, ymm={}, fp={}, mems={}, base_addrs={})
    for r in ("R8", "R9", "R10", "R11", "R14"):
        st2.regs[r] = live2[r]
    saved2 = {r: live2[r] for r in ("R8", "R9", "R10", "R11", "R14")}
    st2.regs["BX"] = z3.ZeroExt(32, k)
    st2.regs["R12"] = z3.ZeroExt(32, p1)
    st2.regs["R13"] = z3.ZeroExt(32, p2)
    st2.regs["R15"] = rem_len

    assump2 = [rem_len >= 1, rem_len < (1 << 30)]
    loop_pc = fn.labels[loop_lbl]
    paths2 = run_symbolic_paths(fn, st2, assump2, start_pc=fn.labels[have_lbl], stop_pcs={loop_pc}, pure_bv=True, covered=cov)
    assert len(paths2) == 2
    for end_pc, end2 in paths2:
        s2 = make_solver(pure_bv=True)
        s2.add(*assump2, *end2.path_cond)
        if end_pc == loop_pc:
            prove_unsat(s2, f"{fname}: loops back iff rem_len > 1", rem_len == 1)
            prove_unsat(s2, f"{fname}: R12 == p1 - k", z3.Extract(31, 0, end2.regs["R12"]) != (p1 - k))
            prove_unsat(s2, f"{fname}: R13 == p2 - k - 1", z3.Extract(31, 0, end2.regs["R13"]) != (p2 - k - 1))
            prove_unsat(s2, f"{fname}: R15 decremented", end2.regs["R15"] != rem_len - 1)
            _assert_regs_preserved(s2, end2, saved2, f"{fname}@have_pair_loop")
        else:
            prove_unsat(s2, f"{fname}: exits iff rem_len == 1", rem_len != 1)
            prove_unsat(s2, f"{fname}: outNode == k", end2.fp["outNode"] != k)
            prove_unsat(s2, f"{fname}: outFirst == p1 - k", end2.fp["outFirst"] != (p1 - k))
            prove_unsat(s2, f"{fname}: outAfter == p2 - k - 1", end2.fp["outAfter"] != (p2 - k - 1))

    return (f"Fused Search step, loops & exit: {fname} (deg=0,1,16,17,32,33)", {fname: cov})


def task_prove_fused_prefix_step(args: Tuple[str, str, str, str, str, str, str]) -> TaskResult:
    """
    Prove complete SearchPrefix step (deg=0,1,16,17,32,33), miss -> RET, BTQ leaf
    check, *_after_leaf termination vs continue, *_have_pair -> *_char_loop child
    range update, and live-register preservation!
    """
    repo_root, fname, loop_lbl, leaf_lbl, after_lbl, have_lbl, done_lbl = args
    _, funcs = _load_funcs(repo_root)
    fn = funcs[fname]
    cov: Set[int] = set()

    # 1. Edge lookup step (deg=0,1,16,17,32,33 -> leaf_lbl on hit, RET via done_lbl on miss!)
    for deg in (0, 1, 16, 17, 32, 33):
        node_bytes = [z3.BitVec(f"{fname}_n_{deg}_{i}", 8) for i in range(deg + 32)]
        b_char = z3.BitVec(f"{fname}_c_{deg}", 8)
        fc = z3.BitVec(f"{fname}_fc_{deg}", 32)
        fc64 = z3.ZeroExt(32, fc)
        ac = fc + z3.BitVecVal(deg, 32)
        prev_m = z3.BitVec(f"{fname}_pm_{deg}", 64)

        def nodes_lookup(offset: z3.BitVecRef, width_bytes: int) -> z3.BitVecRef:
            rel = z3.simplify(z3.Extract(31, 0, offset) - fc)
            assert z3.is_bv_value(rel), f"{fname}: expected concrete rel offset, got {rel}"
            o = rel.as_long()
            chunk = [node_bytes[o + i] for i in range(width_bytes)]
            return z3.Concat(*reversed(chunk)) if width_bytes > 1 else chunk[0]

        def s_lookup(offset: z3.BitVecRef, width_bytes: int) -> z3.BitVecRef:
            assert width_bytes == 1
            return b_char

        st = SymState(
            regs=fresh_regs(), xmm={}, ymm={}, fp={"ret": prev_m},
            mems={
                "nodes": (nodes_lookup, 1, z3.ZeroExt(32, ac) + 32),
                "s": (s_lookup, 1, z3.BitVecVal(1, 64)),
            },
            base_addrs={1: "nodes", 2: "s"},
        )
        live = _fresh_fused_live_regs(f"{fname}_st_{deg}")
        st.regs["R8"] = make_base_ptr(1)
        st.regs["R9"] = live["R9"]
        st.regs["R10"] = live["R10"]
        st.regs["R11"] = live["R11"]
        st.regs["R12"] = fc64
        st.regs["R13"] = z3.ZeroExt(32, ac)
        st.regs["R14"] = make_base_ptr(2)
        st.regs["R15"] = make_base_ptr(2) + 1
        saved_live = {"R8": st.regs["R8"], "R9": live["R9"], "R10": live["R10"], "R11": live["R11"], "R15": st.regs["R15"]}

        assumptions = [z3.ULT(fc, (1 << 30) - 64)]
        paths = run_symbolic_paths(fn, st, assumptions, start_pc=fn.labels[loop_lbl], stop_pcs={fn.labels[leaf_lbl]}, pure_bv=True, covered=cov)
        assert len(paths) >= 1

        rel_spec = z3.BitVecVal(-1 & 0xFFFFFFFF, 32)
        for i in range(deg - 1, -1, -1):
            rel_spec = z3.If(node_bytes[i] == b_char, z3.BitVecVal(i, 32), rel_spec)

        for end_pc, end_st in paths:
            check_obligations(end_st, assumptions, f"{fname}(deg={deg})", pure_bv=True)
            s = make_solver(pure_bv=True)
            s.add(*assumptions, *end_st.path_cond)
            if end_pc != fn.labels[leaf_lbl]:
                prove_unsat(s, f"{fname}(deg={deg}): stops iff absent",
                            rel_spec != z3.BitVecVal(-1 & 0xFFFFFFFF, 32))
                prove_unsat(s, f"{fname}(deg={deg}): ret unchanged on miss", end_st.fp["ret"] != prev_m)
            else:
                prove_unsat(s, f"{fname}(deg={deg}): found node k == fc + indexByte",
                            z3.Extract(31, 0, end_st.regs["BX"]) != fc + rel_spec)
                prove_unsat(s, f"{fname}(deg={deg}): sPtr advanced by 1",
                            end_st.regs["R14"] != make_base_ptr(2) + 1)
                _assert_regs_preserved(s, end_st, saved_live, f"{fname}(deg={deg})@hit")

    # 2. BTQ leaf bit check + matchedLength update + *_after_leaf termination/continue check!
    k = z3.BitVec(f"{fname}_k", 32)
    leaves_len = z3.BitVec(f"{fname}_llen", 64)
    prev_matched = z3.BitVec(f"{fname}_prev_m", 64)
    char_pos = z3.BitVec(f"{fname}_pos", 64)
    total_len = z3.BitVec(f"{fname}_tlen", 64)
    leaf_word = z3.BitVec(f"{fname}_lword", 64)
    w_idx = z3.ZeroExt(32, z3.LShR(k, 6))
    leaves_mem = make_bv_mem_lookup([(w_idx, leaf_word)], 8, 64)

    live_l = _fresh_fused_live_regs(f"{fname}_lf")
    st_l = SymState(
        regs=fresh_regs(), xmm={}, ymm={},
        fp={"leaves": make_base_ptr(1), "leavesLen": leaves_len, "sPtr": make_base_ptr(2), "ret": prev_matched},
        mems={"leaves": (leaves_mem, 8, leaves_len)},
        base_addrs={1: "leaves", 2: "s"},
    )
    for r in ("R8", "R9", "R10", "R11"):
        st_l.regs[r] = live_l[r]
    st_l.regs["BX"] = z3.ZeroExt(32, k)
    st_l.regs["R14"] = make_base_ptr(2) + char_pos
    st_l.regs["R15"] = make_base_ptr(2) + total_len
    saved_l = {"R8": live_l["R8"], "R9": live_l["R9"], "R10": live_l["R10"], "R11": live_l["R11"],
               "R14": st_l.regs["R14"], "R15": st_l.regs["R15"], "BX": st_l.regs["BX"]}

    assumptions = [
        z3.ULT(k, 1 << 30), leaves_len >= 0, leaves_len < (1 << 25),
        char_pos >= 1, char_pos <= total_len, total_len < (1 << 30),
    ]
    select_start_pc = fn.labels[after_lbl] + 2
    paths_l = run_symbolic_paths(fn, st_l, assumptions, start_pc=fn.labels[leaf_lbl], stop_pcs={select_start_pc}, pure_bv=True, covered=cov)
    assert len(paths_l) == 6  # 3 leaf outcomes x 2 loop-end outcomes (char_pos == total_len vs < total_len)

    bit_off = z3.ZeroExt(32, k & 63)
    leaf_is_set = z3.And(w_idx < leaves_len, z3.Extract(0, 0, z3.LShR(leaf_word, bit_off)) == 1)
    expected_ret = z3.If(leaf_is_set, char_pos, prev_matched)

    for end_pc, end_st in paths_l:
        check_obligations(end_st, assumptions, f"{fname}@check_leaf_and_after", pure_bv=True)
        s = make_solver(pure_bv=True)
        s.add(*assumptions, *end_st.path_cond)
        prove_unsat(s, f"{fname}: BTQ leaf check & matchedLength == spec", end_st.fp["ret"] != expected_ret)
        if end_pc == select_start_pc:
            prove_unsat(s, f"{fname}: continues to select iff R14 < R15", char_pos >= total_len)
            _assert_regs_preserved(s, end_st, saved_l, f"{fname}@after_leaf_continue")
        else:
            prove_unsat(s, f"{fname}: returns iff R14 >= R15", char_pos < total_len)

    # 3. *_have_pair -> *_char_loop child-range update & live-register preservation
    k2 = z3.BitVec(f"{fname}_k2", 32)
    p1 = z3.BitVec(f"{fname}_p1", 32)
    p2 = z3.BitVec(f"{fname}_p2", 32)
    live_h = _fresh_fused_live_regs(f"{fname}_hp")
    st_h = SymState(regs=fresh_regs(), xmm={}, ymm={}, fp={}, mems={}, base_addrs={})
    for r in ("R8", "R9", "R10", "R11", "R14", "R15"):
        st_h.regs[r] = live_h[r]
    saved_h = {r: live_h[r] for r in ("R8", "R9", "R10", "R11", "R14", "R15")}
    st_h.regs["BX"] = z3.ZeroExt(32, k2)
    st_h.regs["R12"] = z3.ZeroExt(32, p1)
    st_h.regs["R13"] = z3.ZeroExt(32, p2)
    paths_h = run_symbolic_paths(fn, st_h, [], start_pc=fn.labels[have_lbl], stop_pcs={fn.labels[loop_lbl]}, pure_bv=True, covered=cov)
    assert len(paths_h) == 1
    _, end_h = paths_h[0]
    sh = make_solver(pure_bv=True)
    prove_unsat(sh, f"{fname}@have_pair: R12 == p1 - k", z3.Extract(31, 0, end_h.regs["R12"]) != (p1 - k2))
    prove_unsat(sh, f"{fname}@have_pair: R13 == p2 - k - 1", z3.Extract(31, 0, end_h.regs["R13"]) != (p2 - k2 - 1))
    _assert_regs_preserved(sh, end_h, saved_h, f"{fname}@have_pair")

    return (f"Fused SearchPrefix step, BTQ leaf & loop: {fname} (deg=0,1,16,17,32,33)", {fname: cov})


def _run_job(job: Tuple[str, Callable[[Any], TaskResult], Any]) -> Tuple[str, str, Dict[str, Set[int]], float]:
    job_name, fn, arg = job
    t0 = time.perf_counter()
    msg, cov = fn(arg)
    return job_name, msg, cov, time.perf_counter() - t0


# ---------------------------------------------------------------------------
# 5. CLI & Parallel Orchestrator
# ---------------------------------------------------------------------------

def default_workers() -> int:
    return max(1, (os.cpu_count() or 1) // 2)


def main() -> int:
    if hasattr(sys.stdout, "reconfigure"):
        try:
            sys.stdout.reconfigure(encoding="utf-8")
        except Exception:
            pass

    parser = argparse.ArgumentParser(
        description="Formal Z3 SMT verifier for sutrie search_amd64.s"
    )
    parser.add_argument(
        "-j", "--workers", type=int, default=default_workers(),
        help="Number of parallel worker processes (default: half of available CPUs, min 1)",
    )
    parser.add_argument(
        "-v", "--verbose", action="store_true",
        help="Print every individual proof shard as it completes",
    )
    args = parser.parse_args()
    workers = max(1, args.workers)

    repo_root = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
    t_total = time.perf_counter()

    print(
        f"sutrie Formal SMT Verifier | Z3 {z3.get_version_string()} | "
        f"CPUs={os.cpu_count()} | workers={workers}",
        flush=True,
    )

    # Schedule longest proof shards first (LPT scheduling) to maximize multi-core utilization.
    jobs: List[Tuple[str, Callable[[Any], TaskResult], Any]] = [
        ("static", task_static_and_precomp, repo_root),
        ("prologues", task_prove_fused_prologues, repo_root),
    ]

    # indexByte SSE2 & Hybrid AVX2 across all boundary lengths (largest first)
    for length in (256, 128, 64, 48, 33, 32, 31, 17, 16, 15, 7, 2, 1):
        for fname in ("indexByteSSE2Asm", "indexByteHybridAVX2Asm"):
            jobs.append((f"indexByte:{fname}(len={length})", task_prove_index_byte, (repo_root, fname, length)))

    # Tier-C Broadword Stage 1-3 + BSFQ next-bit (r0=0 includes Stage 1-3, schedule first!)
    bw_specs = [
        ("searchFusedNoBMI2Asm", "nb_found_word", "nb_next_word", "nb_have_pair"),
        ("searchPrefixFusedNoBMI2Asm", "spnb_found_word", "spnb_next_word", "spnb_have_pair"),
    ]
    for r0 in range(0, 64, 4):
        for spec in bw_specs:
            jobs.append((
                f"broadword:{spec[0]}[{r0}..{r0+3}]",
                task_prove_broadword_select_and_nextbit,
                (repo_root, *spec, r0, r0 + 4),
            ))

    # Rank-scan loops across all 7 functions
    rank_specs = [
        ("selectPairBMI2Asm", 0, "spb_found", "R9", "R10", "BX", True),
        ("searchFusedHybridAVX2BMI2Asm", "sfh_select", "sfh_found_word", "R10", "R11", "DX", False),
        ("searchFusedSSE2BMI2Asm", "sfs_select", "sfs_found_word", "R10", "R11", "DX", False),
        ("searchFusedNoBMI2Asm", "nb_select", "nb_found_word", "R10", "R11", "DX", False),
        ("searchPrefixFusedHybridAVX2BMI2Asm", "sph_after_leaf", "sph_found_word", "R10", "R11", "DX", False),
        ("searchPrefixFusedSSE2BMI2Asm", "sps_after_leaf", "sps_found_word", "R10", "R11", "DX", False),
        ("searchPrefixFusedNoBMI2Asm", "spnb_after_leaf", "spnb_found_word", "R10", "R11", "DX", False),
    ]
    for spec in rank_specs:
        jobs.append((f"rankScan:{spec[0]}", task_prove_rank_scan, (repo_root, *spec)))

    # BMI2 word-select (PDEPQ+TZCNTQ) & next-bit: 5 functions x 8 shards of 8 bits = 40 tasks
    bmi2_specs = [
        ("selectPairBMI2Asm", "spb_found", "spb_next_word", "R8", "R9", "BX", "R12", "R14", "AX"),
        ("searchFusedHybridAVX2BMI2Asm", "sfh_found_word", "sfh_next_word", "R9", "R10", "DX", "R12", "R13", "CX"),
        ("searchFusedSSE2BMI2Asm", "sfs_found_word", "sfs_next_word", "R9", "R10", "DX", "R12", "R13", "CX"),
        ("searchPrefixFusedHybridAVX2BMI2Asm", "sph_found_word", "sph_next_word", "R9", "R10", "DX", "R12", "R13", "CX"),
        ("searchPrefixFusedSSE2BMI2Asm", "sps_found_word", "sps_next_word", "R9", "R10", "DX", "R12", "R13", "CX"),
    ]
    for spec in bmi2_specs:
        for r0 in range(0, 64, 8):
            jobs.append((
                f"bmi2:{spec[0]}[{r0}..{r0+7}]",
                task_prove_bmi2_word_select_and_nextbit,
                (repo_root, *spec, r0, r0 + 8),
            ))

    # Fused Search & SearchPrefix single-step + loops + BTQ leaf + exit equivalence
    search_specs = [
        ("searchFusedHybridAVX2BMI2Asm", "sfh_char_loop", "sfh_select", "sfh_have_pair", "sfh_notfound", "sfh_done"),
        ("searchFusedSSE2BMI2Asm", "sfs_char_loop", "sfs_select", "sfs_have_pair", "sfs_notfound", "sfs_done"),
        ("searchFusedNoBMI2Asm", "nb_char_loop", "nb_select", "nb_have_pair", "nb_notfound", "nb_done"),
    ]
    for spec in search_specs:
        jobs.append((f"fusedSearch:{spec[0]}", task_prove_fused_search_step, (repo_root, *spec)))

    prefix_specs = [
        ("searchPrefixFusedHybridAVX2BMI2Asm", "sph_char_loop", "sph_check_leaf", "sph_after_leaf", "sph_have_pair", "sph_done"),
        ("searchPrefixFusedSSE2BMI2Asm", "sps_char_loop", "sps_check_leaf", "sps_after_leaf", "sps_have_pair", "sps_done"),
        ("searchPrefixFusedNoBMI2Asm", "spnb_char_loop", "spnb_check_leaf", "spnb_after_leaf", "spnb_have_pair", "spnb_done"),
    ]
    for spec in prefix_specs:
        jobs.append((f"fusedPrefix:{spec[0]}", task_prove_fused_prefix_step, (repo_root, *spec)))

    total_jobs = len(jobs)
    print(f"Scheduled {total_jobs} formal proof obligations across {workers} workers...", flush=True)

    done = 0
    total_cov: Dict[str, Set[int]] = {}
    if workers == 1:
        for job in jobs:
            job_name, msg, cov, dt = _run_job(job)
            for fn_k, pcs in cov.items():
                total_cov.setdefault(fn_k, set()).update(pcs)
            done += 1
            elapsed = time.perf_counter() - t_total
            print(f"  [{done:3d}/{total_jobs}] ({elapsed:6.2f}s | task {dt:5.2f}s) [PROVED] {msg}", flush=True)
    else:
        with concurrent.futures.ProcessPoolExecutor(max_workers=workers) as ex:
            future_to_name = {ex.submit(_run_job, job): job[0] for job in jobs}
            for fut in concurrent.futures.as_completed(future_to_name):
                job_name, msg, cov, dt = fut.result()
                for fn_k, pcs in cov.items():
                    total_cov.setdefault(fn_k, set()).update(pcs)
                done += 1
                elapsed = time.perf_counter() - t_total
                if args.verbose or not (job_name.startswith("bmi2:") or job_name.startswith("broadword:")) or done % 8 == 0 or done == total_jobs:
                    print(f"  [{done:3d}/{total_jobs}] ({elapsed:6.2f}s | task {dt:5.2f}s) [PROVED] {msg}", flush=True)
                else:
                    print(f"  [{done:3d}/{total_jobs}] ({elapsed:6.2f}s | task {dt:5.2f}s) [PROVED] {job_name}", flush=True)

    # Formally assert 100.0% symbolic instruction coverage of ALL non-cpuid/xgetbv functions!
    _, all_funcs = _load_funcs(repo_root)
    covered_count = 0
    target_count = 0
    uncovered_details: List[str] = []
    for fname, fn in all_funcs.items():
        if fname in ("cpuid", "xgetbv"):
            continue
        target_count += len(fn.insns)
        pcs = total_cov.get(fname, set())
        covered_count += len(pcs)
        missing = sorted(set(range(len(fn.insns))) - pcs)
        if missing:
            lines = [f"L{fn.insns[p].line_no}({fn.insns[p].raw})" for p in missing]
            uncovered_details.append(f"  {fname}: {len(missing)} uncovered: {', '.join(lines[:8])}")
    if uncovered_details:
        raise AssertionError(
            f"Symbolic coverage incomplete ({covered_count}/{target_count}):\n" + "\n".join(uncovered_details)
        )

    print(
        f"\nALL {total_jobs} FORMAL SMT PROOF OBLIGATIONS PASSED | "
        f"Symbolic instruction coverage: {covered_count}/{target_count} (100.0%, excl. cpuid/xgetbv) | "
        f"{time.perf_counter() - t_total:.2f}s wall-clock (workers={workers}, Z3 {z3.get_version_string()}).",
        flush=True,
    )
    return 0


if __name__ == "__main__":
    sys.exit(main())
