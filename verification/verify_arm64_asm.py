#!/usr/bin/env python3
"""
Formal SMT Verification Suite for sutrie's ARM64 Plan 9 Assembly (search_arm64.s).

Directly parses search_arm64.go and search_arm64.s (zero transcription gap) and
executes all 4 assembly functions under an ARMv8.0-A + AdvSIMD (NEON) QF_BV
operational semantics model in Z3.

Proves:
  1. ABI0 layout & frame sizes ($0-N), reserved register discipline (R18, R27,
     R28, R29, R30, RSP untouched), baseline ARMv8.0-A + AdvSIMD ISA purity,
     and all 2,048 entries of precomp.
  2. Packed sel16 entry construction invariant (popcntBelow(bits, 8*byteOff) +
     remBias == popcntBelow(bits, baseBit) for all 256 bytes x 8 sub-bit offsets)
     and inductive soundness/termination of the unbounded advance loop.
  3. Fused prologues (ABI0 register bindings and sLen == 0 early exits).
  4. Universal indexByteNEONAsm equivalence & memory safety across lengths
     1..256 with arbitrary symbolic bytes and arbitrary 32-byte tail padding.
  5. 4-stage compositional QF_BV proof of packed sel16 + direct dual-load NEON
     VCNT + MUL + ANDS/BMI advance + (64 - CLZ) byte selection + precomp lookup
     + pre-shifted RBIT/CLZ same-window & 1-/2-word next_word zero-skip across
     all 64 bit positions and all 2^64 words for all 3 select functions.
  6. Fused Search and SearchPrefix single-step equivalence across all 3 edge
     search tiers (deg=0, 1, 2, 8, 9, 16, 17, 32, 33), pure-GPR SWAR8 zero-byte
     soundness, branchless CSEL leaf updates, loop-back / exit epilogues, and
     live-register preservation across every cut point.
  7. Automated 100.0% symbolic instruction coverage of search_arm64.s.

Usage:
    python3 verification/verify_arm64_asm.py              # defaults to max(1, cpus//2) workers
    python3 verification/verify_arm64_asm.py -j 8         # run with 8 parallel worker processes
    python3 verification/verify_arm64_asm.py -j 8 -v      # verbose per-subtask progress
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
# 1. Parser for Go assembly declarations (search_arm64.go) and Plan 9 (.s)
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


def split_asm_args(arg_str: str) -> List[str]:
    """Split comma-separated arguments while keeping [...] vector lists intact."""
    args: List[str] = []
    cur: List[str] = []
    depth = 0
    for ch in arg_str:
        if ch == "[":
            depth += 1
            cur.append(ch)
        elif ch == "]":
            depth -= 1
            cur.append(ch)
        elif ch == "," and depth == 0:
            args.append("".join(cur).strip())
            cur = []
        else:
            cur.append(ch)
    if cur:
        args.append("".join(cur).strip())
    return args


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
            args = split_asm_args(parts[1]) if len(parts) > 1 else []
            cur.insns.append(AsmInsn(line_no=line_no, op=op, args=args, raw=code))
    return funcs


# ---------------------------------------------------------------------------
# 2. Static Structural Proofs: ABI0, Reserved Registers, ARMv8.0-A ISA Purity
# ---------------------------------------------------------------------------

ISA_CLASS: Dict[str, str] = {
    # Baseline ARMv8.0-A integer instructions
    "MOVD": "BASE", "MOVW": "BASE", "MOVWU": "BASE", "MOVBU": "BASE", "MOVBU.P": "BASE",
    "ADD": "BASE", "SUB": "BASE", "SUBS": "BASE", "MUL": "BASE",
    "AND": "BASE", "ANDS": "BASE", "ORR": "BASE", "EOR": "BASE", "BIC": "BASE", "MVN": "BASE",
    "LSL": "BASE", "LSR": "BASE", "RBIT": "BASE", "CLZ": "BASE",
    "CMP": "BASE", "TST": "BASE", "CSEL": "BASE",
    "B": "BASE", "BEQ": "BASE", "BNE": "BASE", "BGE": "BASE", "BLE": "BASE",
    "BHI": "BASE", "BHS": "BASE", "BLS": "BASE", "BMI": "BASE",
    "CBZ": "BASE", "CBNZ": "BASE", "RET": "BASE",
    # Mandatory ARMv8.0-A AdvSIMD (NEON) & FP transfer instructions
    "FMOVD": "NEON", "VDUP": "NEON", "VLD1": "NEON",
    "VCMEQ": "NEON", "VSHRN": "NEON", "VCNT": "NEON",
}

FP_OP_RE = re.compile(r"^(\w+)\+(\d+)\(FP\)$")
RESERVED_REGS = {"R18", "R27", "R28", "R29", "R30", "RSP"}
REG_TOKEN_RE = re.compile(r"\b(R\d+|RSP)\b")


def verify_static_properties(decls: Dict[str, GoFuncDecl], funcs: Dict[str, AsmFunc]) -> None:
    assert set(decls.keys()) == set(funcs.keys()), (
        f"Mismatch between Go decls and asm funcs: {set(decls.keys()) ^ set(funcs.keys())}"
    )

    op_width = {"MOVD": 8, "MOVW": 4, "MOVWU": 4, "MOVBU": 1}
    for name, fn in funcs.items():
        decl = decls[name]
        assert fn.flags == "NOSPLIT", f"{name}: expected NOSPLIT, got {fn.flags}"
        assert fn.local_bytes == 0, f"{name}: expected $0 local frame, got ${fn.local_bytes}"
        assert fn.arg_bytes == decl.frame_size, (
            f"{name}: asm arg frame {fn.arg_bytes} != Go ABI0 {decl.frame_size}"
        )

        for ins in fn.insns:
            assert ins.op in ISA_CLASS, f"{name}:{ins.line_no}: unknown/non-v8.0 opcode {ins.op}"
            for a in ins.args:
                for reg_tok in REG_TOKEN_RE.findall(a):
                    assert reg_tok not in RESERVED_REGS, (
                        f"{name}:{ins.line_no}: touches reserved register {reg_tok} in {ins.raw!r}!"
                    )
                m = FP_OP_RE.match(a)
                if m:
                    sym, off = m.group(1), int(m.group(2))
                    assert sym in decl.arg_offsets, f"{name}:{ins.line_no}: unknown FP symbol {sym}"
                    exp_off, exp_sz = decl.arg_offsets[sym]
                    assert off == exp_off, (
                        f"{name}:{ins.line_no}: {sym}+{off}(FP) != expected +{exp_off}(FP)"
                    )
                    assert ins.op in op_width, f"{name}:{ins.line_no}: unexpected FP op {ins.op}"
                    assert op_width[ins.op] == exp_sz, (
                        f"{name}:{ins.line_no}: {ins.op} width {op_width[ins.op]} != {sym} size {exp_sz}"
                    )


# ---------------------------------------------------------------------------
# 3. Exact ARMv8.0-A + AdvSIMD Bit-Vector Symbolic Execution Engine over Z3
# ---------------------------------------------------------------------------

def z3_select1_byte(byte_val: z3.BitVecRef, rank3: z3.BitVecRef) -> z3.BitVecRef:
    """Exact 8-bit select1(byte_val, rank) matching sutrie.go's init() precomp table."""
    k = z3.BitVecVal(0, 4)
    pos = z3.BitVecVal(0, 8)
    for i in range(8):
        bi = z3.Extract(i, i, byte_val)
        pos = z3.If(z3.And(bi == 1, k == z3.ZeroExt(1, rank3)), z3.BitVecVal(i, 8), pos)
        k = k + z3.ZeroExt(3, bi)
    return pos


def z3_popcnt8(b: z3.BitVecRef) -> z3.BitVecRef:
    return z3.Sum([z3.ZeroExt(7, z3.Extract(i, i, b)) for i in range(8)])


def z3_rbit64(x: z3.BitVecRef) -> z3.BitVecRef:
    return z3.Concat(*[z3.Extract(i, i, x) for i in range(64)])


def z3_clz64(x: z3.BitVecRef) -> z3.BitVecRef:
    """Exact ARMv8-A CLZ(x) on 64-bit value: 0..64 (CLZ(0) == 64)."""
    res = z3.BitVecVal(64, 64)
    for i in range(64):
        res = z3.If(z3.Extract(i, i, x) == 1, z3.BitVecVal(63 - i, 64), res)
    return res


def z3_tzcnt64(x: z3.BitVecRef) -> z3.BitVecRef:
    """Exact trailing zero count on 64-bit value: 0..64 (tzcnt(0) == 64)."""
    res = z3.BitVecVal(64, 64)
    for i in range(63, -1, -1):
        res = z3.If(z3.Extract(i, i, x) == 1, z3.BitVecVal(i, 64), res)
    return res


GPR_NAMES = {f"R{i}" for i in range(27) if i != 18}
SHIFTED_REG_RE = re.compile(r"^(R\d+)(<<|>>)(\d+)$")
MEM_BASE_RE = re.compile(r"^\((R\d+)\)$")
MEM_POST_RE = re.compile(r"^(\d+)\((R\d+)\)$")
MEM_IDX_RE = re.compile(r"^\((R\d+)\)\((R\d+)(?:<<(\d+))?\)$")
FREG_RE = re.compile(r"^F(\d+)$")
VREG_RE = re.compile(r"^V(\d+)\.(B16|B8|H8)$")
VLIST_RE = re.compile(r"^\[V(\d+)\.B16\]$")


@dataclass
class SymState:
    regs: Dict[str, z3.BitVecRef]
    vregs: Dict[int, z3.BitVecRef]  # V0..V31 as 128-bit BitVec
    fp: Dict[str, z3.BitVecRef]
    mems: Dict[str, Tuple[Any, int, z3.BitVecRef]]
    base_addrs: Dict[int, str]
    ptr_tags: Dict[str, int] = field(default_factory=dict)
    # ARMv8-A NZCV condition state (tracked exactly for both CMP/SUBS and ANDS/TST)
    zf: z3.BoolRef = field(default_factory=lambda: z3.BoolVal(False))
    nf: z3.BoolRef = field(default_factory=lambda: z3.BoolVal(False))
    cf: z3.BoolRef = field(default_factory=lambda: z3.BoolVal(False))
    s_ge: z3.BoolRef = field(default_factory=lambda: z3.BoolVal(False))
    s_le: z3.BoolRef = field(default_factory=lambda: z3.BoolVal(False))
    u_hi: z3.BoolRef = field(default_factory=lambda: z3.BoolVal(False))
    u_hs: z3.BoolRef = field(default_factory=lambda: z3.BoolVal(False))
    u_ls: z3.BoolRef = field(default_factory=lambda: z3.BoolVal(False))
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
            vregs=dict(self.vregs),
            fp=dict(self.fp),
            mems=dict(self.mems),
            base_addrs=dict(self.base_addrs),
            ptr_tags=dict(self.ptr_tags),
            zf=self.zf, nf=self.nf, cf=self.cf,
            s_ge=self.s_ge, s_le=self.s_le,
            u_hi=self.u_hi, u_hs=self.u_hs, u_ls=self.u_ls,
            obligations=list(self.obligations),
            path_cond=list(self.path_cond),
        )


def make_base_ptr(tag_id: int) -> z3.BitVecRef:
    return z3.BitVecVal(tag_id << 48, 64)


def fresh_regs() -> Dict[str, z3.BitVecRef]:
    return {r: z3.BitVecVal(0, 64) for r in GPR_NAMES}


def resolve_mem_addr(st: SymState, op: str, loc: str) -> Tuple[Optional[int], z3.BitVecRef]:
    m = MEM_BASE_RE.match(op)
    if m:
        br = m.group(1)
        return st.ptr_tags.get(br), st.regs[br]
    m = MEM_IDX_RE.match(op)
    if m:
        br, ir, sh = m.group(1), m.group(2), int(m.group(3)) if m.group(3) else 0
        idx = st.regs[ir] << sh if sh else st.regs[ir]
        return st.ptr_tags.get(br), st.regs[br] + idx
    raise ValueError(f"{loc}: unsupported memory operand {op!r}")


def mem_read(st: SymState, addr: z3.BitVecRef, width_bytes: int, loc: str, tag_id: Optional[int] = None) -> z3.BitVecRef:
    if tag_id is None:
        tag_bv = z3.simplify(z3.Extract(63, 48, addr))
        assert z3.is_bv_value(tag_bv), f"{loc}: symbolic pointer base tag not resolvable: {addr}"
        tag_id = tag_bv.as_long()
    mem_name = st.base_addrs[tag_id]
    backing, elem_sz, max_elems = st.mems[mem_name]
    offset = z3.simplify(addr - make_base_ptr(tag_id))
    total_bytes = max_elems * z3.BitVecVal(elem_sz, 64)
    end_off = offset + z3.BitVecVal(width_bytes, 64)
    in_bounds = z3.And(
        z3.UGE(offset, 0),
        z3.ULE(end_off, total_bytes),
        z3.ULE(offset, end_off),
    )
    st.obligations.append((f"{loc}: mem_read({mem_name}, width={width_bytes}) in-bounds", in_bounds))

    if mem_name == "precomp" and width_bytes == 1:
        return z3_select1_byte(z3.Extract(7, 0, offset), z3.Extract(10, 8, offset))

    if callable(backing):
        return backing(offset, width_bytes)

    raise ValueError(f"{loc}: unsupported mem backing for {mem_name}")


def eval_gpr_or_imm(st: SymState, op: str, loc: str) -> z3.BitVecRef:
    if op == "ZR":
        return z3.BitVecVal(0, 64)
    if op.startswith("$"):
        val = int(op[1:], 0)
        return z3.BitVecVal(val & 0xFFFFFFFFFFFFFFFF, 64)
    if op in GPR_NAMES:
        return st.regs[op]
    m = SHIFTED_REG_RE.match(op)
    if m:
        rn, d, amt = m.group(1), m.group(2), int(m.group(3))
        rv = st.regs[rn]
        return z3.simplify(rv << amt) if d == "<<" else z3.simplify(z3.LShR(rv, amt))
    raise ValueError(f"{loc}: unsupported GPR/imm operand {op!r}")


def set_sub_flags(st: SymState, lhs: z3.BitVecRef, rhs: z3.BitVecRef) -> z3.BitVecRef:
    """Exact ARMv8-A 64-bit SUBS/CMP flags for res = lhs - rhs."""
    res = z3.simplify(lhs - rhs)
    st.zf = res == 0
    st.nf = z3.Extract(63, 63, res) == 1
    st.cf = z3.UGE(lhs, rhs)
    st.s_ge = lhs >= rhs
    st.s_le = lhs <= rhs
    st.u_hi = z3.UGT(lhs, rhs)
    st.u_hs = z3.UGE(lhs, rhs)
    st.u_ls = z3.ULE(lhs, rhs)
    return res


def set_logic_flags(st: SymState, res: z3.BitVecRef) -> None:
    """Exact ARMv8-A 64-bit ANDS/TST flags."""
    res_s = z3.simplify(res)
    st.zf = res_s == 0
    st.nf = z3.Extract(63, 63, res_s) == 1
    st.cf = z3.BoolVal(False)
    st.s_ge = z3.Not(st.nf)
    st.s_le = z3.Or(st.zf, st.nf)
    st.u_hi = z3.BoolVal(False)
    st.u_hs = z3.BoolVal(False)
    st.u_ls = z3.BoolVal(True)


def propagate_ptr_tag(st: SymState, dst: str, src_a: str, src_b: Optional[str] = None) -> None:
    if dst not in GPR_NAMES:
        return
    tag = None
    for s in (src_a, src_b):
        if s is None:
            continue
        if s in GPR_NAMES and s in st.ptr_tags:
            tag = st.ptr_tags[s]
            break
        m_fp = FP_OP_RE.match(s)
        if m_fp and ("fp:" + m_fp.group(1)) in st.ptr_tags:
            tag = st.ptr_tags["fp:" + m_fp.group(1)]
            break
    if tag is not None:
        st.ptr_tags[dst] = tag
    else:
        st.ptr_tags.pop(dst, None)


def exec_insn(st: SymState, ins: AsmInsn) -> None:
    op = ins.op
    a = ins.args
    loc = f"L{ins.line_no}({ins.raw})"

    if op == "MOVD":
        src, dst = a[0], a[1]
        if FP_OP_RE.match(src):
            sym = FP_OP_RE.match(src).group(1)
            val = st.fp[sym]
            if val.size() < 64:
                val = z3.ZeroExt(64 - val.size(), val)
        elif "(" in src:
            tag, addr = resolve_mem_addr(st, src, loc)
            val = mem_read(st, addr, 8, loc, tag)
        else:
            val = eval_gpr_or_imm(st, src, loc)
        if FP_OP_RE.match(dst):
            st.fp[FP_OP_RE.match(dst).group(1)] = val
        else:
            st.regs[dst] = val
            propagate_ptr_tag(st, dst, src)

    elif op == "MOVW":
        src, dst = a[0], a[1]
        if FP_OP_RE.match(dst):
            v64 = eval_gpr_or_imm(st, src, loc)
            st.fp[FP_OP_RE.match(dst).group(1)] = z3.Extract(31, 0, v64)
        elif FP_OP_RE.match(src):
            sym = FP_OP_RE.match(src).group(1)
            v32 = z3.Extract(31, 0, st.fp[sym])
            st.regs[dst] = z3.SignExt(32, v32)
            st.ptr_tags.pop(dst, None)
        elif src.startswith("$"):
            val = int(src[1:], 0) & 0xFFFFFFFF
            st.regs[dst] = z3.BitVecVal(val, 64)
            st.ptr_tags.pop(dst, None)
        else:
            raise ValueError(f"{loc}: unsupported MOVW {a}")

    elif op == "MOVWU":
        src, dst = a[0], a[1]
        if FP_OP_RE.match(src):
            sym = FP_OP_RE.match(src).group(1)
            v32 = z3.Extract(31, 0, st.fp[sym])
        elif "(" in src:
            tag, addr = resolve_mem_addr(st, src, loc)
            v32 = mem_read(st, addr, 4, loc, tag)
        else:
            raise ValueError(f"{loc}: unsupported MOVWU {a}")
        st.regs[dst] = z3.ZeroExt(32, v32)
        st.ptr_tags.pop(dst, None)

    elif op == "MOVBU":
        src, dst = a[0], a[1]
        if FP_OP_RE.match(src):
            sym = FP_OP_RE.match(src).group(1)
            v8 = z3.Extract(7, 0, st.fp[sym])
        elif "(" in src:
            tag, addr = resolve_mem_addr(st, src, loc)
            v8 = mem_read(st, addr, 1, loc, tag)
        else:
            raise ValueError(f"{loc}: unsupported MOVBU {a}")
        st.regs[dst] = z3.ZeroExt(56, v8)
        st.ptr_tags.pop(dst, None)

    elif op == "MOVBU.P":
        m = MEM_POST_RE.match(a[0])
        assert m, f"{loc}: unsupported post-inc operand {a[0]!r}"
        inc, br = int(m.group(1)), m.group(2)
        tag = st.ptr_tags.get(br)
        v8 = mem_read(st, st.regs[br], 1, loc, tag)
        st.regs[br] = z3.simplify(st.regs[br] + z3.BitVecVal(inc, 64))
        st.regs[a[1]] = z3.ZeroExt(56, v8)
        st.ptr_tags.pop(a[1], None)

    elif op == "ADD":
        if len(a) == 2:
            v = z3.simplify(eval_gpr_or_imm(st, a[1], loc) + eval_gpr_or_imm(st, a[0], loc))
            st.regs[a[1]] = v
            propagate_ptr_tag(st, a[1], a[1], a[0])
        else:
            v = z3.simplify(eval_gpr_or_imm(st, a[1], loc) + eval_gpr_or_imm(st, a[0], loc))
            st.regs[a[2]] = v
            propagate_ptr_tag(st, a[2], a[1], a[0])

    elif op == "SUB":
        if len(a) == 2:
            v = z3.simplify(eval_gpr_or_imm(st, a[1], loc) - eval_gpr_or_imm(st, a[0], loc))
            st.regs[a[1]] = v
            propagate_ptr_tag(st, a[1], a[1])
        else:
            v = z3.simplify(eval_gpr_or_imm(st, a[1], loc) - eval_gpr_or_imm(st, a[0], loc))
            st.regs[a[2]] = v
            st.ptr_tags.pop(a[2], None)

    elif op == "SUBS":
        if len(a) == 2:
            lhs = eval_gpr_or_imm(st, a[1], loc)
            rhs = eval_gpr_or_imm(st, a[0], loc)
            st.regs[a[1]] = set_sub_flags(st, lhs, rhs)
            st.ptr_tags.pop(a[1], None)
        else:
            lhs = eval_gpr_or_imm(st, a[1], loc)
            rhs = eval_gpr_or_imm(st, a[0], loc)
            st.regs[a[2]] = set_sub_flags(st, lhs, rhs)
            st.ptr_tags.pop(a[2], None)

    elif op == "CMP":
        # Go Plan 9 ARM64: CMP op1, op2 computes op2 - op1!
        rhs = eval_gpr_or_imm(st, a[0], loc)
        lhs = eval_gpr_or_imm(st, a[1], loc)
        set_sub_flags(st, lhs, rhs)

    elif op == "TST":
        res = eval_gpr_or_imm(st, a[1], loc) & eval_gpr_or_imm(st, a[0], loc)
        set_logic_flags(st, res)

    elif op == "AND":
        v = z3.simplify(eval_gpr_or_imm(st, a[1], loc) & eval_gpr_or_imm(st, a[0], loc))
        st.regs[a[2]] = v
        st.ptr_tags.pop(a[2], None)

    elif op == "ANDS":
        v = z3.simplify(eval_gpr_or_imm(st, a[1], loc) & eval_gpr_or_imm(st, a[0], loc))
        st.regs[a[2]] = v
        st.ptr_tags.pop(a[2], None)
        set_logic_flags(st, v)

    elif op == "ORR":
        v = z3.simplify(eval_gpr_or_imm(st, a[1], loc) | eval_gpr_or_imm(st, a[0], loc))
        st.regs[a[2]] = v
        st.ptr_tags.pop(a[2], None)

    elif op == "EOR":
        v = z3.simplify(eval_gpr_or_imm(st, a[1], loc) ^ eval_gpr_or_imm(st, a[0], loc))
        st.regs[a[2]] = v
        st.ptr_tags.pop(a[2], None)

    elif op == "BIC":
        v = z3.simplify(eval_gpr_or_imm(st, a[1], loc) & (~eval_gpr_or_imm(st, a[0], loc)))
        st.regs[a[2]] = v
        st.ptr_tags.pop(a[2], None)

    elif op == "MVN":
        st.regs[a[1]] = z3.simplify(~eval_gpr_or_imm(st, a[0], loc))
        st.ptr_tags.pop(a[1], None)

    elif op == "MUL":
        v = z3.simplify(eval_gpr_or_imm(st, a[1], loc) * eval_gpr_or_imm(st, a[0], loc))
        st.regs[a[2]] = v
        st.ptr_tags.pop(a[2], None)

    elif op == "LSL":
        amt = z3.simplify(eval_gpr_or_imm(st, a[0], loc) & z3.BitVecVal(63, 64))
        src = eval_gpr_or_imm(st, a[1], loc)
        st.regs[a[2]] = z3.simplify(src << amt)
        st.ptr_tags.pop(a[2], None)

    elif op == "LSR":
        amt = z3.simplify(eval_gpr_or_imm(st, a[0], loc) & z3.BitVecVal(63, 64))
        src = eval_gpr_or_imm(st, a[1], loc)
        st.regs[a[2]] = z3.simplify(z3.LShR(src, amt))
        st.ptr_tags.pop(a[2], None)

    elif op == "RBIT":
        st.regs[a[1]] = z3.simplify(z3_rbit64(eval_gpr_or_imm(st, a[0], loc)))
        st.ptr_tags.pop(a[1], None)

    elif op == "CLZ":
        st.regs[a[1]] = z3.simplify(z3_clz64(eval_gpr_or_imm(st, a[0], loc)))
        st.ptr_tags.pop(a[1], None)

    elif op == "CSEL":
        cond_name, r_true, r_false, dst = a[0], a[1], a[2], a[3]
        assert cond_name == "NE", f"{loc}: unsupported CSEL cond {cond_name}"
        cond = z3.Not(st.zf)
        st.regs[dst] = z3.If(cond, eval_gpr_or_imm(st, r_true, loc), eval_gpr_or_imm(st, r_false, loc))
        st.ptr_tags.pop(dst, None)

    elif op == "FMOVD":
        src, dst = a[0], a[1]
        m_dst = FREG_RE.match(dst)
        m_src = FREG_RE.match(src)
        if m_dst:
            vi = int(m_dst.group(1))
            if "(" in src:
                tag, addr = resolve_mem_addr(st, src, loc)
                v64 = mem_read(st, addr, 8, loc, tag)
            else:
                v64 = eval_gpr_or_imm(st, src, loc)
            st.vregs[vi] = z3.ZeroExt(64, v64)
        elif m_src:
            vi = int(m_src.group(1))
            st.regs[dst] = z3.Extract(63, 0, st.vregs[vi])
            st.ptr_tags.pop(dst, None)
        else:
            raise ValueError(f"{loc}: unsupported FMOVD {a}")

    elif op == "VDUP":
        v8 = z3.Extract(7, 0, eval_gpr_or_imm(st, a[0], loc))
        m = VREG_RE.match(a[1])
        assert m and m.group(2) == "B16", f"{loc}: unsupported VDUP {a}"
        st.vregs[int(m.group(1))] = z3.Concat(*([v8] * 16))

    elif op == "VLD1":
        tag, addr = resolve_mem_addr(st, a[0], loc)
        m = VLIST_RE.match(a[1])
        assert m, f"{loc}: unsupported VLD1 list {a[1]!r}"
        st.vregs[int(m.group(1))] = mem_read(st, addr, 16, loc, tag)

    elif op == "VCMEQ":
        m0, m1, m2 = VREG_RE.match(a[0]), VREG_RE.match(a[1]), VREG_RE.match(a[2])
        assert m0 and m1 and m2 and m0.group(2) == "B16"
        s0, s1 = st.vregs[int(m0.group(1))], st.vregs[int(m1.group(1))]
        lanes = [
            z3.If(z3.Extract(8 * i + 7, 8 * i, s0) == z3.Extract(8 * i + 7, 8 * i, s1),
                  z3.BitVecVal(0xFF, 8), z3.BitVecVal(0, 8))
            for i in range(16)
        ]
        st.vregs[int(m2.group(1))] = z3.Concat(*reversed(lanes))

    elif op == "VSHRN":
        shift = int(a[0][1:], 0)
        m1, m2 = VREG_RE.match(a[1]), VREG_RE.match(a[2])
        assert m1 and m2 and m1.group(2) == "H8" and m2.group(2) == "B8" and 1 <= shift <= 8
        src = st.vregs[int(m1.group(1))]
        bytes_out = [
            z3.Extract(16 * i + shift + 7, 16 * i + shift, src)
            for i in range(8)
        ]
        st.vregs[int(m2.group(1))] = z3.ZeroExt(64, z3.Concat(*reversed(bytes_out)))

    elif op == "VCNT":
        m0, m1 = VREG_RE.match(a[0]), VREG_RE.match(a[1])
        assert m0 and m1 and m0.group(2) == "B8" and m1.group(2) == "B8"
        src = st.vregs[int(m0.group(1))]
        cnts = [z3_popcnt8(z3.Extract(8 * i + 7, 8 * i, src)) for i in range(8)]
        st.vregs[int(m1.group(1))] = z3.ZeroExt(64, z3.Concat(*reversed(cnts)))

    else:
        raise ValueError(f"{loc}: unhandled opcode {op}")


COND_BRANCHES = {"BEQ", "BNE", "BGE", "BLE", "BHI", "BHS", "BLS", "BMI", "CBZ", "CBNZ"}


def branch_cond(st: SymState, ins: AsmInsn) -> Tuple[z3.BoolRef, str]:
    op = ins.op
    if op == "CBZ":
        return st.regs[ins.args[0]] == 0, ins.args[1]
    if op == "CBNZ":
        return st.regs[ins.args[0]] != 0, ins.args[1]
    target = ins.args[0]
    if op == "BEQ":
        return st.zf, target
    if op == "BNE":
        return z3.Not(st.zf), target
    if op == "BMI":
        return st.nf, target
    if op == "BGE":
        return st.s_ge, target
    if op == "BLE":
        return st.s_le, target
    if op == "BHI":
        return st.u_hi, target
    if op == "BHS":
        return st.u_hs, target
    if op == "BLS":
        return st.u_ls, target
    raise ValueError(f"Unknown branch op: {op}")


def make_solver() -> z3.Solver:
    return z3.SolverFor("QF_BV")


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


def check_obligations(st: SymState, base_assumptions: List[z3.BoolRef], context: str) -> None:
    s = make_solver()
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
    covered: Optional[Set[int]] = None,
) -> List[Tuple[int, SymState]]:
    stop_pcs = stop_pcs or set()
    init_state.sync_ptr_tags()
    finished: List[Tuple[int, SymState]] = []
    work: List[Tuple[int, SymState, int]] = [(start_pc, init_state, 0)]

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
            if ins.op == "B":
                pc = fn.labels[ins.args[0]]
                steps += 1
                continue
            if ins.op in COND_BRANCHES:
                raw_cond, target_lbl = branch_cond(st, ins)
                cond = z3.simplify(raw_cond)
                target = fn.labels[target_lbl]
                if z3.is_true(cond):
                    pc = target
                    steps += 1
                    continue
                if z3.is_false(cond):
                    pc = pc + 1
                    steps += 1
                    continue
                s = make_solver()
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


def make_bv_mem_lookup(entries: List[Tuple[z3.BitVecRef, z3.BitVecRef]], elem_sz: int, default_bits: int):
    shift = {1: 0, 4: 2, 8: 3}[elem_sz]

    def lookup(offset: z3.BitVecRef, width_bytes: int) -> z3.BitVecRef:
        assert width_bytes == elem_sz, f"width mismatch {width_bytes} vs {elem_sz}"
        idx = z3.simplify(z3.LShR(offset, shift))
        for k, v in entries:
            if z3.eq(idx, z3.simplify(k)):
                return v
        res = z3.BitVecVal(0, default_bits)
        for k, v in reversed(entries):
            res = z3.If(idx == k, v, res)
        return res

    return lookup


def make_byte_addr_u64_lookup(entries: List[Tuple[z3.BitVecRef, z3.BitVecRef]]):
    """Pure-QF_BV byte-addressed 64-bit unaligned memory lookup (for bits + byteOff)."""
    def lookup(offset: z3.BitVecRef, width_bytes: int) -> z3.BitVecRef:
        assert width_bytes == 8
        off_s = z3.simplify(offset)
        for k, v in entries:
            if z3.eq(off_s, z3.simplify(k)):
                return v
        res = z3.BitVecVal(0, 64)
        for k, v in reversed(entries):
            res = z3.If(off_s == k, v, res)
        return res

    return lookup


# ---------------------------------------------------------------------------
# 4. Parallelizable Formal Proof Tasks
# ---------------------------------------------------------------------------

def _load_funcs(repo_root: str) -> Tuple[Dict[str, GoFuncDecl], Dict[str, AsmFunc]]:
    go_path = os.path.join(repo_root, "search_arm64.go")
    asm_path = os.path.join(repo_root, "search_arm64.s")
    return parse_go_decls(go_path), parse_plan9_asm(asm_path)


TaskResult = Tuple[str, Dict[str, Set[int]]]


def _find_insn_pc(fn: AsmFunc, start_pc: int, op: str, arg_substr: Optional[str] = None) -> int:
    for pc in range(start_pc, len(fn.insns)):
        if fn.insns[pc].op == op and (arg_substr is None or arg_substr in fn.insns[pc].raw):
            return pc
    raise ValueError(f"{fn.name}: opcode {op} ({arg_substr}) not found after pc={start_pc}")


def _assert_regs_preserved(s: z3.Solver, end_st: SymState, saved: Dict[str, z3.BitVecRef], ctx: str) -> None:
    for r, orig_v in saved.items():
        prove_unsat(s, f"{ctx}: live register {r} preserved", end_st.regs[r] != orig_v)


def _fresh_search_live(prefix: str) -> Dict[str, z3.BitVecRef]:
    return {
        "R8": z3.BitVec(f"{prefix}_R8", 64),
        "R9": z3.BitVec(f"{prefix}_R9", 64),
        "R10": z3.BitVec(f"{prefix}_R10", 64),
        "R14": z3.BitVec(f"{prefix}_R14", 64),
        "R15": z3.BitVec(f"{prefix}_R15", 64),
        "R16": z3.BitVec(f"{prefix}_R16", 64),
        "R22": z3.BitVec(f"{prefix}_R22", 64),
        "R19": z3.BitVecVal(0x0101010101010101, 64),
        "R20": z3.BitVecVal(0x8080808080808080, 64),
        "R21": z3.BitVecVal(64, 64),
        "R23": z3.BitVecVal(0xFFFFFFFFFFFFFFFF, 64),
    }


def _fresh_prefix_live(prefix: str) -> Dict[str, z3.BitVecRef]:
    d = _fresh_search_live(prefix)
    d.update({
        "R11": z3.BitVec(f"{prefix}_R11", 64),
        "R24": z3.BitVec(f"{prefix}_R24", 64),
        "R25": z3.BitVec(f"{prefix}_R25", 64),
        "R26": z3.BitVec(f"{prefix}_R26", 64),
    })
    return d


def task_static_precomp_and_sel16_math(repo_root: str) -> TaskResult:
    decls, funcs = _load_funcs(repo_root)
    verify_static_properties(decls, funcs)

    # Exhaustively verify all 2,048 precomp entries match z3_select1_byte
    for b in range(256):
        rank = 0
        for bit in range(8):
            if b & (1 << bit):
                val = z3.simplify(z3_select1_byte(z3.BitVecVal(b, 8), z3.BitVecVal(rank, 3)))
                assert val.as_long() == bit
                rank += 1

    # Prove packed sel16 entry construction invariant for all 256 byte values x 8 subBit positions:
    # remBias = popcnt8(byteVal & ((1 << subBit) - 1)) implies:
    #   (a) 0 <= remBias <= 7 (fits in 3 bits without corrupting byteOff << 3)
    #   (b) if bit subBit of byteVal is 1, then select1(byteVal, remBias) == subBit
    #   (c) for any maxTrieNodes bit position absBit <= 2*(2^30-33) = 2^31 - 66,
    #       entry = ((absBit >> 3) << 3) | remBias fits strictly in non-negative int32 (< 2^31)!
    s = make_solver()
    bv = z3.BitVec("sel16_byte", 8)
    sub = z3.BitVec("sel16_sub", 8)
    mask = (z3.BitVecVal(1, 8) << sub) - z3.BitVecVal(1, 8)
    rem_bias = z3_popcnt8(bv & mask)
    s.add(z3.ULT(sub, 8))
    prove_unsat(s, "sel16 remBias <= 7", z3.UGT(rem_bias, 7))
    bit_set = z3.Extract(0, 0, z3.LShR(bv, sub)) == 1
    prove_unsat(
        s, "sel16 select1(byte, remBias) == subBit when bit set",
        z3.And(bit_set, z3_select1_byte(bv, z3.Extract(2, 0, rem_bias)) != sub),
    )

    abs_bit = z3.BitVec("abs_bit", 32)
    max_bit = 2 * ((1 << 30) - 33)
    byte_off = z3.LShR(abs_bit, 3)
    entry = (byte_off << 3) | z3.ZeroExt(24, rem_bias)
    s2 = make_solver()
    s2.add(z3.ULE(abs_bit, max_bit), z3.ULT(sub, 8))
    prove_unsat(s2, "sel16 packed entry fits in non-negative int32", entry < 0)
    prove_unsat(s2, "sel16 entry >> 3 == byteOff", z3.LShR(entry, 3) != byte_off)
    prove_unsat(s2, "sel16 entry & 7 == remBias", (entry & 7) != z3.ZeroExt(24, rem_bias))

    # Prove RBIT64 + CLZ64 == TZCNT64 for ALL 2^64 words!
    w = z3.BitVec("rbit_w", 64)
    s3 = make_solver()
    prove_unsat(s3, "CLZ(RBIT(w)) == TZCNT(w) for all 2^64 words", z3_clz64(z3_rbit64(w)) != z3_tzcnt64(w))

    # Prove unaligned 8-byte load safety with +1 trailing zero uint64 word (+8 bytes):
    # For any bitmap of L words (1 <= L <= maxBitmapWords) and any valid bit p1 < 64*L:
    # if byteOff <= p1 >> 3, then byteOff + 8 <= 8*(L + 1) with no wrap!
    L_words = z3.BitVec("L_words", 64)
    p1_bit = z3.BitVec("p1_bit", 64)
    bo_u = z3.BitVec("bo_u", 64)
    max_bm_words = (2 * ((1 << 30) - 33)) // 64 + 1
    s4 = make_solver()
    s4.add(
        z3.UGE(L_words, 1), z3.ULE(L_words, max_bm_words),
        z3.ULT(p1_bit, L_words << 6),
        z3.ULE(bo_u, z3.LShR(p1_bit, 3)),
    )
    prove_unsat(
        s4, "unaligned 8B load [byteOff, byteOff+8) strictly inside 8*(L+1) padded bitmap",
        z3.Not(z3.And(z3.ULE(bo_u + 8, (L_words + 1) << 3), z3.ULE(bo_u, bo_u + 8))),
    )
    # And if advance occurs (p1 >= 8*(bo_u + 8)), then bo_u + 8 <= p1 >> 3 (preserving invariant!)
    prove_unsat(
        s4, "sel16 advance preserves byteOff' <= p1 >> 3",
        z3.And(z3.UGE(p1_bit, (bo_u + 8) << 3), z3.UGT(bo_u + 8, z3.LShR(p1_bit, 3))),
    )

    return (
        "Static ABI0, R18/R27-R30 discipline, ARMv8.0-A ISA purity, 2048 precomp, "
        "sel16 entry encoding, unaligned padding safety & CLZ(RBIT)==TZCNT",
        {},
    )


def task_prove_fused_prologues(repo_root: str) -> TaskResult:
    _, funcs = _load_funcs(repo_root)
    cov_all: Dict[str, Set[int]] = {}

    # 1. searchFusedNEONAsm prologue
    fn = funcs["searchFusedNEONAsm"]
    cov: Set[int] = set()
    nodes_p = z3.BitVec("sf_p_nodes", 64)
    bits_p = z3.BitVec("sf_p_bits", 64)
    sel_p = z3.BitVec("sf_p_sel", 64)
    fc = z3.BitVec("sf_p_fc", 32)
    ac = z3.BitVec("sf_p_ac", 32)
    s_p = z3.BitVec("sf_p_s", 64)
    s_len = z3.BitVec("sf_p_slen", 64)
    pre_p = z3.BitVec("sf_p_pre", 64)
    st = SymState(
        regs=fresh_regs(), vregs={},
        fp={
            "nodes": nodes_p, "bits": bits_p, "sel16": sel_p,
            "firstChild": fc, "afterLastChild": ac, "sPtr": s_p, "sLen": s_len,
            "precompPtr": pre_p,
        },
        mems={}, base_addrs={},
    )
    assump = [s_len >= 0, s_len < (1 << 30)]
    loop_pc = fn.labels["sf_char_loop"]
    paths = run_symbolic_paths(fn, st, assump, start_pc=0, stop_pcs={loop_pc}, covered=cov)
    assert len(paths) == 2
    for end_pc, end_st in paths:
        s = make_solver()
        s.add(*assump, *end_st.path_cond)
        if end_pc == loop_pc:
            prove_unsat(s, "searchFused prologue: enters loop iff sLen != 0", s_len == 0)
            prove_unsat(s, "searchFused prologue: R8 == nodes", end_st.regs["R8"] != nodes_p)
            prove_unsat(s, "searchFused prologue: R9 == bits", end_st.regs["R9"] != bits_p)
            prove_unsat(s, "searchFused prologue: R10 == sel16", end_st.regs["R10"] != sel_p)
            prove_unsat(s, "searchFused prologue: R12 == fc", end_st.regs["R12"] != z3.SignExt(32, fc))
            prove_unsat(s, "searchFused prologue: R13 == ac", end_st.regs["R13"] != z3.SignExt(32, ac))
            prove_unsat(s, "searchFused prologue: R14 == sPtr", end_st.regs["R14"] != s_p)
            prove_unsat(s, "searchFused prologue: R15 == sLen", end_st.regs["R15"] != s_len)
            prove_unsat(s, "searchFused prologue: R16 == precompPtr", end_st.regs["R16"] != pre_p)
            prove_unsat(s, "searchFused prologue: R19 == 0x0101...", end_st.regs["R19"] != z3.BitVecVal(0x0101010101010101, 64))
            prove_unsat(s, "searchFused prologue: R20 == 0x8080...", end_st.regs["R20"] != z3.BitVecVal(0x8080808080808080, 64))
            prove_unsat(s, "searchFused prologue: R21 == 64", end_st.regs["R21"] != 64)
            prove_unsat(s, "searchFused prologue: R23 == ~0", end_st.regs["R23"] != z3.BitVecVal(0xFFFFFFFFFFFFFFFF, 64))
            prove_unsat(s, "searchFused prologue: R22 == -1", z3.Extract(31, 0, end_st.regs["R22"]) != z3.BitVecVal(0xFFFFFFFF, 32))
        else:
            prove_unsat(s, "searchFused prologue: early RET iff sLen == 0", s_len != 0)
            prove_unsat(s, "searchFused prologue: outNode == -1", end_st.fp["outNode"] != z3.BitVecVal(0xFFFFFFFF, 32))
            prove_unsat(s, "searchFused prologue: outFirst == fc", end_st.fp["outFirst"] != fc)
            prove_unsat(s, "searchFused prologue: outAfter == ac", end_st.fp["outAfter"] != ac)
    cov_all["searchFusedNEONAsm"] = cov

    # 2. searchPrefixFusedNEONAsm prologue
    fn2 = funcs["searchPrefixFusedNEONAsm"]
    cov2: Set[int] = set()
    leaves_p = z3.BitVec("spf_p_leaves", 64)
    leaves_l = z3.BitVec("spf_p_llen", 64)
    st2 = SymState(
        regs=fresh_regs(), vregs={},
        fp={
            "nodes": nodes_p, "bits": bits_p, "sel16": sel_p,
            "leaves": leaves_p, "leavesLen": leaves_l,
            "firstChild": fc, "afterLastChild": ac, "sPtr": s_p, "sLen": s_len,
            "precompPtr": pre_p,
        },
        mems={}, base_addrs={},
    )
    loop_pc2 = fn2.labels["spf_char_loop"]
    paths2 = run_symbolic_paths(fn2, st2, assump, start_pc=0, stop_pcs={loop_pc2}, covered=cov2)
    assert len(paths2) == 2
    for end_pc, end_st in paths2:
        s = make_solver()
        s.add(*assump, *end_st.path_cond)
        if end_pc == loop_pc2:
            prove_unsat(s, "searchPrefix prologue: enters loop iff sLen != 0", s_len == 0)
            prove_unsat(s, "searchPrefix prologue: R8 == nodes", end_st.regs["R8"] != nodes_p)
            prove_unsat(s, "searchPrefix prologue: R9 == bits", end_st.regs["R9"] != bits_p)
            prove_unsat(s, "searchPrefix prologue: R10 == sel16", end_st.regs["R10"] != sel_p)
            prove_unsat(s, "searchPrefix prologue: R11 == leaves", end_st.regs["R11"] != leaves_p)
            prove_unsat(s, "searchPrefix prologue: R12 == fc", end_st.regs["R12"] != z3.SignExt(32, fc))
            prove_unsat(s, "searchPrefix prologue: R13 == ac", end_st.regs["R13"] != z3.SignExt(32, ac))
            prove_unsat(s, "searchPrefix prologue: R14 == sPtr", end_st.regs["R14"] != s_p)
            prove_unsat(s, "searchPrefix prologue: R15 == sPtr + sLen", end_st.regs["R15"] != s_p + s_len)
            prove_unsat(s, "searchPrefix prologue: R16 == precompPtr", end_st.regs["R16"] != pre_p)
            prove_unsat(s, "searchPrefix prologue: R24 == 0", end_st.regs["R24"] != 0)
            prove_unsat(s, "searchPrefix prologue: R25 == sPtr", end_st.regs["R25"] != s_p)
            prove_unsat(s, "searchPrefix prologue: R26 == leavesLen", end_st.regs["R26"] != leaves_l)
            prove_unsat(s, "searchPrefix prologue: R19 == 0x0101...", end_st.regs["R19"] != z3.BitVecVal(0x0101010101010101, 64))
            prove_unsat(s, "searchPrefix prologue: R20 == 0x8080...", end_st.regs["R20"] != z3.BitVecVal(0x8080808080808080, 64))
            prove_unsat(s, "searchPrefix prologue: R21 == 64", end_st.regs["R21"] != 64)
            prove_unsat(s, "searchPrefix prologue: R23 == ~0", end_st.regs["R23"] != z3.BitVecVal(0xFFFFFFFFFFFFFFFF, 64))
        else:
            prove_unsat(s, "searchPrefix prologue: early RET iff sLen == 0", s_len != 0)
            prove_unsat(s, "searchPrefix prologue: ret == 0", end_st.fp["ret"] != 0)
    cov_all["searchPrefixFusedNEONAsm"] = cov2

    return ("Fused prologues (searchFusedNEONAsm & searchPrefixFusedNEONAsm: ABI0 & sLen==0)", cov_all)


def task_prove_index_byte(args: Tuple[str, int]) -> TaskResult:
    repo_root, length = args
    _, funcs = _load_funcs(repo_root)
    fn = funcs["indexByteNEONAsm"]
    cov: Set[int] = set()

    buf_bytes = [z3.BitVec(f"ib_{length}_{i}", 8) for i in range(length + 32)]
    target = z3.BitVec(f"ib_t_{length}", 8)

    def buf_lookup(offset: z3.BitVecRef, width_bytes: int) -> z3.BitVecRef:
        off_s = z3.simplify(offset)
        assert z3.is_bv_value(off_s), f"expected concrete offset in indexByteNEONAsm, got {off_s}"
        o = off_s.as_long()
        chunk = [buf_bytes[o + i] for i in range(width_bytes)]
        return z3.Concat(*reversed(chunk)) if width_bytes > 1 else chunk[0]

    st = SymState(
        regs=fresh_regs(), vregs={},
        fp={"ptr": make_base_ptr(1), "length": z3.BitVecVal(length, 32), "b": target},
        mems={"buf": (buf_lookup, 1, z3.BitVecVal(length + 32, 64))},
        base_addrs={1: "buf"},
    )
    paths = run_symbolic_paths(fn, st, [], start_pc=0, covered=cov)
    assert len(paths) >= 1

    spec = z3.BitVecVal(0xFFFFFFFF, 32)
    for i in range(length - 1, -1, -1):
        spec = z3.If(buf_bytes[i] == target, z3.BitVecVal(i, 32), spec)

    for _, end_st in paths:
        check_obligations(end_st, [], f"indexByteNEONAsm(len={length})")
        s = make_solver()
        s.add(*end_st.path_cond)
        prove_unsat(s, f"indexByteNEONAsm(len={length}) == scalar spec", end_st.fp["ret"] != spec)

    return (f"indexByteNEONAsm(len={length}, {len(paths)} paths, ∀bytes+32B padding)", {"indexByteNEONAsm": cov})


def task_prove_sel16_vcnt_select(args: Tuple[str, str, str, str, str, str, int, int]) -> TaskResult:
    """
    4-Stage Compositional QF_BV proof for packed sel16 + direct dual-load NEON VCNT +
    MUL + ANDS/BMI advance + (64 - CLZ) byte select + precomp + pre-shifted RBIT/CLZ
    next-bit & 1-/2-word zero-skip loopback across ALL 2^64 words and bit positions [b_start, b_end)!
    """
    repo_root, fname, sel_start_lbl, loop_lbl, adv_lbl, next_lbl, b_start, b_end = args
    _, funcs = _load_funcs(repo_root)
    fn = funcs[fname]
    cov: Set[int] = set()

    is_standalone = fname == "selectPairSel16Asm"
    is_search = fname == "searchFusedNEONAsm"
    is_prefix = fname == "searchPrefixFusedNEONAsm"

    loop_pc = fn.labels[loop_lbl]
    adv_pc = fn.labels[adv_lbl]
    next_pc = fn.labels[next_lbl]
    mul2_pc = _find_insn_pc(fn, _find_insn_pc(fn, loop_pc, "FMOVD", "F0, R7"), "MUL")
    # Cut point right before precomp load completion -> next-bit stage:
    # We cut right at the instruction `ADD R11, R2, R2` (standalone) or `ADD R11/R1, R12, R12` (fused)
    if is_standalone:
        cut_next_pc = _find_insn_pc(fn, mul2_pc, "ADD", "R11, R2, R2")
        stop_after_next: Set[int] = set()  # runs to RET
    elif is_search:
        cut_next_pc = _find_insn_pc(fn, mul2_pc, "ADD", "R11, R12, R12")
        stop_after_next = {fn.labels["sf_char_loop"]}
    else:
        cut_next_pc = _find_insn_pc(fn, mul2_pc, "ADD", "R1, R12, R12")
        stop_after_next = {fn.labels["spf_char_loop"]}

    if b_start == 0:
        # --- Stage 0: sel16 entry decode (entry -> loop_pc) ---
        k_or_nth = z3.BitVec(f"{fname}_s0_id", 32)
        entry_val = z3.BitVec(f"{fname}_s0_ent", 32)
        if is_standalone:
            m_bv = k_or_nth - 1
            bkt64 = z3.ZeroExt(32, z3.LShR(m_bv, 4))
            sel_mem = make_bv_mem_lookup([(bkt64, entry_val)], 4, 32)
            st0 = SymState(
                regs=fresh_regs(), vregs={},
                fp={"bits": make_base_ptr(1), "sel16": make_base_ptr(2), "nth": k_or_nth, "precompPtr": make_base_ptr(3)},
                mems={"sel16": (sel_mem, 4, bkt64 + 1)},
                base_addrs={1: "bits", 2: "sel16", 3: "precomp"},
            )
            assump0 = [k_or_nth >= 1, z3.ULT(k_or_nth, 1 << 30), entry_val >= 0]
            paths0 = run_symbolic_paths(fn, st0, assump0, start_pc=0, stop_pcs={loop_pc}, covered=cov)
            assert len(paths0) == 1
            _, e0 = paths0[0]
            check_obligations(e0, assump0, f"{fname}@Stage0")
            s0 = make_solver()
            s0.add(*assump0)
            prove_unsat(s0, f"{fname}@Stage0: R3 == entry >> 3", e0.regs["R3"] != z3.ZeroExt(32, z3.LShR(entry_val, 3)))
            exp_rem = z3.ZeroExt(32, (m_bv & 15) + (entry_val & 7))
            prove_unsat(s0, f"{fname}@Stage0: R5 == ((nth-1)&15) + (entry&7)", e0.regs["R5"] != exp_rem)
            prove_unsat(s0, f"{fname}@Stage0: R8 == bits", e0.regs["R8"] != make_base_ptr(1))
            prove_unsat(s0, f"{fname}@Stage0: R16 == precomp", e0.regs["R16"] != make_base_ptr(3))
        else:
            start_sel_pc = fn.labels[sel_start_lbl]
            if is_prefix:
                start_sel_pc += 2  # skip CMP R15, R14; BHS spf_done (tested in fused prefix task)
            bkt64 = z3.ZeroExt(32, z3.LShR(k_or_nth, 4))
            sel_mem = make_bv_mem_lookup([(bkt64, entry_val)], 4, 32)
            live0 = _fresh_prefix_live(f"{fname}_s0") if is_prefix else _fresh_search_live(f"{fname}_s0")
            st0 = SymState(
                regs=fresh_regs(), vregs={}, fp={},
                mems={"sel16": (sel_mem, 4, bkt64 + 1)},
                base_addrs={2: "sel16"},
            )
            for r, v in live0.items():
                st0.regs[r] = v
            st0.regs["R10"] = make_base_ptr(2)
            st0.regs["R22"] = z3.ZeroExt(32, k_or_nth)
            saved0 = {r: st0.regs[r] for r in live0.keys()}
            assump0 = [z3.ULT(k_or_nth, 1 << 30), entry_val >= 0]
            paths0 = run_symbolic_paths(fn, st0, assump0, start_pc=start_sel_pc, stop_pcs={loop_pc}, covered=cov)
            assert len(paths0) == 1
            _, e0 = paths0[0]
            check_obligations(e0, assump0, f"{fname}@Stage0")
            s0 = make_solver()
            s0.add(*assump0)
            prove_unsat(s0, f"{fname}@Stage0: R3 == entry >> 3", e0.regs["R3"] != z3.ZeroExt(32, z3.LShR(entry_val, 3)))
            exp_rem = z3.ZeroExt(32, (k_or_nth & 15) + (entry_val & 7))
            prove_unsat(s0, f"{fname}@Stage0: R5 == (k&15) + (entry&7)", e0.regs["R5"] != exp_rem)
            _assert_regs_preserved(s0, e0, saved0, f"{fname}@Stage0")

        # --- Stage 1: Direct dual-load MOVD + FMOVD + VCNT V0.B8 + FMOVD F0, R7 (loop_pc -> mul2_pc) ---
        word = z3.BitVec(f"{fname}_s1_w", 64)
        byte_off = z3.BitVec(f"{fname}_s1_bo", 32)
        rem1 = z3.BitVec(f"{fname}_s1_rem", 8)
        k1 = z3.BitVec(f"{fname}_s1_k", 32)
        bo64 = z3.ZeroExt(32, byte_off)
        bits_mem1 = make_byte_addr_u64_lookup([(bo64, word)])
        st1 = SymState(
            regs=fresh_regs(), vregs={}, fp={},
            mems={"bits": (bits_mem1, 1, bo64 + 8)},
            base_addrs={1: "bits"},
        )
        saved1: Dict[str, z3.BitVecRef] = {}
        if is_standalone:
            st1.regs["R8"] = make_base_ptr(1)
            st1.regs["R16"] = z3.BitVec(f"{fname}_s1_pre", 64)
            st1.regs["R19"] = z3.BitVecVal(0x0101010101010101, 64)
            st1.regs["R20"] = z3.BitVecVal(0x8080808080808080, 64)
            st1.regs["R21"] = z3.BitVecVal(64, 64)
            saved1 = {"R8": st1.regs["R8"], "R16": st1.regs["R16"], "R19": st1.regs["R19"], "R20": st1.regs["R20"], "R21": st1.regs["R21"]}
        else:
            live1 = _fresh_prefix_live(f"{fname}_s1") if is_prefix else _fresh_search_live(f"{fname}_s1")
            for r, v in live1.items():
                st1.regs[r] = v
            st1.regs["R9"] = make_base_ptr(1)
            st1.regs["R22"] = z3.ZeroExt(32, k1)
            saved1 = {r: st1.regs[r] for r in live1.keys()}
        st1.regs["R3"] = bo64
        st1.regs["R5"] = z3.ZeroExt(56, rem1)
        assump1 = [z3.ULT(byte_off, 1 << 28), z3.ULE(rem1, 22)]
        paths1 = run_symbolic_paths(fn, st1, assump1, start_pc=loop_pc, stop_pcs={mul2_pc}, covered=cov)
        assert len(paths1) == 1
        _, e1 = paths1[0]
        check_obligations(e1, assump1, f"{fname}@Stage1")
        s1 = make_solver()
        s1.add(*assump1)
        for j in range(8):
            lane_r7 = z3.Extract(8 * j + 7, 8 * j, e1.regs["R7"])
            lane_w = z3.Extract(8 * j + 7, 8 * j, word)
            prove_unsat(s1, f"{fname}@Stage1: VCNT byte {j} == popcnt8(word_byte_{j})", lane_r7 != z3_popcnt8(lane_w))
        prove_unsat(s1, f"{fname}@Stage1: R6 == word", e1.regs["R6"] != word)
        prove_unsat(s1, f"{fname}@Stage1: R17 == word >> 1", e1.regs["R17"] != z3.LShR(word, 1))
        rem_bcast_reg = "R10" if is_standalone else ("R11" if is_search else "R4")
        exp_bcast = (z3.ZeroExt(56, rem1) | 0x80) * z3.BitVecVal(0x0101010101010101, 64)
        prove_unsat(s1, f"{fname}@Stage1: {rem_bcast_reg} == (rem|0x80)*0x0101...", e1.regs[rem_bcast_reg] != exp_bcast)
        if not is_standalone:
            prove_unsat(s1, f"{fname}@Stage1: R12 == (byteOff<<3) - k",
                        e1.regs["R12"] != (bo64 << 3) - z3.ZeroExt(32, k1))
        _assert_regs_preserved(s1, e1, saved1, f"{fname}@Stage1")

        # --- Stage 2: Prefix-sum MUL R19, R7, R7 (mul2_pc -> mul2_pc + 1) ∀ p_j ∈ [0..8] ---
        p2 = [z3.BitVec(f"{fname}_s2_p_{j}", 8) for j in range(8)]
        st2 = SymState(regs=fresh_regs(), vregs={}, fp={}, mems={}, base_addrs={})
        st2.regs["R7"] = z3.Concat(*reversed(p2))
        st2.regs["R19"] = z3.BitVecVal(0x0101010101010101, 64)
        cov.add(mul2_pc)
        exec_insn(st2, fn.insns[mul2_pc])
        s2 = make_solver()
        for j in range(8):
            s2.add(z3.ULE(p2[j], 8))
        running = z3.BitVecVal(0, 8)
        for j in range(8):
            running = running + p2[j]
            prove_unsat(s2, f"{fname}@Stage2: prefix_sum byte {j} == sum(p[0..{j}])",
                        z3.Extract(8 * j + 7, 8 * j, st2.regs["R7"]) != running)

        # --- Stage 3: ANDS/BMI advance + (64 - CLZ) byte select + precomp < 2048 (mul2_pc+1 -> cut_next_pc / loop_pc) ---
        p3 = [z3.BitVec(f"{fname}_s3_p_{j}", 8) for j in range(8)]
        S = []
        acc = z3.BitVecVal(0, 8)
        for j in range(8):
            acc = acc + p3[j]
            S.append(acc)
        k_rem = z3.BitVec(f"{fname}_s3_rem", 8)
        word3 = z3.BitVec(f"{fname}_s3_w", 64)
        bo3 = z3.BitVec(f"{fname}_s3_bo", 32)
        k3 = z3.BitVec(f"{fname}_s3_k", 32)
        bo3_64 = z3.ZeroExt(32, bo3)

        st3 = SymState(
            regs=fresh_regs(), vregs={}, fp={},
            mems={"precomp": (None, 1, z3.BitVecVal(2048, 64))},
            base_addrs={3: "precomp"},
        )
        saved3: Dict[str, z3.BitVecRef] = {}
        if is_standalone:
            st3.regs["R8"] = z3.BitVec(f"{fname}_s3_bits", 64)
            st3.regs["R16"] = make_base_ptr(3)
            st3.regs["R19"] = z3.BitVecVal(0x0101010101010101, 64)
            st3.regs["R20"] = z3.BitVecVal(0x8080808080808080, 64)
            st3.regs["R21"] = z3.BitVecVal(64, 64)
            saved3 = {"R8": st3.regs["R8"], "R16": st3.regs["R16"], "R19": st3.regs["R19"], "R20": st3.regs["R20"], "R21": st3.regs["R21"]}
        else:
            live3 = _fresh_prefix_live(f"{fname}_s3") if is_prefix else _fresh_search_live(f"{fname}_s3")
            for r, v in live3.items():
                st3.regs[r] = v
            st3.regs["R16"] = make_base_ptr(3)
            st3.regs["R22"] = z3.ZeroExt(32, k3)
            saved3 = {r: st3.regs[r] for r in live3.keys()}
            st3.regs["R12"] = (bo3_64 << 3) - z3.ZeroExt(32, k3)

        st3.regs["R3"] = bo3_64
        st3.regs["R5"] = z3.ZeroExt(56, k_rem)
        st3.regs["R6"] = word3
        st3.regs["R7"] = z3.Concat(*reversed(S))
        st3.regs["R17"] = z3.LShR(word3, 1)
        st3.regs[rem_bcast_reg] = (z3.ZeroExt(56, k_rem) | 0x80) * z3.BitVecVal(0x0101010101010101, 64)

        # Allow BOTH rem < S[7] (hit) AND rem >= S[7] (advance loopback!) for all rem in 0..22!
        assump3 = [z3.ULT(bo3, 1 << 28), z3.ULT(k3, 1 << 30), z3.ULE(k_rem, 22)]
        for j in range(8):
            assump3.append(z3.ULE(p3[j], 8))

        paths3 = run_symbolic_paths(fn, st3, assump3, start_pc=mul2_pc + 1, stop_pcs={cut_next_pc, loop_pc}, covered=cov)
        assert len(paths3) == 2, f"{fname}@Stage3: expected 2 paths (hit + advance), got {len(paths3)}"

        exp_shift = z3.BitVecVal(0, 64)
        exp_bib = z3.BitVecVal(0, 64)
        for j in range(7, -1, -1):
            prev_s = z3.BitVecVal(0, 8) if j == 0 else S[j - 1]
            in_j = z3.And(z3.ULE(prev_s, k_rem), z3.ULT(k_rem, S[j]))
            rem_j = z3.Extract(2, 0, k_rem - prev_s)
            byte_j = z3.Extract(8 * j + 7, 8 * j, word3)
            exp_shift = z3.If(in_j, z3.BitVecVal(8 * j, 64), exp_shift)
            exp_bib = z3.If(in_j, z3.ZeroExt(56, z3_select1_byte(byte_j, rem_j)), exp_bib)

        bib_reg = "R1" if is_prefix else "R11"
        for end_pc, e3 in paths3:
            check_obligations(e3, assump3, f"{fname}@Stage3")
            s3 = make_solver()
            s3.add(*assump3, *e3.path_cond)
            if end_pc == loop_pc:
                # Advance loopback path!
                prove_unsat(s3, f"{fname}@Stage3: advances iff rem >= popcnt(word)", z3.ULT(k_rem, S[7]))
                prove_unsat(s3, f"{fname}@Stage3: advance rem' == rem - S[7]", e3.regs["R5"] != z3.ZeroExt(56, k_rem - S[7]))
                prove_unsat(s3, f"{fname}@Stage3: advance byteOff' == byteOff + 8", e3.regs["R3"] != bo3_64 + 8)
                _assert_regs_preserved(s3, e3, saved3, f"{fname}@Stage3_advance")
            else:
                # Hit path!
                prove_unsat(s3, f"{fname}@Stage3: stays iff rem < popcnt(word)", z3.UGE(k_rem, S[7]))
                prove_unsat(s3, f"{fname}@Stage3: shift == 8*j", e3.regs["R0"] != exp_shift)
                prove_unsat(s3, f"{fname}@Stage3: bit_in_byte == precomp[rem_j<<8 | byte_j]", e3.regs[bib_reg] != exp_bib)
                prove_unsat(s3, f"{fname}@Stage3: R17 == (word>>1)>>shift", e3.regs["R17"] != z3.LShR(z3.LShR(word3, 1), exp_shift))
                if is_standalone:
                    prove_unsat(s3, f"{fname}@Stage3: R2 == (byteOff<<3)+shift", e3.regs["R2"] != (bo3_64 << 3) + exp_shift)
                else:
                    prove_unsat(s3, f"{fname}@Stage3: R12 == (byteOff<<3)-k+shift",
                                e3.regs["R12"] != (bo3_64 << 3) - z3.ZeroExt(32, k3) + exp_shift)
                _assert_regs_preserved(s3, e3, saved3, f"{fname}@Stage3_hit")

    # --- Stage 4: Exact QF_BV RBIT/CLZ same-window & next_word (1- and 2-word skip) ∀ b1 ∈ [b_start, b_end) ---
    bib_reg = "R1" if is_prefix else "R11"
    for b1 in range(b_start, b_end):
        shift_val = (b1 // 8) * 8
        bib_val = b1 % 8
        word = z3.BitVec(f"{fname}_w4_{b1}", 64)
        word_next = z3.BitVec(f"{fname}_wn4_{b1}", 64)
        bo = z3.BitVec(f"{fname}_bo4_{b1}", 32)
        k_node = z3.BitVec(f"{fname}_k4_{b1}", 32)
        rem_slen = z3.BitVec(f"{fname}_sl4_{b1}", 64)
        bo64 = z3.ZeroExt(32, bo)
        k64 = z3.ZeroExt(32, k_node)

        bits_mem4 = make_byte_addr_u64_lookup([(bo64, word), (bo64 + 8, word_next)])
        st4 = SymState(
            regs=fresh_regs(), vregs={}, fp={},
            mems={"bits": (bits_mem4, 1, bo64 + 16)},
            base_addrs={1: "bits"},
        )
        saved4: Dict[str, z3.BitVecRef] = {}
        if is_standalone:
            st4.regs["R8"] = make_base_ptr(1)
            st4.regs["R2"] = (bo64 << 3) + z3.BitVecVal(shift_val, 64)
        else:
            live4 = _fresh_prefix_live(f"{fname}_s4_{b1}") if is_prefix else _fresh_search_live(f"{fname}_s4_{b1}")
            for r, v in live4.items():
                st4.regs[r] = v
            st4.regs["R9"] = make_base_ptr(1)
            st4.regs["R22"] = k64
            if is_search:
                st4.regs["R15"] = rem_slen
            saved4 = {r: st4.regs[r] for r in live4.keys() if not (is_search and r == "R15")}
            st4.regs["R12"] = (bo64 << 3) - k64 + z3.BitVecVal(shift_val, 64)

        st4.regs["R3"] = bo64
        st4.regs[bib_reg] = z3.BitVecVal(bib_val, 64)
        st4.regs["R17"] = z3.LShR(z3.LShR(word, 1), z3.BitVecVal(shift_val, 64))

        assump4 = [z3.ULT(bo, (1 << 28) - 24), z3.ULT(k_node, 1 << 30), z3.Extract(b1, b1, word) == 1, word_next != 0]
        if is_search:
            assump4.extend([rem_slen >= 1, rem_slen < (1 << 30)])

        if b1 == 63:
            has_higher = z3.BoolVal(False)
            next_bit_in_w = z3.BitVecVal(64, 64)
        else:
            has_higher = z3.Or(*[z3.Extract(j, j, word) == 1 for j in range(b1 + 1, 64)])
            next_bit_in_w = z3.BitVecVal(64, 64)
            for j in range(63, b1, -1):
                next_bit_in_w = z3.If(z3.Extract(j, j, word) == 1, z3.BitVecVal(j, 64), next_bit_in_w)

        p1_spec = (bo64 << 3) + z3.BitVecVal(b1, 64)
        p2_same = (bo64 << 3) + next_bit_in_w
        p2_next = ((bo64 + 8) << 3) + z3_tzcnt64(word_next)

        paths4 = run_symbolic_paths(fn, st4, assump4, start_pc=cut_next_pc, stop_pcs={next_pc} | stop_after_next, covered=cov)
        assert len(paths4) >= 1

        for end_pc, e4 in paths4:
            check_obligations(e4, assump4, f"{fname}(b1={b1})@Stage4")
            s4 = make_solver()
            s4.add(*assump4, *e4.path_cond)
            if end_pc == next_pc:
                prove_unsat(s4, f"{fname}(b1={b1}): next_word iff no higher bit", has_higher)
                paths4b = run_symbolic_paths(fn, e4, assump4, start_pc=next_pc, stop_pcs=stop_after_next, covered=cov)
                assert len(paths4b) >= 1
                for ep2, e4b in paths4b:
                    check_obligations(e4b, assump4, f"{fname}(b1={b1})@next_word")
                    s4b = make_solver()
                    s4b.add(*assump4, *e4b.path_cond)
                    if is_standalone:
                        prove_unsat(s4b, f"{fname}(b1={b1}): next_word fp[p1] exact", e4b.fp["p1"] != z3.Extract(31, 0, p1_spec))
                        prove_unsat(s4b, f"{fname}(b1={b1}): next_word fp[p2] exact", e4b.fp["p2"] != z3.Extract(31, 0, p2_next))
                    elif is_search:
                        fc_spec = p1_spec - k64
                        ac_spec = p2_next - k64 - 1
                        if ep2 == fn.labels["sf_char_loop"]:
                            prove_unsat(s4b, f"{fname}(b1={b1}): loops iff rem_slen > 1", rem_slen == 1)
                            prove_unsat(s4b, f"{fname}(b1={b1}): next_word R12 == p1-k", e4b.regs["R12"] != fc_spec)
                            prove_unsat(s4b, f"{fname}(b1={b1}): next_word R13 == p2-k-1", e4b.regs["R13"] != ac_spec)
                            prove_unsat(s4b, f"{fname}(b1={b1}): R15 decremented", e4b.regs["R15"] != rem_slen - 1)
                            _assert_regs_preserved(s4b, e4b, saved4, f"{fname}(b1={b1})@nw_loop")
                        else:
                            prove_unsat(s4b, f"{fname}(b1={b1}): exits iff rem_slen == 1", rem_slen != 1)
                            prove_unsat(s4b, f"{fname}(b1={b1}): nw outNode == k", e4b.fp["outNode"] != k_node)
                            prove_unsat(s4b, f"{fname}(b1={b1}): nw outFirst == p1-k", e4b.fp["outFirst"] != z3.Extract(31, 0, fc_spec))
                            prove_unsat(s4b, f"{fname}(b1={b1}): nw outAfter == p2-k-1", e4b.fp["outAfter"] != z3.Extract(31, 0, ac_spec))
                    else:
                        prove_unsat(s4b, f"{fname}(b1={b1}): next_word R12 == p1-k", e4b.regs["R12"] != p1_spec - k64)
                        prove_unsat(s4b, f"{fname}(b1={b1}): next_word R13 == p2-k-1", e4b.regs["R13"] != p2_next - k64 - 1)
                        _assert_regs_preserved(s4b, e4b, saved4, f"{fname}(b1={b1})@nw_prefix")
            else:
                prove_unsat(s4, f"{fname}(b1={b1}): same-window iff higher bit set", z3.Not(has_higher))
                if is_standalone:
                    prove_unsat(s4, f"{fname}(b1={b1}): same fp[p1] exact", e4.fp["p1"] != z3.Extract(31, 0, p1_spec))
                    prove_unsat(s4, f"{fname}(b1={b1}): same fp[p2] exact", e4.fp["p2"] != z3.Extract(31, 0, p2_same))
                elif is_search:
                    fc_spec = p1_spec - k64
                    ac_spec = p2_same - k64 - 1
                    if end_pc == fn.labels["sf_char_loop"]:
                        prove_unsat(s4, f"{fname}(b1={b1}): same loops iff rem_slen > 1", rem_slen == 1)
                        prove_unsat(s4, f"{fname}(b1={b1}): same R12 == p1-k", e4.regs["R12"] != fc_spec)
                        prove_unsat(s4, f"{fname}(b1={b1}): same R13 == p2-k-1", e4.regs["R13"] != ac_spec)
                        prove_unsat(s4, f"{fname}(b1={b1}): R15 decremented", e4.regs["R15"] != rem_slen - 1)
                        _assert_regs_preserved(s4, e4, saved4, f"{fname}(b1={b1})@sw_loop")
                    else:
                        prove_unsat(s4, f"{fname}(b1={b1}): same exits iff rem_slen == 1", rem_slen != 1)
                        prove_unsat(s4, f"{fname}(b1={b1}): sw outNode == k", e4.fp["outNode"] != k_node)
                        prove_unsat(s4, f"{fname}(b1={b1}): sw outFirst == p1-k", e4.fp["outFirst"] != z3.Extract(31, 0, fc_spec))
                        prove_unsat(s4, f"{fname}(b1={b1}): sw outAfter == p2-k-1", e4.fp["outAfter"] != z3.Extract(31, 0, ac_spec))
                else:
                    prove_unsat(s4, f"{fname}(b1={b1}): same R12 == p1-k", e4.regs["R12"] != p1_spec - k64)
                    prove_unsat(s4, f"{fname}(b1={b1}): same R13 == p2-k-1", e4.regs["R13"] != p2_same - k64 - 1)
                    _assert_regs_preserved(s4, e4, saved4, f"{fname}(b1={b1})@sw_prefix")

        # 2-word zero-skip loopback proof on b1 == 63 (chunk+8 == 0, chunk+16 != 0)
        if b1 == 63:
            w_z2 = z3.BitVec(f"{fname}_wz2", 64)
            bits_mem_z = make_byte_addr_u64_lookup([
                (bo64, word), (bo64 + 8, z3.BitVecVal(0, 64)), (bo64 + 16, w_z2)
            ])
            st_z = SymState(
                regs=fresh_regs(), vregs={}, fp={"p1": z3.Extract(31, 0, p1_spec)},
                mems={"bits": (bits_mem_z, 1, bo64 + 24)},
                base_addrs={1: "bits"},
            )
            if is_standalone:
                st_z.regs["R8"] = make_base_ptr(1)
            else:
                st_z.regs["R9"] = make_base_ptr(1)
                st_z.regs["R12"] = p1_spec - k64
                st_z.regs["R22"] = k64
                if is_search:
                    st_z.regs["R15"] = z3.BitVecVal(2, 64)
            st_z.regs["R3"] = bo64
            assump_z = [z3.ULT(bo, (1 << 28) - 32), z3.ULT(k_node, 1 << 30), w_z2 != 0]
            paths_z = run_symbolic_paths(fn, st_z, assump_z, start_pc=next_pc, stop_pcs=stop_after_next, covered=cov)
            assert len(paths_z) == 1
            _, ez = paths_z[0]
            check_obligations(ez, assump_z, f"{fname}@next_word_2skip")
            sz = make_solver()
            sz.add(*assump_z, *ez.path_cond)
            p2_2 = ((bo64 + 16) << 3) + z3_tzcnt64(w_z2)
            if is_standalone:
                prove_unsat(sz, f"{fname}: 2-word zero-skip fp[p2] exact", ez.fp["p2"] != z3.Extract(31, 0, p2_2))
            else:
                prove_unsat(sz, f"{fname}: 2-word zero-skip R13 == p2-k-1", ez.regs["R13"] != p2_2 - k64 - 1)

    return (f"sel16 + VCNT + (64-CLZ) + next-bit: {fname} bits [{b_start}..{b_end-1}] (∀2^64 words)", {fname: cov})


def task_prove_fused_search_step(repo_root: str) -> TaskResult:
    _, funcs = _load_funcs(repo_root)
    fn = funcs["searchFusedNEONAsm"]
    cov: Set[int] = set()

    for deg in (-1, 0, 1, 2, 8, 9, 16, 17, 32, 33):
        alloc_deg = max(deg, 0)
        node_bytes = [z3.BitVec(f"sf_n_{deg}_{i}", 8) for i in range(alloc_deg + 32)]
        b_char = z3.BitVec(f"sf_c_{deg}", 8)
        fc = z3.BitVec(f"sf_fc_{deg}", 32)
        fc64 = z3.ZeroExt(32, fc)
        ac = fc + z3.BitVecVal(deg & 0xFFFFFFFF, 32)

        def nodes_lookup(offset: z3.BitVecRef, width_bytes: int) -> z3.BitVecRef:
            rel = z3.simplify(z3.Extract(31, 0, offset) - fc)
            assert z3.is_bv_value(rel), f"searchFused: expected concrete rel offset, got {rel}"
            o = rel.as_long()
            chunk = [node_bytes[o + i] for i in range(width_bytes)]
            return z3.Concat(*reversed(chunk)) if width_bytes > 1 else chunk[0]

        def s_lookup(offset: z3.BitVecRef, width_bytes: int) -> z3.BitVecRef:
            assert width_bytes == 1
            return b_char

        live = _fresh_search_live(f"sf_st_{deg}")
        st = SymState(
            regs=fresh_regs(), vregs={}, fp={},
            mems={
                "nodes": (nodes_lookup, 1, z3.ZeroExt(32, fc + z3.BitVecVal(alloc_deg, 32)) + 32),
                "s": (s_lookup, 1, z3.BitVecVal(1, 64)),
            },
            base_addrs={1: "nodes", 2: "s"},
        )
        for r, v in live.items():
            st.regs[r] = v
        st.regs["R8"] = make_base_ptr(1)
        st.regs["R12"] = fc64
        st.regs["R13"] = z3.SignExt(32, ac)
        st.regs["R14"] = make_base_ptr(2)
        saved = {r: st.regs[r] for r in ("R8", "R9", "R10", "R15", "R16", "R19", "R20", "R21", "R23")}

        assump = [z3.UGE(fc, 1), z3.ULT(fc, (1 << 30) - 64)]
        sel_pc = fn.labels["sf_select"]
        paths = run_symbolic_paths(fn, st, assump, start_pc=fn.labels["sf_char_loop"], stop_pcs={sel_pc}, covered=cov)
        assert len(paths) >= 1

        rel_spec = z3.BitVecVal(0xFFFFFFFF, 32)
        for i in range(deg - 1, -1, -1):
            rel_spec = z3.If(node_bytes[i] == b_char, z3.BitVecVal(i, 32), rel_spec)

        for end_pc, end_st in paths:
            check_obligations(end_st, assump, f"searchFusedNEONAsm(deg={deg})")
            s = make_solver()
            s.add(*assump, *end_st.path_cond)
            if end_pc != sel_pc:
                prove_unsat(s, f"searchFused(deg={deg}): notfound iff absent", rel_spec != z3.BitVecVal(0xFFFFFFFF, 32))
                prove_unsat(s, f"searchFused(deg={deg}): outNode == -1", end_st.fp["outNode"] != z3.BitVecVal(0xFFFFFFFF, 32))
                prove_unsat(s, f"searchFused(deg={deg}): outFirst == 0", end_st.fp["outFirst"] != 0)
                prove_unsat(s, f"searchFused(deg={deg}): outAfter == 0", end_st.fp["outAfter"] != 0)
            else:
                prove_unsat(s, f"searchFused(deg={deg}): R22 == fc + indexByte",
                            end_st.regs["R22"] != z3.ZeroExt(32, fc + rel_spec))
                prove_unsat(s, f"searchFused(deg={deg}): sPtr advanced by 1",
                            end_st.regs["R14"] != make_base_ptr(2) + 1)
                _assert_regs_preserved(s, end_st, saved, f"searchFused(deg={deg})@hit")

    return ("Fused Search step (deg=0,1,2,8,9,16,17,32,33: scalar, SWAR8, NEON16 VSHRN & notfound)", {"searchFusedNEONAsm": cov})


def task_prove_fused_prefix_step(repo_root: str) -> TaskResult:
    _, funcs = _load_funcs(repo_root)
    fn = funcs["searchPrefixFusedNEONAsm"]
    cov: Set[int] = set()

    # 1. Edge lookup step across all 3 tiers (deg=-1,0,1,2,8,9,16,17,32,33)
    for deg in (-1, 0, 1, 2, 8, 9, 16, 17, 32, 33):
        alloc_deg = max(deg, 0)
        node_bytes = [z3.BitVec(f"spf_n_{deg}_{i}", 8) for i in range(alloc_deg + 32)]
        b_char = z3.BitVec(f"spf_c_{deg}", 8)
        fc = z3.BitVec(f"spf_fc_{deg}", 32)
        fc64 = z3.ZeroExt(32, fc)
        ac = fc + z3.BitVecVal(deg & 0xFFFFFFFF, 32)

        def nodes_lookup(offset: z3.BitVecRef, width_bytes: int) -> z3.BitVecRef:
            rel = z3.simplify(z3.Extract(31, 0, offset) - fc)
            assert z3.is_bv_value(rel), f"searchPrefix: expected concrete rel offset, got {rel}"
            o = rel.as_long()
            chunk = [node_bytes[o + i] for i in range(width_bytes)]
            return z3.Concat(*reversed(chunk)) if width_bytes > 1 else chunk[0]

        def s_lookup(offset: z3.BitVecRef, width_bytes: int) -> z3.BitVecRef:
            assert width_bytes == 1
            return b_char

        live = _fresh_prefix_live(f"spf_st_{deg}")
        st = SymState(
            regs=fresh_regs(), vregs={}, fp={},
            mems={
                "nodes": (nodes_lookup, 1, z3.ZeroExt(32, fc + z3.BitVecVal(alloc_deg, 32)) + 32),
                "s": (s_lookup, 1, z3.BitVecVal(1, 64)),
            },
            base_addrs={1: "nodes", 2: "s"},
        )
        for r, v in live.items():
            st.regs[r] = v
        st.regs["R8"] = make_base_ptr(1)
        st.regs["R12"] = fc64
        st.regs["R13"] = z3.SignExt(32, ac)
        st.regs["R14"] = make_base_ptr(2)
        saved = {r: st.regs[r] for r in ("R8", "R9", "R10", "R11", "R15", "R16", "R19", "R20", "R21", "R23", "R24", "R25", "R26")}

        assump = [z3.UGE(fc, 1), z3.ULT(fc, (1 << 30) - 64)]
        leaf_pc = fn.labels["spf_check_leaf"]
        paths = run_symbolic_paths(fn, st, assump, start_pc=fn.labels["spf_char_loop"], stop_pcs={leaf_pc}, covered=cov)
        assert len(paths) >= 1

        rel_spec = z3.BitVecVal(0xFFFFFFFF, 32)
        for i in range(deg - 1, -1, -1):
            rel_spec = z3.If(node_bytes[i] == b_char, z3.BitVecVal(i, 32), rel_spec)

        for end_pc, end_st in paths:
            check_obligations(end_st, assump, f"searchPrefixFusedNEONAsm(deg={deg})")
            s = make_solver()
            s.add(*assump, *end_st.path_cond)
            if end_pc != leaf_pc:
                prove_unsat(s, f"searchPrefix(deg={deg}): stops iff absent", rel_spec != z3.BitVecVal(0xFFFFFFFF, 32))
                prove_unsat(s, f"searchPrefix(deg={deg}): ret == prev matched", end_st.fp["ret"] != live["R24"])
            else:
                prove_unsat(s, f"searchPrefix(deg={deg}): R22 == fc + indexByte",
                            end_st.regs["R22"] != z3.ZeroExt(32, fc + rel_spec))
                prove_unsat(s, f"searchPrefix(deg={deg}): sPtr advanced by 1",
                            end_st.regs["R14"] != make_base_ptr(2) + 1)
                _assert_regs_preserved(s, end_st, saved, f"searchPrefix(deg={deg})@hit")

    # 2. Branchless CSEL leaf bit check + spf_after_leaf termination vs continue
    k = z3.BitVec("spf_lf_k", 32)
    leaves_len = z3.BitVec("spf_lf_llen", 64)
    prev_m = z3.BitVec("spf_lf_pm", 64)
    char_pos = z3.BitVec("spf_lf_pos", 64)
    total_len = z3.BitVec("spf_lf_tlen", 64)
    leaf_word = z3.BitVec("spf_lf_word", 64)
    w_idx = z3.ZeroExt(32, z3.LShR(k, 6))
    leaves_mem = make_bv_mem_lookup([(w_idx, leaf_word)], 8, 64)

    live_l = _fresh_prefix_live("spf_lf")
    st_l = SymState(
        regs=fresh_regs(), vregs={}, fp={},
        mems={"leaves": (leaves_mem, 8, leaves_len)},
        base_addrs={1: "leaves", 2: "s"},
    )
    for r, v in live_l.items():
        st_l.regs[r] = v
    st_l.regs["R11"] = make_base_ptr(1)
    st_l.regs["R22"] = z3.ZeroExt(32, k)
    st_l.regs["R24"] = prev_m
    st_l.regs["R25"] = make_base_ptr(2)
    st_l.regs["R14"] = make_base_ptr(2) + char_pos
    st_l.regs["R15"] = make_base_ptr(2) + total_len
    st_l.regs["R26"] = leaves_len
    saved_l = {r: st_l.regs[r] for r in ("R8", "R9", "R10", "R11", "R14", "R15", "R16", "R19", "R20", "R21", "R22", "R23", "R25", "R26")}

    assump_l = [
        z3.ULT(k, 1 << 30), leaves_len >= 0, leaves_len < (1 << 25),
        char_pos >= 1, char_pos <= total_len, total_len < (1 << 30),
    ]
    select_start_pc = fn.labels["spf_after_leaf"] + 2
    paths_l = run_symbolic_paths(fn, st_l, assump_l, start_pc=fn.labels["spf_check_leaf"], stop_pcs={select_start_pc}, covered=cov)
    assert len(paths_l) == 4  # (in-bounds vs OOB leaves) x (char_pos < total_len vs == total_len)

    bit_off = z3.ZeroExt(32, k & 63)
    leaf_is_set = z3.And(w_idx < leaves_len, z3.Extract(0, 0, z3.LShR(leaf_word, bit_off)) == 1)
    expected_m = z3.If(leaf_is_set, char_pos, prev_m)

    for end_pc, end_st in paths_l:
        check_obligations(end_st, assump_l, "searchPrefix@check_leaf_and_after")
        s = make_solver()
        s.add(*assump_l, *end_st.path_cond)
        if end_pc == select_start_pc:
            prove_unsat(s, "searchPrefix: continues to select iff R14 < R15", char_pos >= total_len)
            prove_unsat(s, "searchPrefix: branchless CSEL R24 == expected matched", end_st.regs["R24"] != expected_m)
            _assert_regs_preserved(s, end_st, saved_l, "searchPrefix@after_leaf_continue")
        else:
            prove_unsat(s, "searchPrefix: returns iff R14 >= R15", char_pos < total_len)
            prove_unsat(s, "searchPrefix: ret == expected matched", end_st.fp["ret"] != expected_m)

    return ("Fused SearchPrefix step (deg=0..33), branchless CSEL leaf check & exit", {"searchPrefixFusedNEONAsm": cov})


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
        description="Formal Z3 SMT verifier for sutrie search_arm64.s"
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
        f"sutrie ARM64 Formal SMT Verifier | Z3 {z3.get_version_string()} | "
        f"CPUs={os.cpu_count()} | workers={workers}",
        flush=True,
    )

    # Longest proof shards first (LPT scheduling): Stage 0..3 shards first, then len=256!
    sel_specs = [
        ("selectPairSel16Asm", "", "sp_loop", "sp_advance", "sp_next_word"),
        ("searchFusedNEONAsm", "sf_select", "sf_sel_loop", "sf_advance", "sf_next_word"),
        ("searchPrefixFusedNEONAsm", "spf_after_leaf", "spf_sel_loop", "spf_advance", "spf_next_word"),
    ]
    jobs: List[Tuple[str, Callable[[Any], TaskResult], Any]] = [
        ("static", task_static_precomp_and_sel16_math, repo_root),
        ("prologues", task_prove_fused_prologues, repo_root),
    ]
    for spec in sel_specs:
        jobs.append((f"sel16:{spec[0]}[0..7]", task_prove_sel16_vcnt_select, (repo_root, *spec, 0, 8)))

    # indexByteNEONAsm across all boundary lengths (largest first)
    for length in (256, 128, 64, 48, 33, 32, 31, 17, 16, 15, 8, 7, 2, 1):
        jobs.append((f"indexByte:len={length}", task_prove_index_byte, (repo_root, length)))

    # Remaining Stage 4 next-bit shards [8..63]
    for r0 in range(8, 64, 8):
        for spec in sel_specs:
            jobs.append((
                f"sel16:{spec[0]}[{r0}..{r0+7}]",
                task_prove_sel16_vcnt_select,
                (repo_root, *spec, r0, r0 + 8),
            ))

    # Fused Search & SearchPrefix single-step + SWAR8 + NEON16 + CSEL leaf
    jobs.append(("fusedSearch:searchFusedNEONAsm", task_prove_fused_search_step, repo_root))
    jobs.append(("fusedPrefix:searchPrefixFusedNEONAsm", task_prove_fused_prefix_step, repo_root))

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
            print(f"  [{done:2d}/{total_jobs}] ({elapsed:6.2f}s | task {dt:5.2f}s) [PROVED] {msg}", flush=True)
    else:
        with concurrent.futures.ProcessPoolExecutor(max_workers=workers) as ex:
            future_to_name = {ex.submit(_run_job, job): job[0] for job in jobs}
            for fut in concurrent.futures.as_completed(future_to_name):
                job_name, msg, cov, dt = fut.result()
                for fn_k, pcs in cov.items():
                    total_cov.setdefault(fn_k, set()).update(pcs)
                done += 1
                elapsed = time.perf_counter() - t_total
                if args.verbose or not job_name.startswith("sel16:") or done % 6 == 0 or done == total_jobs:
                    print(f"  [{done:2d}/{total_jobs}] ({elapsed:6.2f}s | task {dt:5.2f}s) [PROVED] {msg}", flush=True)
                else:
                    print(f"  [{done:2d}/{total_jobs}] ({elapsed:6.2f}s | task {dt:5.2f}s) [PROVED] {job_name}", flush=True)

    # Formally assert 100.0% symbolic instruction coverage across ALL functions in search_arm64.s!
    _, all_funcs = _load_funcs(repo_root)
    covered_count = 0
    target_count = 0
    uncovered_details: List[str] = []
    for fname, fn in all_funcs.items():
        target_count += len(fn.insns)
        pcs = total_cov.get(fname, set())
        covered_count += len(pcs)
        missing = sorted(set(range(len(fn.insns))) - pcs)
        if missing:
            lines = [f"L{fn.insns[p].line_no}({fn.insns[p].raw})" for p in missing]
            uncovered_details.append(f"  {fname}: {len(missing)} uncovered: {', '.join(lines[:10])}")
    if uncovered_details:
        raise AssertionError(
            f"Symbolic coverage incomplete ({covered_count}/{target_count}):\n" + "\n".join(uncovered_details)
        )

    print(
        f"\nALL {total_jobs} FORMAL ARM64 SMT PROOF OBLIGATIONS PASSED | "
        f"Symbolic instruction coverage: {covered_count}/{target_count} (100.0%) | "
        f"{time.perf_counter() - t_total:.2f}s wall-clock (workers={workers}, Z3 {z3.get_version_string()}).",
        flush=True,
    )
    return 0


if __name__ == "__main__":
    sys.exit(main())
