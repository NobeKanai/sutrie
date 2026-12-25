# Formal Verification of `sutrie` Assembly Kernels

Machine-checked, two-layer formal verification of all Plan 9 assembly functions in [`search_amd64.s`](../search_amd64.s) (11 functions) and [`search_arm64.s`](../search_arm64.s) (4 functions): functional equivalence to the Go scalar reference, memory safety, ABI0 compliance, register/ISA purity, and `VZEROUPPER` discipline.

## Architecture

Direct monolithic SMT bit-blasting of 64-bit `PDEP`, NEON `VCNT`+prefix-sum, and Broadword `select64` hits combinatorial blowup at middle ranks ($\binom{64}{32}$), while standalone theorem-prover models risk transcription drift from source assembly. Composing two layers avoids both:

### 1. Layer 1 — Z3 SMT Direct Assembly Verifiers

#### x86-64 ([`verify_asm.py`](verify_asm.py))

Directly parses [`search_amd64.go`](../search_amd64.go) and [`search_amd64.s`](../search_amd64.s) and executes the parsed instructions under an x86-64 `QF_BV` operational semantics model. Proves **113 formal obligations** (`unsat`) with an automated **960/960 (100%) symbolic instruction coverage** check across all non-`cpuid`/`xgetbv` instructions, using bit-width bounds aligned to `maxTrieNodes` (`2^30 - 33`):

| Property | What is proved |
|---|---|
| **ABI0 & Frame Pointer** | 1-to-1 match of `$0-N` frame sizes, parameter/return offsets, and widths; `BP` never clobbered. |
| **ISA Tier Purity** | Tier C (`NoBMI2`) uses zero BMI1/BMI2/AVX2 instructions; Tier B (`SSE2+BMI2`) uses zero AVX2 instructions. |
| **`VZEROUPPER` CFG Safety** | Fixed-point dataflow proof that every path from any AVX2 instruction to `RET` executes `VZEROUPPER`. |
| **Fused Prologues & Exits** | All 6 fused prologues bind ABI0 arguments to exact registers and handle `sLen == 0` early returns. |
| **Universal `indexByte`** | Exact match to scalar `indexByte` across lengths `1..256` with arbitrary symbolic payload & 32-byte tail padding; all SIMD loads stay in `[0, len + 32)`. |
| **Undefined-Behavior Freedom** | `operand != 0` proved before every `BSFL`/`BSFQ`. |
| **Rank-Scan (`sl32` + `scan_8` + `scan_1`)** | In-bounds `ranks` access, live-register preservation, and `ranks[SI] < nth <= ranks[SI+1]` across all 7 select functions. |
| **BMI2 `selectPair` & Next-Bit** | Exact `(1 << rem, word)` inputs to `PDEPQ`/`TZCNTQ`, exact `p2` (including `fp["p2"]`) for all `2^64` words and bit positions `0..63`, and 1-/2-word zero-skip loopbacks. |
| **Tier-C Broadword `select64`** | 4-stage compositional `QF_BV` proof (SWAR byte popcount, prefix-sum `IMULQ`, branchless byte select + `< 2048` `precomp` lookup, `BSFQ` next-bit) + exhaustive check of all 2,048 `precomp` entries. |
| **Fused `Search` / `SearchPrefix`** | Single-step equivalence for degrees `0, 1, 16, 17, 32, 33` (including AVX2 loops and mask boundaries), `*_notfound`, `BTQ` leaf checks, `*_after_leaf`, `*_have_pair`, and live-register preservation across cut points. |

#### ARM64 ([`verify_arm64_asm.py`](verify_arm64_asm.py))

Directly parses [`search_arm64.go`](../search_arm64.go) and [`search_arm64.s`](../search_arm64.s) and executes every instruction under an ARMv8.0-A + AdvSIMD (NEON) `QF_BV` operational semantics model. Proves **42 formal obligations** (`unsat`) with an automated **364/364 (100%) symbolic instruction coverage** check across all 4 assembly functions:

| Property | What is proved |
|---|---|
| **ABI0 & Reserved Registers** | 1-to-1 match of `$0-N` frame sizes, parameter/return offsets, and widths; `R18` (Darwin/Windows platform reg), `R27`, `R28` (`g`), `R29` (`FP`), `R30` (`LR`), and `RSP` are never read or written. |
| **Baseline ARMv8.0-A ISA Purity** | Every opcode belongs strictly to mandatory baseline ARMv8.0-A integer or mandatory AdvSIMD (NEON) — zero optional extensions. |
| **Packed `sel16` & Unaligned Padding** | Proves `sel16` entry encoding `(byteOff << 3) | remBias` fits in non-negative `int32` up to `maxTrieNodes`, `remBias <= 7` with exact intra-byte rank, `CLZ(RBIT(w)) == TZCNT(w)` for all `2^64` words, and in-bounds unaligned 8-byte loads with the `+1` trailing zero `uint64` sentinel word (including `advance` invariant preservation). |
| **Fused Prologues & Exits** | Both fused prologues bind ABI0 arguments to exact registers and handle `sLen == 0` early returns for all `int32` `firstChild`/`afterLastChild`. |
| **Universal `indexByteNEONAsm`** | Exact match to scalar `indexByte` across lengths `1..256` with arbitrary symbolic payload & 32-byte tail padding; proves `VCMEQ` + `VSHRN $4` 4-bit narrowing + `(~0) >> (64 - 4*rem)` tail mask + `RBIT`/`CLZ` + `>> 2` exactness with all `VLD1` loads in `[0, len + 32)`. |
| **4-Stage `sel16` + `VCNT` + `(64 - CLZ)` Select** | Across all 3 select functions: (Stage 0) `sel16` decode, (Stage 1) direct dual-load `MOVD`+`FMOVD` + `VCNT V0.B8` byte popcount, (Stage 2) `MUL` prefix sum, (Stage 3) `ANDS $0x8080...; BMI advance` (proves advance iff `rem >= popcnt`, updating `rem -= popcnt`, `byteOff += 8`) + `64 - CLZ` byte selection + `< 2048` `precomp` lookup + pre-shifted `(word>>1)>>shift`, (Stage 4) exact `RBIT`+`CLZ` same-window (`ac == fc + off == p2 - k - 1`) & 1-/2-word `next_word` zero-skip across all `2^64` words and bit positions `0..63`. |
| **Fused `Search` / `SearchPrefix`** | Single-step equivalence across degrees `-1, 0, 1, 2, 8, 9, 16, 17, 32, 33` (proving scalar fast path, pure-GPR 8-byte SWAR zero-byte search, and 16-byte NEON `VSHRN` loop), `*_notfound`, branchless `CSEL NE` leaf updates (including `leavesLen == 0` safety), loop-back/exit epilogues, and live-register preservation across every cut point. |

### 2. Layer 2 — Lean 4 Unbounded Mathematical Proofs ([`SutrieProofs.lean`](SutrieProofs.lean))

Zero `sorry`, zero external dependencies, standard core axioms only. Closes unbounded structural and inductive obligations across 8 theorem groups:

1. `louds_memory_safety_certificate` — `Unmarshal`'s O(1) certificate (`mr >= M+1`, `select1(1) >= 1`, `select1(M+1) <= 2*M`) guarantees in-bounds `selectPair` and child ranges `[1..M]` for all `u < M`.
2. `sl32_bucket_containment` — target word of `select1(nth)` always lies in `[sl32[nth>>5], sl32[nth>>5 + 1]]` (`amd64`).
3. `pdepBit_singleBit` & `tzcnt64_pdep64_eq_select1` — derives single-bit `PDEP` from general Intel SDM `pdepBit` semantics and proves `TZCNT(PDEP(1 << r, w)) = select1(w, r)` for all 64-bit words (`amd64`).
4. `broadword_composition_eq_select1` — composes Stages 1–3 (byte popcount, prefix sums, byte selection + `precomp`) into exact 64-bit `select1(w, r)` (shared by `amd64` Tier-C Broadword and `arm64` `VCNT`+`64-CLZ`).
5. `root_fast_dispatch_uniqueness` — `firstChild == 1` uniquely identifies root (`u = 0`) when `rootDeg >= 1`.
6. `fused_search_induction` & `fused_prefix_induction` — lifts single-step equivalence to arbitrary query lengths.
7. `rank_scan_loop_correct` & `next_word_skip_loop_correct` — unbounded correctness of `scan_8 + scan_1` and word-aligned `next_word` for any run of zero words (`amd64`).
8. `sel16_entry_invariant`, `sel16_advance_loop_correct`, & `sel16_unaligned_next_word_correct` — unbounded packing bounds (`remBias < 8`, initial `rem <= 22`), unbounded `advance` loop termination with strict in-bounds unaligned 8-byte loads against the `+1` trailing zero word and exact global `select1(w, nth - 1)`, and unbounded unaligned `next_word` zero-window skipping returning exact global `select1(w, nth)` (`arm64`).

## Trusted Computing Base

Assumes correctness of Z3 (`QF_BV`), the Lean 4 kernel, the x86-64 (Intel SDM Vol. 2) and ARMv8.0-A (Arm Architecture Reference Manual A-profile) semantics modeled in `verify_asm.py` and `verify_arm64_asm.py`, Go's Plan 9 assembler and ABI0 wrappers, and x86-64 hardware `cpuid`/`xgetbv` feature reporting (the 13 `cpuid`/`xgetbv` instructions are static-checked only).

## Running

```bash
# Z3 SMT verifiers (requires Python 3 + z3-solver; defaults to half CPU cores)
python3 verification/verify_asm.py -j 8
python3 verification/verify_arm64_asm.py -j 8

# Lean 4 proofs (requires Lean >= 4.14.0; exit 0 with no output = pass)
lean verification/SutrieProofs.lean
```
