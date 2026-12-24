# Formal Verification of `sutrie` x86-64 Assembly

Machine-checked, two-layer formal verification of all 11 Plan 9 assembly functions in [`search_amd64.s`](../search_amd64.s): functional equivalence to the Go scalar reference, memory safety, ABI0 compliance, ISA tier purity, and `VZEROUPPER` discipline.

## Architecture

Direct monolithic SMT bit-blasting of 64-bit `PDEP` and Broadword `select64` hits combinatorial blowup at middle ranks ($\binom{64}{32}$), while standalone theorem-prover models risk transcription drift from source assembly. Composing two layers avoids both:

### 1. Layer 1 — Z3 SMT Direct Assembly Verifier ([`verify_asm.py`](verify_asm.py))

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

### 2. Layer 2 — Lean 4 Unbounded Mathematical Proofs ([`SutrieProofs.lean`](SutrieProofs.lean))

Zero `sorry`, zero external dependencies, standard core axioms only. Closes every cut-rule and unbounded loop obligation from Layer 1 across 7 theorem groups:

1. `louds_memory_safety_certificate` — `Unmarshal`'s O(1) certificate (`mr >= M+1`, `select1(1) >= 1`, `select1(M+1) <= 2*M`) guarantees in-bounds `selectPair` and child ranges `[1..M]` for all `u < M`.
2. `sl32_bucket_containment` — target word of `select1(nth)` always lies in `[sl32[nth>>5], sl32[nth>>5 + 1]]`.
3. `pdepBit_singleBit` & `tzcnt64_pdep64_eq_select1` — derives single-bit `PDEP` from general Intel SDM `pdepBit` semantics and proves `TZCNT(PDEP(1 << r, w)) = select1(w, r)` for all 64-bit words.
4. `broadword_composition_eq_select1` — composes Broadword Stages 1–3 into exact 64-bit `select1(w, r)`.
5. `root_fast_dispatch_uniqueness` — `firstChild == 1` uniquely identifies root (`u = 0`) when `rootDeg >= 1`.
6. `fused_search_induction` & `fused_prefix_induction` — lifts single-step equivalence to arbitrary query lengths.
7. `rank_scan_loop_correct` & `next_word_skip_loop_correct` — unbounded correctness of `scan_8 + scan_1` for any bucket span and `next_word` for any run of zero words.

## Trusted Computing Base

Assumes correctness of Z3 (`QF_BV`), the Lean 4 kernel, the x86-64 semantics modeled in `verify_asm.py` (Intel SDM Vol. 2), Go's Plan 9 assembler and ABI0 wrappers, and hardware `cpuid`/`xgetbv` feature reporting (the 13 `cpuid`/`xgetbv` instructions are static-checked only).

## Running

```bash
# Z3 SMT assembly verifier (requires Python 3 + z3-solver; defaults to half CPU cores)
python3 verification/verify_asm.py -j 8

# Lean 4 proofs (requires Lean >= 4.14.0; exit 0 with no output = pass)
lean verification/SutrieProofs.lean
```
