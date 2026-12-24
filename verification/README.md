# Formal Verification of `sutrie` x86-64 Assembly

This directory contains a machine-checked, two-layer formal verification suite proving the functional correctness, memory safety, ABI0 compliance, ISA tier purity, and `VZEROUPPER` discipline of all 11 Plan 9 assembly functions in [`search_amd64.s`](../search_amd64.s).

## Verification Architecture

Proving assembly directly with a monolithic SMT query hits an exponential SAT cardinality blowup on 64-bit `PDEP` and Broadword `select64` at middle ranks ($\binom{64}{32} \approx 1.8 \times 10^{18}$), while pure theorem-prover models risk manual transcription errors between source assembly and the proof model. We eliminate both weaknesses by composing two machine-checked layers:

1. **Layer 1 — Direct Z3 SMT Assembly Verifier ([`verify_asm.py`](verify_asm.py))**
   - **Directly parses** [`search_amd64.go`](../search_amd64.go) and [`search_amd64.s`](../search_amd64.s) (zero manual transcription gap: any edit to an instruction or stack offset is immediately re-verified).
   - Executes the parsed instructions under an x86-64 bit-vector operational semantics model in Z3 (`QF_BV`), checking **113 independent formal proof obligations** with an automated **960/960 (100.0%) symbolic instruction coverage** assertion across all non-`cpuid`/`xgetbv` instructions, and arithmetic bounds aligned with `maxTrieNodes` (`math.MaxInt32/2 - 32`):
     - **ABI0 & Frame-Pointer Safety**: Exact 1-to-1 match between Go declarations and `$0-N` stack frame sizes, parameter/return offsets, and operand widths; proves frame pointer `BP` is never clobbered in any `$0` leaf function.
     - **ISA Tier Purity**: Proves Tier-C (`NoBMI2` / baseline amd64 v1 / AMD Zen 1–2 / Hygon Dhyana) contains **zero** BMI1/BMI2/AVX2 instructions, and Tier-B (`SSE2+BMI2`) contains **zero** AVX2 instructions.
     - **CFG `VZEROUPPER` Completeness**: Fixed-point control-flow dataflow proof that **every** path from any AVX2 instruction to `RET` executes `VZEROUPPER`.
     - **Fused Function Prologues & Early Exits**: Proves all 6 fused functions bind every ABI0 parameter into the exact expected registers and return exact outputs on `sLen == 0`.
     - **Universal `indexByte` Equivalence**: Proves `indexByteSSE2Asm` and `indexByteHybridAVX2Asm` match exact `indexByteSpec` across boundary lengths (`1, 2, 7, 15, 16, 17, 31, 32, 33, 48, 64, 128, 256`) over arbitrary symbolic byte arrays **and arbitrary symbolic padding bytes** (proving trailing padding never causes false matches and every `MOVOU`/`VMOVDQU` stays within `[0, len + 32)`).
     - **Undefined-Behavior Freedom**: Formally asserts `operand != 0` before every `BSFL`/`BSFQ` instruction (`unsat` on `operand == 0`).
     - **Rank-Scan Loop Correctness**: Proves the `sl32` + 1-step unroll + `scan_8` + `scan_1` loop in all 7 select functions stays strictly within `ranks` bounds, preserves live frame registers, and establishes `ranks[SI] < nth <= ranks[SI+1]` across symbolic monotone rank arrays (spans `0..25`).
     - **BMI2 Word-Select & Next-Bit (`∀ 2^64` words)**: Proves all 5 BMI2 functions pass exact `(1 << (nth - ranks[SI] - 1), bits[SI])` to `PDEPQ` → `TZCNTQ`, and proves the parsed `SHRQ $1; SHRQ CL; TESTQ; JZ next_word; TZCNTQ; LEAL` sequence computes exact `p2` (including `fp["p2"]` in `selectPairBMI2Asm`) for every bit position `0..63`, including both 1-word and 2-word zero-skip loopbacks at `bit1 == 63`, while preserving live frame registers.
     - **Tier-C Broadword `select64` & `BSFQ` Next-Bit (`∀ 2^64` words)**: 4-stage compositional `QF_BV` proof directly on the parsed instructions of `searchFusedNoBMI2Asm` and `searchPrefixFusedNoBMI2Asm` (Stage 1: SWAR byte popcount; Stage 2: prefix-sum `IMULQ`; Stage 3: branchless byte selection + `precomp` lookup in bounds `< 2048` for all monotone prefix sums and all ranks simultaneously; Stage 4: `BSFQ` same-word, 1-word, and 2-word zero-skip `p2` for all 64 bit positions), plus live-register preservation and exhaustive verification of all 2,048 `precomp` entries.
     - **Fused `Search` & `SearchPrefix` Step + Epilogues + `BTQ` Leaf Equivalence**: Proves single-character step equivalence across degrees `(0, 1, 16, 17, 32, 33)` (covering `sfh_avx2_loop`, `sph_avx2_loop`, and `SHLL $16`/`SHLQ $32` boundaries), `*_notfound -> RET` epilogues in all 3 `Search` functions, `BTQ` register bit-testing, `*_after_leaf` termination checks, `*_have_pair -> *_char_loop` child-range updates, and `R14 - sPtr` prefix-length tracking across all 6 fused functions.

2. **Layer 2 — Machine-Checked Lean 4 Mathematical Proofs ([`SutrieProofs.lean`](SutrieProofs.lean))**
   - Zero `sorry`, zero external dependencies, standard core axioms only (checks with standard Lean 4 core).
   - Proves the unbounded mathematical & inductive theorems across **7 sections** that close every cut-rule and loop-induction obligation from Layer 1:
     1. `louds_memory_safety_certificate`: Proves that the three O(1) checks enforced in `Unmarshal` (`mr >= M + 1`, `select1(1) >= 1`, `select1(M + 1) <= 2*M`) guarantee in-bounds `selectPair` and child ranges `[1..M]` for **every** node `u < M`.
     2. `sl32_bucket_containment`: Proves the target word of `select1(nth)` always lies in `[sl32[nth>>5], sl32[nth>>5 + 1]]`.
     3. `pdepBit_singleBit` & `tzcnt64_pdep64_eq_select1`: Derives single-bit `PDEP` from the general Intel SDM bit-deposit semantics `pdepBit src mask` and proves `TZCNT(PDEP(1 << r, w)) = select1(w, r)` for all 64-bit words and all `r < popcnt64(w)`.
     4. `broadword_composition_eq_select1`: Composes Z3's Broadword Stages 1–3 into exact 64-bit `select1(w, r)`.
     5. `root_fast_dispatch_uniqueness`: Proves `firstChild == 1` uniquely identifies root (`u = 0`) whenever `rootDeg >= 1`.
     6. `fused_search_induction` & `fused_prefix_induction`: Lifts Z3's single-step equivalence to arbitrary unbounded query string lengths by structural induction.
     7. `rank_scan_loop_correct` & `next_word_skip_loop_correct`: Unbounded inductive proofs that `scan_8` + `scan_1` (for any arbitrary bucket span) and `next_word` (for any arbitrary run of consecutive zero words) terminate in bounds with exact results.

## Trusted Computing Base (TCB)

The proofs assume:
- Correctness of the Z3 SMT solver (`QF_BV`) and the Lean 4 kernel.
- Faithfulness of the x86-64 instruction semantics in `verify_asm.py` (following Intel SDM Volume 2) and the Go Plan 9 assembler (`go tool asm`, cross-checked by `go vet` and `TestAMD64DispatchTiers`).
- Correctness of the Go runtime's CPUID dispatch in `search_amd64.go` (hardware feature bits from `cpuid`/`xgetbv`).

## Reproducing the Proofs

### 1. Run the Z3 SMT Assembly Verifier

Native host (Python 3 + `z3-solver` installed, e.g., `pip install z3-solver`):
```bash
python3 verification/verify_asm.py -j 8
```
*(Defaults to half of available CPU cores, minimum 1. Expected wall-clock time on 8 cores: ~30–60 seconds; upper bound: ~2 minutes.)*

Using Docker (`golang:1.26-alpine`):
```bash
docker run --rm -v "$PWD":/src -w /src golang:1.26-alpine sh -c \
  "apk add --no-cache py3-z3 >/dev/null && python3 -u verification/verify_asm.py -j 8"
```

### 2. Machine-Check the Lean 4 Proofs

With Lean 4 (`lean >= 4.14.0`):
```bash
lean verification/SutrieProofs.lean
```
Exit code `0` with no output confirms all theorems across all 7 sections are kernel-checked with zero `sorry`s.
