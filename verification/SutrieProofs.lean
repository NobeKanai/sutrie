/-
  Machine-Checked Lean 4 Mathematical Proofs for sutrie (Zero `sorry`, Zero External Dependencies)

  This file proves the unbounded mathematical and structural theorems that compose
  with the Z3 SMT instruction-level proofs (verification/verify_asm.py for amd64
  and verification/verify_arm64_asm.py for arm64) to establish end-to-end
  correctness and memory safety of sutrie's assembly kernels:

    1. `louds_memory_safety_certificate`:
         O(1) Unmarshal certificate (mr >= M+1, select1(1) >= 1, select1(M+1) <= 2M)
         guarantees every node u < M has in-bounds selectPair and child range [1..M].
    2. `sl32_bucket_containment` (amd64):
         For any valid bitset, the target word w* of select1(nth) always lies within
         [sl32(nth / 32), sl32(nth / 32 + 1)], guaranteeing scan_8 + scan_1 terminates
         in bounds at the unique word with ranks[w*] < nth <= ranks[w* + 1].
    3. `tzcnt64_pdep64_eq_select1` (amd64):
         Derives single-bit `PDEP` from the general Intel SDM bit-deposit semantics
         `pdepBit src mask` and proves `TZCNT(PDEP(1 << r, w)) = select1(w, r)` for
         all 64-bit words and `r < popcnt64(w)`.
    4. `broadword_composition_eq_select1` (amd64 Tier-C & arm64):
         Composes Z3's Stage 1 (SWAR / NEON VCNT byte popcount), Stage 2 (prefix
         sums S_0..S_7), and Stage 3 (byte selection + 8-bit precomp) into exact
         select1(w, r) for all 64-bit words.
    5. `root_fast_dispatch_uniqueness`:
         When rootDegree >= 1, firstChild == 1 uniquely identifies root (u = 0).
    6. `fused_search_induction` & `fused_prefix_induction`:
         Lifts Z3's single-step assembly equivalence to arbitrary unbounded query lengths.
    7. `rank_scan_loop_correct` & `next_word_skip_loop_correct` (amd64):
         Unbounded inductive proofs that the `scan_8` + `scan_1` rank-search loop
         (for any bucket span) and `next_word` zero-word skipping loop (for any run
         of consecutive zero words) terminate in bounds with exact results.
    8. `sel16_entry_invariant`, `sel16_advance_loop_correct`, &
       `sel16_unaligned_next_word_correct` (arm64):
         Unbounded inductive proofs for ARM64's zero-ranks packed `sel16` index
         (`(byteOff << 3) | remBias`): proves packing bounds (`remBias < 8`,
         initial `rem <= 22`), unbounded `advance` loop termination with strict
         in-bounds unaligned 8-byte loads against the `+1` zeroed trailing word
         and exact global `select1(w, nth - 1)`, and unbounded unaligned
         `next_word` zero-window skipping returning exact global `select1(w, nth)`.

  Check with:
      lean verification/SutrieProofs.lean
-/

namespace SutrieProofs

-- ============================================================================
-- Helper: Strictly Increasing Sequences (Discrete Derivative >= 1)
-- ============================================================================

def StrictlyIncreasing (f : Nat → Nat) : Prop :=
  ∀ i, f i + 1 ≤ f (i + 1)

theorem strictlyIncreasing_add {f : Nat → Nat} (hf : StrictlyIncreasing f) :
    ∀ a d, f a + d ≤ f (a + d) := by
  intro a d
  induction d with
  | zero => simp
  | succ d ih =>
    have hstep := hf (a + d)
    have hEq : a + (d + 1) = (a + d) + 1 := by omega
    rw [hEq]
    omega

theorem strictlyIncreasing_sub {f : Nat → Nat} (hf : StrictlyIncreasing f) :
    ∀ {a b}, a ≤ b → f a + (b - a) ≤ f b := by
  intro a b hab
  have h := strictlyIncreasing_add hf a (b - a)
  have heq : a + (b - a) = b := by omega
  rw [heq] at h
  exact h

-- ============================================================================
-- Theorem 1: O(1) LOUDS Memory-Safety Certificate (Enforced in Unmarshal)
-- ============================================================================

/--
  For any LOUDS trie with `M >= 1` nodes (`nodes` of length `M`) and strictly
  increasing 1-indexed `select1`, if the three O(1) checks hold:
    (1) `mr >= M + 1`
    (2) `select1 1 >= 1`
    (3) `select1 (M + 1) <= 2 * M`
  then for EVERY node `u < M`:
    - `u + 2 <= mr` (so both `select1 (u+1)` and `select1 (u+2)` exist in `bitmap.bits`),
    - `1 <= select1 (u + 1) - u` (`firstChild >= 1`),
    - `select1 (u + 1) - u <= select1 (u + 2) - u - 1` (`firstChild <= afterLastChild`),
    - `select1 (u + 2) - u - 1 <= M` (`afterLastChild <= len(nodes)`).
-/
theorem louds_memory_safety_certificate
    {select1 : Nat → Nat} (hInc : StrictlyIncreasing select1)
    {M mr : Nat} (hMr : M + 1 ≤ mr)
    (hStart : 1 ≤ select1 1) (hEnd : select1 (M + 1) ≤ 2 * M) :
    ∀ u, u < M →
      u + 2 ≤ mr ∧
      1 ≤ select1 (u + 1) - u ∧
      select1 (u + 1) - u ≤ select1 (u + 2) - u - 1 ∧
      select1 (u + 2) - u - 1 ≤ M := by
  intro u hu
  have h1 : select1 1 + u ≤ select1 (u + 1) := by
    have h := strictlyIncreasing_sub hInc (show 1 ≤ u + 1 by omega)
    omega
  have h2 : select1 (u + 1) + 1 ≤ select1 (u + 2) := hInc (u + 1)
  have h3 : select1 (u + 2) + (M - 1 - u) ≤ select1 (M + 1) := by
    have h := strictlyIncreasing_sub hInc (show u + 2 ≤ M + 1 by omega)
    omega
  refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

-- ============================================================================
-- Theorem 2: sl32 Bucket Containment & Rank-Scan Bounds
-- ============================================================================

def Monotone (r : Nat → Nat) : Prop :=
  ∀ i j, i ≤ j → r i ≤ r j

/--
  If `ranks` is monotone with `ranks 0 = 0`, `ranks numWords = mr`, and `sl32`
  satisfies the exact construction invariant of `bitset.init()` (sampling every
  32 set bits):
    - `sl32 0 = 0`
    - `∀ t, 1 <= t <= mr / 32 → ranks (sl32 t) < 32 * t ∧ 32 * t <= ranks (sl32 t + 1)`
    - `sl32 (mr / 32 + 1) = numWords - 1`
  then for any `1 <= nth <= mr` and any target word `w` with `ranks w < nth <= ranks (w + 1)`,
  the bucket `[sl32 (nth / 32), sl32 (nth / 32 + 1)]` is guaranteed to contain `w`!
-/
theorem sl32_bucket_containment
    {ranks sl32 : Nat → Nat} {numWords mr : Nat}
    (hMono : Monotone ranks)
    (hNumWords : 1 ≤ numWords)
    (hRankEnd : ranks numWords = mr)
    (hSl0 : sl32 0 = 0)
    (hSlMid : ∀ t, 1 ≤ t → t ≤ mr / 32 →
      ranks (sl32 t) < 32 * t ∧ 32 * t ≤ ranks (sl32 t + 1))
    (hSlEnd : sl32 (mr / 32 + 1) = numWords - 1)
    {nth w : Nat} (hNthHi : nth ≤ mr)
    (hWLo : ranks w < nth) (hWHi : nth ≤ ranks (w + 1)) :
    sl32 (nth / 32) ≤ w ∧ w ≤ sl32 (nth / 32 + 1) := by
  have hqLo : 32 * (nth / 32) ≤ nth := by omega
  have hqHi : nth < 32 * (nth / 32 + 1) := by omega
  have hqBound : nth / 32 ≤ mr / 32 := by omega
  constructor
  · -- Lower bound: sl32 (nth / 32) <= w
    by_cases hq0 : nth / 32 = 0
    · rw [hq0, hSl0]; omega
    · have hqPos : 1 ≤ nth / 32 := by omega
      have ⟨hSlRank, _⟩ := hSlMid (nth / 32) hqPos hqBound
      by_cases hlt : sl32 (nth / 32) ≤ w
      · exact hlt
      · have hw1 : w + 1 ≤ sl32 (nth / 32) := by omega
        have hrm := hMono (w + 1) (sl32 (nth / 32)) hw1
        omega
  · -- Upper bound: w <= sl32 (nth / 32 + 1)
    by_cases hLast : nth / 32 + 1 ≤ mr / 32
    · have ⟨_, hSlUpper⟩ := hSlMid (nth / 32 + 1) (by omega) hLast
      by_cases hle : w ≤ sl32 (nth / 32 + 1)
      · exact hle
      · have hge : sl32 (nth / 32 + 1) + 1 ≤ w := by omega
        have hrm := hMono (sl32 (nth / 32 + 1) + 1) w hge
        omega
    · have hEq : nth / 32 + 1 = mr / 32 + 1 := by omega
      rw [hEq, hSlEnd]
      by_cases hle : w ≤ numWords - 1
      · exact hle
      · have hge : numWords ≤ w := by omega
        have hrm := hMono numWords w hge
        omega

-- ============================================================================
-- Theorem 3: Universal Proof of TZCNT(PDEP(1 << r, w)) = select1(w, r)
-- ============================================================================

/-- Number of set bits of `w` in `[0, i)`. -/
def popcntBelow (w : Nat → Bool) : Nat → Nat
  | 0 => 0
  | i + 1 => popcntBelow w i + if w i then 1 else 0

/--
  General Intel SDM `PDEP(src, mask)` bit-level semantics:
  bit `i` of the output receives `src[k]` where `k = popcntBelow mask i` is the
  number of set bits of `mask` strictly below `i`, if `mask[i] = 1`; else `0`.
-/
def pdepBit (src mask : Nat → Bool) (i : Nat) : Bool :=
  if mask i then src (popcntBelow mask i) else false

/-- Bit-vector representation of `1 << r`. -/
def singleBit (r : Nat) (k : Nat) : Bool :=
  k == r

/-- Derived identity: `PDEP(1 << r, w)[i] = 1` iff `w[i] = 1 ∧ popcntBelow w i = r`. -/
theorem pdepBit_singleBit (w : Nat → Bool) (r i : Nat) :
    pdepBit (singleBit r) w i = (w i && (popcntBelow w i == r)) := by
  unfold pdepBit singleBit
  cases w i <;> rfl

/--
  Lowest set bit index in `[k, k + len)` (returning `k + len` if none).
  At `k = 0, len = 64`, this is exact `TZCNTQ`.
-/
def tzcntFrom (f : Nat → Bool) (k : Nat) : Nat → Nat
  | 0 => k
  | len + 1 => if f k then k else tzcntFrom f (k + 1) len

/--
  Mathematical specification of `select1(w, r)` in `[k, k + len)`:
  the unique index `i` where `w i = true` and `popcntBelow w i = r`.
-/
def select1From (w : Nat → Bool) (r : Nat) (k : Nat) : Nat → Nat
  | 0 => k
  | len + 1 =>
      if w k && (popcntBelow w k == r) then k
      else select1From w r (k + 1) len

theorem tzcntFrom_pdep_eq_select1From (w : Nat → Bool) (r : Nat) :
    ∀ len k, tzcntFrom (pdepBit (singleBit r) w) k len = select1From w r k len := by
  intro len
  induction len with
  | zero => intro k; rfl
  | succ len ih =>
    intro k
    simp only [tzcntFrom, select1From, pdepBit_singleBit, ih (k + 1)]

theorem select1From_spec (w : Nat → Bool) (r : Nat) :
    ∀ len k, popcntBelow w k ≤ r → r < popcntBelow w (k + len) →
      let p := select1From w r k len
      k ≤ p ∧ p < k + len ∧ w p = true ∧ popcntBelow w p = r := by
  intro len
  induction len with
  | zero =>
    intro k hlo hhi
    simp at hhi
    omega
  | succ len ih =>
    intro k hlo hhi
    simp only [select1From]
    by_cases hhit : (w k && (popcntBelow w k == r)) = true
    · simp only [Bool.and_eq_true, beq_iff_eq] at hhit
      simp [hhit.1, hhit.2]
    · simp [hhit]
      have hnextLo : popcntBelow w (k + 1) ≤ r := by
        simp only [popcntBelow]
        cases hwk : w k
        · simp; exact hlo
        · simp
          have hne : popcntBelow w k ≠ r := by
            intro heq
            apply hhit
            simp [hwk, heq]
          omega
      have hnextHi : r < popcntBelow w ((k + 1) + len) := by
        have heq : (k + 1) + len = k + (len + 1) := by omega
        rw [heq]; exact hhi
      have ⟨h1, h2, h3, h4⟩ := ih (k + 1) hnextLo hnextHi
      exact ⟨by omega, by omega, h3, h4⟩

/--
  Main BMI2 Theorem (specialized to 64-bit words):
  For ANY 64-bit word `w` and ANY rank `r < popcnt64(w)`:
    1. `TZCNT(PDEP(1 << r, w))` equals `select1(w, r)`.
    2. Its output `p` satisfies `p < 64`, `w p = true`, and `popcntBelow w p = r`.
-/
theorem tzcnt64_pdep64_eq_select1 (w : Nat → Bool) (r : Nat)
    (hr : r < popcntBelow w 64) :
    let p := tzcntFrom (pdepBit (singleBit r) w) 0 64
    p < 64 ∧ w p = true ∧ popcntBelow w p = r := by
  have heq := tzcntFrom_pdep_eq_select1From w r 64 0
  have hspec := select1From_spec w r 64 0 (by simp [popcntBelow]) (by simpa using hr)
  dsimp only
  rw [heq]
  exact ⟨hspec.2.1, hspec.2.2.1, hspec.2.2.2⟩

-- ============================================================================
-- Theorem 4: Broadword select64 Stage 1-3 Composition Theorem
-- ============================================================================

/--
  Lemma: `popcntBelow` of a shifted window `fun i => w (base + i)` equals
  `popcntBelow w (base + m) - popcntBelow w base`.
-/
theorem popcntBelow_shift (w : Nat → Bool) (base : Nat) :
    ∀ m, popcntBelow w (base + m) = popcntBelow w base + popcntBelow (fun i => w (base + i)) m := by
  intro m
  induction m with
  | zero => simp [popcntBelow]
  | succ m ih =>
    have heq : base + (m + 1) = (base + m) + 1 := by omega
    rw [heq, popcntBelow, popcntBelow, ih]
    omega

/--
  Broadword Composition Theorem:
  Z3's Stage 1-3 proves that for every 64-bit word `w` and `r < popcntBelow w 64`:
    - Stage 1-2 computes byte prefix sums `S(j) = popcntBelow w (8 * (j + 1))`.
    - Stage 3 finds the unique byte `j < 8` with `popcntBelow w (8 * j) <= r < popcntBelow w (8 * (j + 1))`
      and looks up `b = select1Byte(byte_j(w), r - popcntBelow w (8 * j))`, returning `8 * j + b`.
  Here we prove that `8 * j + b` satisfies the exact 64-bit `select1(w, r)` specification!
-/
theorem broadword_composition_eq_select1
    (w : Nat → Bool) (r j : Nat) (hj : j < 8)
    (hLo : popcntBelow w (8 * j) ≤ r)
    (hHi : r < popcntBelow w (8 * j + 8)) :
    let rem := r - popcntBelow w (8 * j)
    let byteFn := fun i => w (8 * j + i)
    let b := select1From byteFn rem 0 8
    let p := 8 * j + b
    p < 64 ∧ w p = true ∧ popcntBelow w p = r := by
  have hShift := popcntBelow_shift w (8 * j) 8
  have hRemHi : r - popcntBelow w (8 * j) < popcntBelow (fun i => w (8 * j + i)) 8 := by omega
  have hByte := select1From_spec (fun i => w (8 * j + i)) (r - popcntBelow w (8 * j)) 8 0
    (by simp [popcntBelow]) (by simpa using hRemHi)
  dsimp only at hByte ⊢
  have hbLt : select1From (fun i => w (8 * j + i)) (r - popcntBelow w (8 * j)) 0 8 < 8 := by omega
  have hShiftB := popcntBelow_shift w (8 * j) (select1From (fun i => w (8 * j + i)) (r - popcntBelow w (8 * j)) 0 8)
  refine ⟨by omega, hByte.2.2.1, ?_⟩
  rw [hShiftB, hByte.2.2.2]
  omega

-- ============================================================================
-- Theorem 5: Root Fast-Dispatch Table Uniqueness
-- ============================================================================

/--
  In any LOUDS trie whose root has `rootDeg >= 1` children (`select1 1 = 1` and
  `select1 2 = 2 + rootDeg`), EVERY non-root node `u >= 1` has
  `firstChild(u) = select1 (u + 1) - u >= 1 + rootDeg >= 2`.
  Hence `firstChild == 1` uniquely and exclusively identifies root (`u = 0`).
-/
theorem root_fast_dispatch_uniqueness
    {select1 : Nat → Nat} (hInc : StrictlyIncreasing select1)
    {rootDeg : Nat} (hDeg : 1 ≤ rootDeg)
    (hRoot2 : select1 2 = 2 + rootDeg) :
    ∀ u, 1 ≤ u → 2 ≤ select1 (u + 1) - u := by
  intro u hu
  have h := strictlyIncreasing_sub hInc (show 2 ≤ u + 1 by omega)
  omega

-- ============================================================================
-- Theorem 6: Unbounded Query-Length Induction for Fused Search & SearchPrefix
-- ============================================================================

/-- Generic single-step transition loop (models both scalar and fused asm loops). -/
def runSearchLoop {State : Type} (step : State → UInt8 → Option State)
    (s : State) : List UInt8 → Option State
  | [] => some s
  | b :: rest =>
      match step s b with
      | none => none
      | some s' => runSearchLoop step s' rest

/--
  Unbounded Fused Search Equivalence:
  If the single-step transition of `searchArch` equals `searchScalar` on every
  valid state `s` (proved on the parsed instructions of `search_amd64.s` by Z3)
  and preserves the LOUDS invariant `Inv` (Theorem 1), then `searchArch` equals
  `searchScalar` for ALL query strings of ANY unbounded length!
-/
theorem fused_search_induction {State : Type}
    (Inv : State → Prop)
    (stepAsm stepScalar : State → UInt8 → Option State)
    (hStepEq : ∀ s b, Inv s → stepAsm s b = stepScalar s b)
    (hStepInv : ∀ s b s', Inv s → stepScalar s b = some s' → Inv s') :
    ∀ (xs : List UInt8) (s : State), Inv s →
      runSearchLoop stepAsm s xs = runSearchLoop stepScalar s xs := by
  intro xs
  induction xs with
  | nil => intro s _; rfl
  | cons b rest ih =>
    intro s hs
    simp only [runSearchLoop]
    rw [hStepEq s b hs]
    cases h : stepScalar s b with
    | none => rfl
    | some s' => exact ih s' (hStepInv s b s' hs h)

/-- Generic prefix-matching loop (models both `searchPrefixScalar` and `searchPrefixArch`). -/
def runPrefixLoop {State : Type}
    (step : State → UInt8 → Option (State × Bool))
    (s : State) (pos matched : Nat) : List UInt8 → Nat
  | [] => matched
  | b :: rest =>
      match step s b with
      | none => matched
      | some (s', isLeaf) =>
          let matched' := if isLeaf then pos + 1 else matched
          runPrefixLoop step s' (pos + 1) matched' rest

/--
  Unbounded Fused SearchPrefix Equivalence:
  Lifts single-step + `BTQ` leaf-check equivalence (proved by Z3 on `search_amd64.s`)
  to arbitrary unbounded key lengths!
-/
theorem fused_prefix_induction {State : Type}
    (Inv : State → Prop)
    (stepAsm stepScalar : State → UInt8 → Option (State × Bool))
    (hStepEq : ∀ s b, Inv s → stepAsm s b = stepScalar s b)
    (hStepInv : ∀ s b s' lf, Inv s → stepScalar s b = some (s', lf) → Inv s') :
    ∀ (xs : List UInt8) (s : State) (pos matched : Nat), Inv s →
      runPrefixLoop stepAsm s pos matched xs = runPrefixLoop stepScalar s pos matched xs := by
  intro xs
  induction xs with
  | nil => intro s pos matched _; rfl
  | cons b rest ih =>
    intro s pos matched hs
    simp only [runPrefixLoop]
    rw [hStepEq s b hs]
    cases h : stepScalar s b with
    | none => rfl
    | some res =>
      rcases res with ⟨s', isLeaf⟩
      exact ih s' (pos + 1) (if isLeaf then pos + 1 else matched) (hStepInv s b s' isLeaf hs h)

-- ============================================================================
-- Theorem 7: Unbounded Rank-Scan (`scan_8` + `scan_1`) & `next_word` Loop Proofs
-- ============================================================================

/--
  Models the exact `scan_1` loop in `search_amd64.s`:
    while l < r && ranks[l + 1] < nth { l++ }
  Parameterized by remaining fuel `rem = r - l` for structural termination.
-/
def scan1 (ranks : Nat → Nat) (nth : Nat) : Nat → Nat → Nat
  | l, 0 => l
  | l, rem + 1 => if ranks (l + 1) < nth then scan1 ranks nth (l + 1) rem else l

theorem scan1_correct (ranks : Nat → Nat) (nth : Nat) :
    ∀ rem l, ranks l < nth → nth ≤ ranks (l + rem + 1) →
      let w := scan1 ranks nth l rem
      l ≤ w ∧ w ≤ l + rem ∧ ranks w < nth ∧ nth ≤ ranks (w + 1) := by
  intro rem
  induction rem with
  | zero =>
    intro l hlo hhi
    simp only [scan1]
    exact ⟨Nat.le_refl l, by omega, hlo, by simpa using hhi⟩
  | succ rem ih =>
    intro l hlo hhi
    simp only [scan1]
    by_cases hlt : ranks (l + 1) < nth
    · simp [hlt]
      have hhi' : nth ≤ ranks ((l + 1) + rem + 1) := by
        have heq : (l + 1) + rem + 1 = l + (rem + 1) + 1 := by omega
        rw [heq]; exact hhi
      have ⟨h1, h2, h3, h4⟩ := ih (l + 1) hlt hhi'
      exact ⟨by omega, by omega, h3, h4⟩
    · simp [hlt, hlo]
      omega

/--
  Models the exact `scan_8` coarse stride loop in `search_amd64.s`:
    while l + 7 < r && ranks[l + 8] < nth { l += 8 }
  Parameterized by fuel `rem` (any `rem >= r - l`).
-/
def scan8 (ranks : Nat → Nat) (nth r : Nat) : Nat → Nat → Nat
  | l, 0 => l
  | l, rem + 1 =>
      if l + 7 < r ∧ ranks (l + 8) < nth then scan8 ranks nth r (l + 8) rem else l

theorem scan8_preserves_inv (ranks : Nat → Nat) (nth r : Nat) :
    ∀ rem l, l ≤ r → ranks l < nth →
      let l' := scan8 ranks nth r l rem
      l ≤ l' ∧ l' ≤ r ∧ ranks l' < nth := by
  intro rem
  induction rem with
  | zero =>
    intro l hle hlo
    simp only [scan8]
    exact ⟨Nat.le_refl l, hle, hlo⟩
  | succ rem ih =>
    intro l hle hlo
    simp only [scan8]
    by_cases hcond : l + 7 < r ∧ ranks (l + 8) < nth
    · simp [hcond]
      have ⟨h1, h2, h3⟩ := ih (l + 8) (by omega) hcond.2
      exact ⟨by omega, h2, h3⟩
    · simp [hcond]
      exact ⟨hle, hlo⟩

/--
  Combined Unbounded Rank-Scan Theorem (`scan_8` followed by `scan_1`):
  For ANY arbitrary bucket `[l, r]` (no span cap — covers spans > 100 or arbitrary size!)
  satisfying `l <= r` and `ranks l < nth <= ranks (r + 1)` (established by Theorem 2),
  `scan_8` followed by `scan_1` terminates strictly in `[l, r]` at the exact target word
  with `ranks w < nth <= ranks (w + 1)`.
-/
theorem rank_scan_loop_correct (ranks : Nat → Nat) (nth l r fuel : Nat)
    (hle : l ≤ r) (hlo : ranks l < nth) (hhi : nth ≤ ranks (r + 1)) :
    let l1 := scan8 ranks nth r l fuel
    let w  := scan1 ranks nth l1 (r - l1)
    l ≤ w ∧ w ≤ r ∧ ranks w < nth ∧ nth ≤ ranks (w + 1) := by
  have ⟨h8_1, h8_2, h8_3⟩ := scan8_preserves_inv ranks nth r fuel l hle hlo
  dsimp only
  have hhi' : nth ≤ ranks (scan8 ranks nth r l fuel + (r - scan8 ranks nth r l fuel) + 1) := by
    have heq : scan8 ranks nth r l fuel + (r - scan8 ranks nth r l fuel) + 1 = r + 1 := by omega
    rw [heq]; exact hhi
  have ⟨h1, h2, h3, h4⟩ := scan1_correct ranks nth (r - scan8 ranks nth r l fuel) (scan8 ranks nth r l fuel) h8_3 hhi'
  exact ⟨by omega, by omega, h3, h4⟩

/--
  Models the exact `next_word` zero-word skipping loop in `search_amd64.s`:
    while bits[i] == 0 { i++ }
  For ANY arbitrary run of consecutive zero words up to a witness non-zero word `k >= i`
  (guaranteed to exist within `bitmap.bits` by Theorem 1: `u + 2 <= mr`), the loop
  terminates strictly in `[i, k]` at the FIRST non-zero word `w` (`bits w != 0` and
  `∀ j, i <= j < w → bits j = 0`).
-/
def skipZeroWords (isNonZero : Nat → Bool) : Nat → Nat → Nat
  | i, 0 => i
  | i, rem + 1 => if isNonZero i then i else skipZeroWords isNonZero (i + 1) rem

theorem next_word_skip_loop_correct (isNonZero : Nat → Bool) :
    ∀ rem i, isNonZero (i + rem) = true →
      let w := skipZeroWords isNonZero i rem
      i ≤ w ∧ w ≤ i + rem ∧ isNonZero w = true ∧
      (∀ j, i ≤ j → j < w → isNonZero j = false) := by
  intro rem
  induction rem with
  | zero =>
    intro i hnz
    simp only [skipZeroWords]
    refine ⟨Nat.le_refl i, by omega, by simpa using hnz, ?_⟩
    intro j hj1 hj2; omega
  | succ rem ih =>
    intro i hnz
    simp only [skipZeroWords]
    cases hi : isNonZero i
    · simp
      have hnz' : isNonZero ((i + 1) + rem) = true := by
        have heq : (i + 1) + rem = i + (rem + 1) := by omega
        rw [heq]; exact hnz
      have ⟨h1, h2, h3, h4⟩ := ih (i + 1) hnz'
      refine ⟨by omega, by omega, h3, ?_⟩
      intro j hj1 hj2
      by_cases hjeq : j = i
      · rw [hjeq]; exact hi
      · exact h4 j (by omega) hj2
    · simp [hi]
      intro j hj1 hj2; omega

-- ============================================================================
-- Theorem 8: Unbounded ARM64 Packed `sel16`, `advance`, & Unaligned `next_word`
-- ============================================================================

/-- Unaligned 64-bit little-endian window starting at byte offset `byteOff`. -/
def window64 (w : Nat → Bool) (byteOff : Nat) : Nat → Bool :=
  fun i => w (8 * byteOff + i)

theorem popcntBelow_window64 (w : Nat → Bool) (byteOff m : Nat) :
    popcntBelow w (8 * byteOff + m) =
      popcntBelow w (8 * byteOff) + popcntBelow (window64 w byteOff) m :=
  popcntBelow_shift w (8 * byteOff) m

theorem popcntBelow_mono (w : Nat → Bool) {a b : Nat} (hab : a ≤ b) :
    popcntBelow w a ≤ popcntBelow w b := by
  have h := popcntBelow_shift w a (b - a)
  have heq : a + (b - a) = b := by omega
  rw [heq] at h
  omega

theorem popcntBelow_le_len (w : Nat → Bool) :
    ∀ m, popcntBelow w m ≤ m := by
  intro m
  induction m with
  | zero => simp [popcntBelow]
  | succ m ih =>
    simp only [popcntBelow]
    cases w m <;> simp <;> omega

theorem popcntBelow_const_above (w : Nat → Bool) {N : Nat}
    (hPad : ∀ i, N ≤ i → w i = false) :
    ∀ d, popcntBelow w (N + d) = popcntBelow w N := by
  intro d
  induction d with
  | zero => simp
  | succ d ih =>
    have heq : N + (d + 1) = (N + d) + 1 := by omega
    rw [heq, popcntBelow, hPad (N + d) (by omega)]
    simp [ih]

/--
  If `w` is zero-padded beyond `64 * numWords` (modeling `len(b.bits) = numWords`
  with the zeroed `+1` trailing `uint64` sentinel word in spare capacity), and
  `popcntBelow w (8 * byteOff) < popcntBelow w (64 * numWords)`, then `byteOff`
  satisfies `byteOff < 8 * numWords`, so the unaligned 8-byte load spanning
  `[byteOff, byteOff + 7]` stays strictly within `[0, 8 * (numWords + 1))`.
-/
theorem unaligned_load_in_bounds (w : Nat → Bool) {numWords byteOff : Nat}
    (hPad : ∀ i, 64 * numWords ≤ i → w i = false)
    (hLt : popcntBelow w (8 * byteOff) < popcntBelow w (64 * numWords)) :
    byteOff < 8 * numWords ∧ byteOff + 7 < 8 * (numWords + 1) := by
  have hBitLt : 8 * byteOff < 64 * numWords := by
    by_cases h : 8 * byteOff < 64 * numWords
    · exact h
    · have hge : 64 * numWords ≤ 8 * byteOff := by omega
      have hconst := popcntBelow_const_above w hPad (8 * byteOff - 64 * numWords)
      have heq : 64 * numWords + (8 * byteOff - 64 * numWords) = 8 * byteOff := by omega
      rw [heq] at hconst
      omega
  omega

/--
  Theorem 8a — Packed `sel16` Entry Construction & Initial Query Invariant:
  When the `(16 * t + 1)`-th set bit of `w` sits at global bit index `absBit`
  (`w absBit = true` and `popcntBelow w absBit = 16 * t`), setting
    `byteOff = absBit / 8`
    `remBias = 16 * t - popcntBelow w (8 * byteOff)`
  satisfies:
    1. `popcntBelow w (8 * byteOff) <= 16 * t` (exact non-negative `remBias`),
    2. `remBias < popcntBelow (window64 w byteOff) 8` and `remBias < 8`
       (fits in the 3-bit low field of `(byteOff << 3) | remBias`),
    3. For any `nth` in bucket `t` (`(nth - 1) / 16 = t`), the initial query
       remainder `rem0 = (nth - 1) % 16 + remBias` satisfies `rem0 <= 22`
       and `popcntBelow w (8 * byteOff) + rem0 = nth - 1`.
-/
theorem sel16_entry_invariant (w : Nat → Bool) {t absBit nth : Nat}
    (hSet : w absBit = true)
    (hRank : popcntBelow w absBit = 16 * t)
    (hBkt : (nth - 1) / 16 = t) :
    let byteOff := absBit / 8
    let remBias := 16 * t - popcntBelow w (8 * byteOff)
    let rem0 := (nth - 1) % 16 + remBias
    popcntBelow w (8 * byteOff) ≤ 16 * t ∧
    remBias < popcntBelow (window64 w byteOff) 8 ∧
    remBias < 8 ∧
    rem0 ≤ 22 ∧
    popcntBelow w (8 * byteOff) + rem0 = nth - 1 := by
  dsimp only
  have hBaseLe : 8 * (absBit / 8) ≤ absBit := by omega
  have hLo : popcntBelow w (8 * (absBit / 8)) ≤ 16 * t := by
    rw [← hRank]
    exact popcntBelow_mono w hBaseLe
  have hSubBitLt : absBit - 8 * (absBit / 8) < 8 := by omega
  have hNextLe : absBit + 1 ≤ 8 * (absBit / 8) + 8 := by omega
  have hPopNext : popcntBelow w (absBit + 1) = 16 * t + 1 := by
    rw [popcntBelow, hRank, hSet]
    simp
  have hByteEnd := popcntBelow_mono w hNextLe
  have hByteShift := popcntBelow_window64 w (absBit / 8) 8
  have hByteLe8 := popcntBelow_le_len (window64 w (absBit / 8)) 8
  have hRemLtByte : 16 * t - popcntBelow w (8 * (absBit / 8)) < popcntBelow (window64 w (absBit / 8)) 8 := by
    omega
  have hRemLt8 : 16 * t - popcntBelow w (8 * (absBit / 8)) < 8 := by omega
  have hMod : (nth - 1) % 16 < 16 := by omega
  have hDivMod : 16 * t + (nth - 1) % 16 = nth - 1 := by omega
  exact ⟨hLo, hRemLtByte, hRemLt8, by omega, by omega⟩

/--
  Models the exact `advance` loop in `search_arm64.s` (`sp16_loop` / `sf_sel_loop` / `sp_sel_loop`):
    while rem >= popcnt(window64(byteOff)) { rem -= popcnt(window64(byteOff)); byteOff += 8 }
-/
def advanceWindow (w : Nat → Bool) : Nat → Nat → Nat → Nat × Nat
  | byteOff, rem, 0 => (byteOff, rem)
  | byteOff, rem, fuel + 1 =>
      let pc := popcntBelow (window64 w byteOff) 64
      if pc ≤ rem then
        advanceWindow w (byteOff + 8) (rem - pc) fuel
      else
        (byteOff, rem)

/--
  Theorem 8b — Unbounded `sel16` `advance` Loop Correctness & Memory Safety:
  For ANY unbounded bitvector `w` of `numWords` words (zero-padded beyond `64 * numWords`),
  ANY `1 <= nth <= popcntBelow w (64 * numWords)`, ANY starting `(byteOff, rem)` with
  `popcntBelow w (8 * byteOff) + rem = nth - 1`, and ANY fuel with
  `8 * numWords <= byteOff + 8 * fuel`:
    1. Every unaligned 8-byte load during and at the end of `advanceWindow` satisfies
       `b* < 8 * numWords` (so `[b*, b* + 7]` stays strictly in `[0, 8 * (numWords + 1))`),
    2. `advanceWindow` terminates with `rem* < popcntBelow (window64 w b*) 64`,
    3. `popcntBelow w (8 * b*) + rem* = nth - 1`,
    4. Combining with 64-bit intra-window selection (`broadword_composition_eq_select1`),
       `p1 := 8 * b* + select1From (window64 w b*) rem* 0 64` is the exact global
       `select1(w, nth - 1)` (`p1 < 64 * numWords`, `w p1 = true`, `popcntBelow w p1 = nth - 1`).
-/
theorem sel16_advance_loop_correct (w : Nat → Bool) {numWords nth : Nat}
    (hPad : ∀ i, 64 * numWords ≤ i → w i = false)
    (hNthPos : 1 ≤ nth)
    (hNthHi : nth ≤ popcntBelow w (64 * numWords)) :
    ∀ fuel byteOff rem,
      popcntBelow w (8 * byteOff) + rem = nth - 1 →
      8 * numWords ≤ byteOff + 8 * fuel →
      let res := advanceWindow w byteOff rem fuel
      let b := res.1
      let r := res.2
      b < 8 * numWords ∧
      b + 7 < 8 * (numWords + 1) ∧
      r < popcntBelow (window64 w b) 64 ∧
      popcntBelow w (8 * b) + r = nth - 1 ∧
      let p1 := 8 * b + select1From (window64 w b) r 0 64
      p1 < 64 * numWords ∧ w p1 = true ∧ popcntBelow w p1 = nth - 1 := by
  intro fuel
  induction fuel with
  | zero =>
    intro byteOff rem hInv hFuel
    have hLt : popcntBelow w (8 * byteOff) < popcntBelow w (64 * numWords) := by omega
    have ⟨hBnd, _⟩ := unaligned_load_in_bounds w hPad hLt
    omega
  | succ fuel ih =>
    intro byteOff rem hInv hFuel
    have hLt : popcntBelow w (8 * byteOff) < popcntBelow w (64 * numWords) := by omega
    have ⟨hBnd, hPadBnd⟩ := unaligned_load_in_bounds w hPad hLt
    simp only [advanceWindow]
    split
    · rename_i hAdv
      have hShift := popcntBelow_window64 w byteOff 64
      have hNextEq : 8 * (byteOff + 8) = 8 * byteOff + 64 := by omega
      have hNextInv : popcntBelow w (8 * (byteOff + 8)) + (rem - popcntBelow (window64 w byteOff) 64) = nth - 1 := by
        rw [hNextEq, hShift]
        omega
      exact ih (byteOff + 8) (rem - popcntBelow (window64 w byteOff) 64) hNextInv (by omega)
    · rename_i hAdv
      have hRemLt : rem < popcntBelow (window64 w byteOff) 64 := by omega
      have hSel := select1From_spec (window64 w byteOff) rem 64 0 (by simp [popcntBelow]) (by simpa using hRemLt)
      dsimp only at hSel ⊢
      have hShiftP1 := popcntBelow_window64 w byteOff (select1From (window64 w byteOff) rem 0 64)
      have hP1Rank : popcntBelow w (8 * byteOff + select1From (window64 w byteOff) rem 0 64) = nth - 1 := by
        omega
      have hP1Lt : 8 * byteOff + select1From (window64 w byteOff) rem 0 64 < 64 * numWords := by
        by_cases h : 8 * byteOff + select1From (window64 w byteOff) rem 0 64 < 64 * numWords
        · exact h
        · have hZero := hPad (8 * byteOff + select1From (window64 w byteOff) rem 0 64) (by omega)
          have hTrue : w (8 * byteOff + select1From (window64 w byteOff) rem 0 64) = true := hSel.2.2.1
          rw [hZero] at hTrue
          cases hTrue
      exact ⟨hBnd, hPadBnd, hRemLt, hInv, hP1Lt, hSel.2.2.1, hP1Rank⟩

/--
  Helper: `tzcntFrom f k len` equals `select1From f 0 k len` whenever `f` has no
  set bits below `k` (i.e. `popcntBelow f k = 0`), establishing that `TZCNT` of the
  first non-zero window finds its 0-th set bit.
-/
theorem tzcntFrom_eq_select1From_zero (f : Nat → Bool) :
    ∀ len k, popcntBelow f k = 0 → tzcntFrom f k len = select1From f 0 k len := by
  intro len
  induction len with
  | zero => intro k _; rfl
  | succ len ih =>
    intro k hk0
    simp only [tzcntFrom, select1From]
    cases hfk : f k
    · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      have hk1 : popcntBelow f (k + 1) = 0 := by simp [popcntBelow, hfk, hk0]
      exact ih (k + 1) hk1
    · simp [hk0]

/--
  Models ARM64's byte-offset `next_word` zero-window skipping loop (`ADD $8, R3; MOVD; CBZ`):
    while window64(byteOff) == 0 { byteOff += 8 }
-/
def skipZeroUnalignedWindows (w : Nat → Bool) : Nat → Nat → Nat
  | byteOff, 0 => byteOff
  | byteOff, fuel + 1 =>
      if 0 < popcntBelow (window64 w byteOff) 64 then byteOff
      else skipZeroUnalignedWindows w (byteOff + 8) fuel

/--
  Theorem 8c — Unbounded ARM64 Unaligned `next_word` Loop Correctness & Memory Safety:
  When `p1` was the last set bit in window `b*` (`popcntBelow w (8 * (b* + 8)) = nth`)
  and `nth < popcntBelow w (64 * numWords)` (guaranteed by Theorem 1: `u + 2 <= mr`),
  skipping consecutive zero 8-byte unaligned windows starting at `b* + 8` terminates
  strictly in bounds (`b2 < 8 * numWords`, so `[b2, b2 + 7] ⊂ [0, 8 * (numWords + 1))`)
  and `p2 := 8 * b2 + tzcntFrom (window64 w b2) 0 64` equals the exact global `select1(w, nth)`.
-/
theorem sel16_unaligned_next_word_correct (w : Nat → Bool) {numWords nth : Nat}
    (hPad : ∀ i, 64 * numWords ≤ i → w i = false)
    (hNthLt : nth < popcntBelow w (64 * numWords)) :
    ∀ fuel byteOff,
      popcntBelow w (8 * byteOff) = nth →
      8 * numWords ≤ byteOff + 8 * fuel →
      let b2 := skipZeroUnalignedWindows w byteOff fuel
      b2 < 8 * numWords ∧
      b2 + 7 < 8 * (numWords + 1) ∧
      0 < popcntBelow (window64 w b2) 64 ∧
      popcntBelow w (8 * b2) = nth ∧
      let p2 := 8 * b2 + tzcntFrom (window64 w b2) 0 64
      p2 < 64 * numWords ∧ w p2 = true ∧ popcntBelow w p2 = nth := by
  intro fuel
  induction fuel with
  | zero =>
    intro byteOff hRank hFuel
    have hLt : popcntBelow w (8 * byteOff) < popcntBelow w (64 * numWords) := by omega
    have ⟨hBnd, _⟩ := unaligned_load_in_bounds w hPad hLt
    omega
  | succ fuel ih =>
    intro byteOff hRank hFuel
    have hLt : popcntBelow w (8 * byteOff) < popcntBelow w (64 * numWords) := by omega
    have ⟨hBnd, hPadBnd⟩ := unaligned_load_in_bounds w hPad hLt
    simp only [skipZeroUnalignedWindows]
    split
    · rename_i hNz
      have hTzEq := tzcntFrom_eq_select1From_zero (window64 w byteOff) 64 0 (by simp [popcntBelow])
      have hSel := select1From_spec (window64 w byteOff) 0 64 0 (by simp [popcntBelow]) (by simpa using hNz)
      dsimp only at hSel ⊢
      rw [hTzEq]
      have hShiftP2 := popcntBelow_window64 w byteOff (select1From (window64 w byteOff) 0 0 64)
      have hP2Rank : popcntBelow w (8 * byteOff + select1From (window64 w byteOff) 0 0 64) = nth := by
        omega
      have hP2Lt : 8 * byteOff + select1From (window64 w byteOff) 0 0 64 < 64 * numWords := by
        by_cases h : 8 * byteOff + select1From (window64 w byteOff) 0 0 64 < 64 * numWords
        · exact h
        · have hZero := hPad (8 * byteOff + select1From (window64 w byteOff) 0 0 64) (by omega)
          have hTrue : w (8 * byteOff + select1From (window64 w byteOff) 0 0 64) = true := hSel.2.2.1
          rw [hZero] at hTrue
          cases hTrue
      exact ⟨hBnd, hPadBnd, hNz, hRank, hP2Lt, hSel.2.2.1, hP2Rank⟩
    · rename_i hNz
      have hZeroPc : popcntBelow (window64 w byteOff) 64 = 0 := by omega
      have hShift := popcntBelow_window64 w byteOff 64
      have hNextEq : 8 * (byteOff + 8) = 8 * byteOff + 64 := by omega
      have hNextRank : popcntBelow w (8 * (byteOff + 8)) = nth := by
        rw [hNextEq, hShift]
        omega
      exact ih (byteOff + 8) hNextRank (by omega)

end SutrieProofs
