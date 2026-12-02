/-!
# Formal Specification and Soundness Theorems for DNA Minimizer Orders (`sigma = 4`)

Pure Lean 4 (`v4.33.1`, zero Mathlib dependency, zero `sorry`, zero `native_decide`,
standard axioms `[propext, Quot.sound]` only).

Matches the exact mathematical definition of single-strand cyclic charged-context minimizer density
with leftmost tie-breaking and Kille et al. (Bioinformatics 2025, doi:10.1093/bioinformatics/btae736)
forward-scheme lower bound implemented in `verifiers/verifier_v1.py`.
-/

namespace DnaMinimizerCerts

/-- Extract the `p`-th `k`-mer (`0 ≤ p < w`) of a base-4 encoded window of length `k + w - 1`,
where `size = 4 ^ k`. Position `0` is the leftmost `k`-mer and position `w - 1` is the rightmost. -/
def kmerAt (size w win p : Nat) : Nat :=
  (win / (4 ^ (w - 1 - p))) % size

/-- Leftmost minimum `k`-mer position `∈ {0, ..., w - 1}` in a base-4 encoded window,
matching `minimizer_picks` in `verifiers/verifier_v1.py` verbatim. -/
def windowPick (size w : Nat) (rank : Array Nat) (win : Nat) : Nat :=
  let rec go (pos cur bestRank bestPos : Nat) : Nat :=
    match pos with
    | 0 => bestPos
    | p + 1 =>
      let cur' := cur / 4
      let cand := rank.getD (cur' % size) 0
      if cand ≤ bestRank then go p cur' cand p
      else go p cur' bestRank bestPos
  go (w - 1) win (rank.getD (win % size) 0) (w - 1)

/-- Canonical semantic specification: `p` is the leftmost minimum rank position in `[0, w)`. -/
def IsLeftmostMin (size w : Nat) (rank : Array Nat) (win p : Nat) : Prop :=
  p < w ∧
  (∀ q, q < w → rank.getD (kmerAt size w win p) 0 ≤ rank.getD (kmerAt size w win q) 0) ∧
  (∀ q, q < p → rank.getD (kmerAt size w win p) 0 < rank.getD (kmerAt size w win q) 0)

private theorem div_pow_succ (x k : Nat) : x / 4 ^ (k + 1) = (x / 4 ^ k) / 4 := by
  rw [Nat.pow_succ, Nat.div_div_eq_div_mul]

private theorem windowPick_go_spec (size w win : Nat) (rank : Array Nat)
    (pos cur bestRank bestPos : Nat)
    (hpos : pos < w)
    (hcur : cur = win / 4 ^ (w - 1 - pos))
    (hbp_lo : pos ≤ bestPos) (hbp_hi : bestPos < w)
    (hbr : bestRank = rank.getD (kmerAt size w win bestPos) 0)
    (hmin : ∀ q, pos ≤ q → q < w → bestRank ≤ rank.getD (kmerAt size w win q) 0)
    (hlt : ∀ q, pos ≤ q → q < bestPos → bestRank < rank.getD (kmerAt size w win q) 0) :
    IsLeftmostMin size w rank win (windowPick.go size rank pos cur bestRank bestPos) := by
  induction pos generalizing cur bestRank bestPos with
  | zero =>
    unfold windowPick.go
    refine ⟨hbp_hi, ?_, ?_⟩
    · intro q hq
      rw [← hbr]
      exact hmin q (Nat.zero_le q) hq
    · intro q hq
      rw [← hbr]
      exact hlt q (Nat.zero_le q) hq
  | succ p ih =>
    unfold windowPick.go
    dsimp only
    have hp_lt : p < w := Nat.lt_of_succ_lt hpos
    have hexp : w - 1 - p = (w - 1 - (p + 1)) + 1 := by omega
    have hcur' : cur / 4 = win / 4 ^ (w - 1 - p) := by
      rw [hcur, hexp, div_pow_succ]
    have hcand : (cur / 4) % size = kmerAt size w win p := by
      rw [hcur']; rfl
    by_cases hle : rank.getD ((cur / 4) % size) 0 ≤ bestRank
    · rw [if_pos hle]
      apply ih (cur / 4) (rank.getD ((cur / 4) % size) 0) p hp_lt hcur' (Nat.le_refl p) hp_lt
      · rw [hcand]
      · intro q hq1 hq2
        by_cases hqp : q = p
        · subst hqp; rw [hcand]; exact Nat.le_refl _
        · have hq_ge : p + 1 ≤ q := by omega
          exact Nat.le_trans hle (hmin q hq_ge hq2)
      · intro q hq1 hq2
        omega
    · rw [if_neg hle]
      have hgt : bestRank < rank.getD (kmerAt size w win p) 0 := by
        rw [← hcand]; omega
      apply ih (cur / 4) bestRank bestPos hp_lt hcur' (by omega) hbp_hi hbr
      · intro q hq1 hq2
        by_cases hqp : q = p
        · subst hqp; exact Nat.le_of_lt hgt
        · exact hmin q (by omega) hq2
      · intro q hq1 hq2
        by_cases hqp : q = p
        · subst hqp; exact hgt
        · exact hlt q (by omega) hq2

/-- Exact semantic correctness of `windowPick`: for every `w ≥ 1`, `windowPick` returns the
unique leftmost minimum `k`-mer position in `[0, w)`. -/
theorem windowPick_spec (size w win : Nat) (rank : Array Nat) (hw : 1 ≤ w) :
    IsLeftmostMin size w rank win (windowPick size w rank win) := by
  unfold windowPick
  apply windowPick_go_spec size w win rank (w - 1) win (rank.getD (win % size) 0) (w - 1)
  · omega
  · have : w - 1 - (w - 1) = 0 := Nat.sub_self _
    rw [this, Nat.pow_zero, Nat.div_one]
  · exact Nat.le_refl _
  · omega
  · unfold kmerAt
    have : w - 1 - (w - 1) = 0 := Nat.sub_self _
    rw [this, Nat.pow_zero, Nat.div_one]
  · intro q hq1 hq2
    have hqe : q = w - 1 := by omega
    subst hqe
    unfold kmerAt
    have : w - 1 - (w - 1) = 0 := Nat.sub_self _
    rw [this, Nat.pow_zero, Nat.div_one]
    exact Nat.le_refl _
  · intro q hq1 hq2
    omega

/-- Window overlap identity: for `size = 4 ^ k` and `wCount = size * 4 ^ (w - 1)`,
the `(q + 1)`-th `k`-mer of the left window `ctx / 4` equals the `q`-th `k`-mer of the
right window `ctx % wCount` for every `q < w - 1`. -/
theorem kmerAt_overlap (k w ctx q : Nat) (hq : q + 1 < w) :
    kmerAt (4 ^ k) w (ctx / 4) (q + 1) =
    kmerAt (4 ^ k) w (ctx % (4 ^ k * 4 ^ (w - 1))) q := by
  unfold kmerAt
  have h1 : (w - 1 - (q + 1)).succ = w - 1 - q := by omega
  have hdiv : (ctx / 4) / 4 ^ (w - 1 - (q + 1)) = ctx / 4 ^ (w - 1 - q) := by
    rw [Nat.div_div_eq_div_mul, Nat.mul_comm 4, ← Nat.pow_succ, h1]
  rw [hdiv]
  have hpow : 4 ^ (w - 1) = 4 ^ (w - 1 - q) * 4 ^ q := by
    rw [← Nat.pow_add]
    have : (w - 1 - q) + q = w - 1 := by omega
    rw [this]
  have hApos : 0 < 4 ^ k := Nat.pow_pos (by decide : 0 < 4)
  have hBpos : 0 < 4 ^ (w - 1 - q) := Nat.pow_pos (by decide : 0 < 4)
  have hDpos : 0 < 4 ^ q := Nat.pow_pos (by decide : 0 < 4)
  have hmod : ctx % (4 ^ k * 4 ^ (w - 1)) = ctx % (4 ^ (w - 1 - q) * (4 ^ k * 4 ^ q)) := by
    rw [hpow, ← Nat.mul_assoc, Nat.mul_comm (4 ^ k) (4 ^ (w - 1 - q)), Nat.mul_assoc]
  rw [hmod]
  have hdivmod :
      ctx % (4 ^ (w - 1 - q) * (4 ^ k * 4 ^ q)) / 4 ^ (w - 1 - q) =
      (ctx / 4 ^ (w - 1 - q)) % (4 ^ k * 4 ^ q) := by
    have hADpos : 0 < 4 ^ k * 4 ^ q := Nat.mul_pos hApos hDpos
    have hlt : ctx % (4 ^ (w - 1 - q) * (4 ^ k * 4 ^ q)) < 4 ^ (w - 1 - q) * (4 ^ k * 4 ^ q) :=
      Nat.mod_lt ctx (Nat.mul_pos hBpos hADpos)
    have hdiv_lt : ctx % (4 ^ (w - 1 - q) * (4 ^ k * 4 ^ q)) / 4 ^ (w - 1 - q) < 4 ^ k * 4 ^ q :=
      (Nat.div_lt_iff_lt_mul hBpos).2 (by simpa [Nat.mul_comm] using hlt)
    have hq_eq : 4 ^ (w - 1 - q) * ((4 ^ k * 4 ^ q) * (ctx / (4 ^ (w - 1 - q) * (4 ^ k * 4 ^ q)))) +
        ctx % (4 ^ (w - 1 - q) * (4 ^ k * 4 ^ q)) = ctx := by
      rw [← Nat.mul_assoc]
      exact Nat.div_add_mod ctx (4 ^ (w - 1 - q) * (4 ^ k * 4 ^ q))
    have hstep : ctx / 4 ^ (w - 1 - q) =
        (4 ^ k * 4 ^ q) * (ctx / (4 ^ (w - 1 - q) * (4 ^ k * 4 ^ q))) +
        ctx % (4 ^ (w - 1 - q) * (4 ^ k * 4 ^ q)) / 4 ^ (w - 1 - q) := by
      conv => lhs; rw [← hq_eq]
      rw [Nat.mul_add_div hBpos]
    rw [hstep, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hdiv_lt]
  rw [hdivmod, Nat.mod_mul_right_mod]

/-- **Universal Forward-Scheme Theorem (`minimizer_is_forward`):**
Every minimizer order on alphabet `σ = 4` (for ALL `k ≥ 1`, ALL `w ≥ 2`, ALL `rank`)
induces a valid forward sampling scheme: the selected position never moves backward
across consecutive overlapping windows (`pick(W0) ≤ pick(W1) + 1`). -/
theorem minimizer_is_forward (k w ctx : Nat) (rank : Array Nat) (hw : 2 ≤ w) :
    windowPick (4 ^ k) w rank (ctx / 4) ≤
    windowPick (4 ^ k) w rank (ctx % (4 ^ k * 4 ^ (w - 1))) + 1 := by
  have h0 := windowPick_spec (4 ^ k) w (ctx / 4) rank (by omega)
  have h1 := windowPick_spec (4 ^ k) w (ctx % (4 ^ k * 4 ^ (w - 1))) rank (by omega)
  by_cases hge : windowPick (4 ^ k) w rank (ctx / 4) ≤
      windowPick (4 ^ k) w rank (ctx % (4 ^ k * 4 ^ (w - 1))) + 1
  · exact hge
  · exfalso
    have hlt : windowPick (4 ^ k) w rank (ctx % (4 ^ k * 4 ^ (w - 1))) + 1 <
        windowPick (4 ^ k) w rank (ctx / 4) := by omega
    have hp0_lt : windowPick (4 ^ k) w rank (ctx / 4) < w := h0.1
    have hp1_lt : windowPick (4 ^ k) w rank (ctx % (4 ^ k * 4 ^ (w - 1))) + 1 < w := by omega
    have h_ov1 := kmerAt_overlap k w ctx (windowPick (4 ^ k) w rank (ctx % (4 ^ k * 4 ^ (w - 1)))) hp1_lt
    have hp0m1 : (windowPick (4 ^ k) w rank (ctx / 4) - 1) + 1 =
        windowPick (4 ^ k) w rank (ctx / 4) := by omega
    have h_ov0 : kmerAt (4 ^ k) w (ctx / 4) (windowPick (4 ^ k) w rank (ctx / 4)) =
        kmerAt (4 ^ k) w (ctx % (4 ^ k * 4 ^ (w - 1))) (windowPick (4 ^ k) w rank (ctx / 4) - 1) := by
      rw [← hp0m1]
      exact kmerAt_overlap k w ctx (windowPick (4 ^ k) w rank (ctx / 4) - 1) (by omega)
    have h_w0_lt := h0.2.2 (windowPick (4 ^ k) w rank (ctx % (4 ^ k * 4 ^ (w - 1))) + 1) hlt
    have h_w1_le := h1.2.1 (windowPick (4 ^ k) w rank (ctx / 4) - 1) (by omega)
    rw [h_ov0, h_ov1] at h_w0_lt
    omega

/-- Strict bijection predicate on `[0, n)` for a rank table `rank : Array Nat`. -/
def IsBijection (n : Nat) (rank : Array Nat) : Prop :=
  rank.size = n ∧
  (∀ i, i < n → rank.getD i 0 < n) ∧
  (∀ i j, i < n → j < n → rank.getD i 0 = rank.getD j 0 → i = j)

/-- O(n) witness-assisted bijection checker: verifies `inv[rank[i]] = i` for all `i < n`. -/
def checkBijectionWithInv (n : Nat) (rank inv : Array Nat) : Bool :=
  if rank.size != n || inv.size != n then false
  else
    let rec go (i : Nat) : Bool :=
      match i with
      | 0 => true
      | m + 1 =>
        let r := rank.getD m 0
        if r < n && inv.getD r 0 == m then go m else false
    go n

private theorem checkBijectionWithInv_go_sound (n : Nat) (rank inv : Array Nat) :
    ∀ k, checkBijectionWithInv.go n rank inv k = true →
      ∀ i, i < k → rank.getD i 0 < n ∧ inv.getD (rank.getD i 0) 0 = i := by
  intro k
  induction k with
  | zero => intro _ i hi; omega
  | succ m ih =>
    unfold checkBijectionWithInv.go
    dsimp only
    intro h i hi
    split at h
    · rename_i hcond
      have h1 : rank.getD m 0 < n := by
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcond
        exact hcond.1
      have h2 : inv.getD (rank.getD m 0) 0 = m := by
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcond
        exact hcond.2
      by_cases him : i = m
      · subst him; exact ⟨h1, h2⟩
      · exact ih h i (by omega)
    · cases h

/-- Soundness of the O(n) witness-assisted bijection checker. -/
theorem isBijection_of_check (n : Nat) (rank inv : Array Nat)
    (h : checkBijectionWithInv n rank inv = true) :
    IsBijection n rank := by
  unfold checkBijectionWithInv at h
  by_cases hsz : rank.size = n
  · by_cases hisz : inv.size = n
    · have hfalse : (rank.size != n || inv.size != n) = false := by simp [hsz, hisz]
      rw [hfalse] at h
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      have hall := checkBijectionWithInv_go_sound n rank inv n h
      refine ⟨hsz, fun i hi => (hall i hi).1, fun i j hi hj heq => ?_⟩
      have hi' := (hall i hi).2
      have hj' := (hall j hj).2
      rw [heq] at hi'
      rw [← hi', hj']
    · have htrue : (rank.size != n || inv.size != n) = true := by simp [hisz]
      rw [htrue] at h
      simp at h
  · have htrue : (rank.size != n || inv.size != n) = true := by simp [hsz]
    rw [htrue] at h
    simp at h

/-- Precomputed picks array for all `wCount = size * 4 ^ (w - 1)` windows. -/
def allPicks (size w : Nat) (rank : Array Nat) : Array Nat :=
  let wCount := size * (4 ^ (w - 1))
  let rec go (i : Nat) (acc : Array Nat) : Array Nat :=
    match i with
    | 0 => acc
    | m + 1 => go m (acc.push (windowPick size w rank (wCount - 1 - m)))
  go wCount (Array.mkEmpty wCount)

/-- Direct semantic definition of the exact cyclic charged-context count across all
`4 * size * 4 ^ (w - 1) = 4 ^ (k + w)` length-`(k + w)` DNA contexts. -/
def chargedCount (size w : Nat) (rank : Array Nat) : Nat :=
  let wCount := size * (4 ^ (w - 1))
  let rec go (rem acc : Nat) : Nat :=
    match rem with
    | 0 => acc
    | ctx + 1 =>
      let left := windowPick size w rank (ctx / 4)
      let right := windowPick size w rank (ctx % wCount) + 1
      go ctx (if left ≠ right then acc + 1 else acc)
  go (4 * wCount) 0

/-- Fast equivalent charged-context counter using precomputed `picks` array (proved equal to
`chargedCount` below!). -/
def chargedCountFast (size w : Nat) (rank : Array Nat) : Nat :=
  let wCount := size * (4 ^ (w - 1))
  let picks := allPicks size w rank
  let rec go (rem acc : Nat) : Nat :=
    match rem with
    | 0 => acc
    | ctx + 1 =>
      let left := picks.getD (ctx / 4) 0
      let right := picks.getD (ctx % wCount) 0 + 1
      go ctx (if left ≠ right then acc + 1 else acc)
  go (4 * wCount) 0

private theorem allPicks_go_spec (size w : Nat) (rank : Array Nat) (wCount : Nat) :
    ∀ rem acc, rem + acc.size = wCount →
      (∀ j, j < acc.size → acc.getD j 0 = windowPick size w rank j) →
      (allPicks.go size w rank wCount rem acc).size = wCount ∧
      ∀ j, j < wCount → (allPicks.go size w rank wCount rem acc).getD j 0 = windowPick size w rank j := by
  intro rem
  induction rem with
  | zero =>
    intro acc hlen hacc
    unfold allPicks.go
    have hsz : acc.size = wCount := by omega
    exact ⟨hsz, fun j hj => hacc j (by omega)⟩
  | succ m ih =>
    intro acc hlen hacc
    unfold allPicks.go
    have hidx : wCount - 1 - m = acc.size := by omega
    apply ih (acc.push (windowPick size w rank (wCount - 1 - m)))
    · simp [Array.size_push]; omega
    · intro j hj
      simp only [Array.size_push] at hj
      by_cases hje : j < acc.size
      · have hget : (acc.push (windowPick size w rank (wCount - 1 - m))).getD j 0 = acc.getD j 0 := by
          simp [Array.getD, hje, Array.size_push, Nat.lt_trans hje (Nat.lt_succ_self _), Array.getElem_push_lt]
        rw [hget]
        exact hacc j hje
      · have hjeq : j = acc.size := by omega
        subst hjeq
        have hget : (acc.push (windowPick size w rank (wCount - 1 - m))).getD acc.size 0 =
            windowPick size w rank (wCount - 1 - m) := by
          simp [Array.getD, Array.size_push]
        rw [hget, hidx]

private theorem allPicks_getD (size w : Nat) (rank : Array Nat) (j : Nat)
    (hj : j < size * 4 ^ (w - 1)) :
    (allPicks size w rank).getD j 0 = windowPick size w rank j := by
  unfold allPicks
  dsimp only
  have h := allPicks_go_spec size w rank (size * 4 ^ (w - 1)) (size * 4 ^ (w - 1))
    (Array.mkEmpty (size * 4 ^ (w - 1))) (by simp) (by intro i hi; simp at hi)
  exact h.2 j hj

private theorem chargedCountFast_go_eq (size w : Nat) (rank : Array Nat)
    (hwc : 0 < size * 4 ^ (w - 1)) :
    ∀ rem acc, rem ≤ 4 * (size * 4 ^ (w - 1)) →
      chargedCountFast.go (size * 4 ^ (w - 1)) (allPicks size w rank) rem acc =
      chargedCount.go size w rank (size * 4 ^ (w - 1)) rem acc := by
  intro rem
  induction rem with
  | zero => intro acc _; rfl
  | succ ctx ih =>
    intro acc hle
    unfold chargedCountFast.go chargedCount.go
    dsimp only
    have hdiv : ctx / 4 < size * 4 ^ (w - 1) := by omega
    have hmod : ctx % (size * 4 ^ (w - 1)) < size * 4 ^ (w - 1) := Nat.mod_lt ctx hwc
    rw [allPicks_getD size w rank (ctx / 4) hdiv,
        allPicks_getD size w rank (ctx % (size * 4 ^ (w - 1))) hmod]
    exact ih _ (by omega)

/-- Exact equivalence between the fast precomputed counter and the canonical `chargedCount`. -/
theorem chargedCountFast_eq (size w : Nat) (rank : Array Nat) (hs : 0 < size) :
    chargedCountFast size w rank = chargedCount size w rank := by
  unfold chargedCountFast chargedCount
  dsimp only
  have hwc : 0 < size * 4 ^ (w - 1) := Nat.mul_pos hs (Nat.pow_pos (by decide : 0 < 4))
  exact chargedCountFast_go_eq size w rank hwc (4 * (size * 4 ^ (w - 1))) 0 (Nat.le_refl _)

/-- Kille et al. (Bioinformatics 2025) exact forward-scheme lower-bound count `C(sigma, k, w)`
via Möbius primitive-word decomposition over divisors of `w + k` (structurally recursive for
direct kernel evaluation without `native_decide`). -/
def killeCount (sigma k w : Nat) : Nat :=
  let len := w + k
  let rec go (rem p : Nat) (prims : List (Nat × Nat)) (acc : Nat) : Nat :=
    match rem with
    | 0 => acc
    | r + 1 =>
      if len % p != 0 then go r (p + 1) prims acc
      else
        let sub := prims.foldl (fun s (pair : Nat × Nat) =>
          if p % pair.1 == 0 then s + pair.2 else s) 0
        let prim := sigma ^ p - sub
        let contrib := (prim / p) * ((p + w - 1) / w)
        go r (p + 1) ((p, prim) :: prims) (acc + contrib)
  go len 1 [] 0

/-- Certified Kille lower-bound values matching `verifiers/verifier_v1.py` self-tests. -/
theorem kille_values_dna :
    killeCount 4 3 2 = 616 ∧
    killeCount 4 4 3 = 7024 ∧
    killeCount 4 5 2 = 9364 ∧
    killeCount 4 5 4 = 87384 ∧
    killeCount 4 6 5 = 1143904 := by
  decide

/-! ### `O(log n)` Balanced Binary Tree Accelerator (Pure Kernel Reduction, Zero `native_decide`) -/

/-- Complete binary tree of depth `d` storing `2 ^ d` natural numbers with `O(d)` kernel lookup. -/
inductive BinTree where
  | leaf (val : Nat) : BinTree
  | node (lo hi : BinTree) : BinTree

/-- Look up index `idx` in a complete binary tree of depth `d` by low-to-high bits of `idx`. -/
def BinTree.get (t : BinTree) (idx : Nat) : Nat :=
  match t with
  | .leaf v => v
  | .node lo hi => if idx % 2 == 0 then lo.get (idx / 2) else hi.get (idx / 2)

/-- Build a complete binary tree of depth `d` representing `f` on `[0, 2 ^ d)` (stride `step`, offset `off`). -/
def BinTree.ofFn (d : Nat) (f : Nat → Nat) (off step : Nat) : BinTree :=
  match d with
  | 0 => .leaf (f off)
  | d' + 1 => .node (ofFn d' f off (2 * step)) (ofFn d' f (off + step) (2 * step))

private theorem BinTree.get_ofFn (d : Nat) (f : Nat → Nat) :
    ∀ off step idx, idx < 2 ^ d →
      (BinTree.ofFn d f off step).get idx = f (off + idx * step) := by
  induction d with
  | zero =>
    intro off step idx hi
    have hi0 : idx = 0 := by omega
    subst hi0
    simp [BinTree.ofFn, BinTree.get]
  | succ d' ih =>
    intro off step idx hi
    unfold BinTree.ofFn BinTree.get
    have hdiv : idx / 2 < 2 ^ d' := by
      have : 2 ^ (d' + 1) = 2 ^ d' * 2 := Nat.pow_succ 2 d'
      omega
    by_cases heven : idx % 2 = 0
    · simp only [heven, beq_self_eq_true, ↓reduceIte]
      rw [ih off (2 * step) (idx / 2) hdiv]
      congr 1
      have hmul : idx / 2 * (2 * step) = (idx / 2 * 2) * step := by rw [Nat.mul_assoc]
      rw [hmul]
      have hidx : idx / 2 * 2 = idx := by omega
      rw [hidx]
    · have hne : (idx % 2 == 0) = false := by
        cases h : idx % 2 with
        | zero => exact False.elim (heven h)
        | succ _ => rfl
      simp only [hne, Bool.false_eq_true, ↓reduceIte]
      rw [ih (off + step) (2 * step) (idx / 2) hdiv]
      congr 1
      have hmul : idx / 2 * (2 * step) = (idx / 2 * 2) * step := by rw [Nat.mul_assoc]
      have hidx : idx = idx / 2 * 2 + 1 := by omega
      calc off + step + idx / 2 * (2 * step)
          = off + (idx / 2 * 2 + 1) * step := by
            rw [Nat.add_mul, Nat.one_mul, ← hmul]
            omega
        _ = off + idx * step := by rw [← hidx]

/-- Exact lookup identity: `(BinTree.ofFn d f 0 1).get idx = f idx` for all `idx < 2 ^ d`. -/
theorem BinTree.get_ofFn_zero (d : Nat) (f : Nat → Nat) (idx : Nat) (h : idx < 2 ^ d) :
    (BinTree.ofFn d f 0 1).get idx = f idx := by
  rw [BinTree.get_ofFn d f 0 1 idx h, Nat.zero_add, Nat.mul_one]

/-- Fast `O(log n)` windowPick using a binary tree for `rank`. -/
def windowPickTree (size w : Nat) (rankTree : BinTree) (win : Nat) : Nat :=
  let rec go (pos cur bestRank bestPos : Nat) : Nat :=
    match pos with
    | 0 => bestPos
    | p + 1 =>
      let cur' := cur / 4
      let cand := rankTree.get (cur' % size)
      if cand ≤ bestRank then go p cur' cand p
      else go p cur' bestRank bestPos
  go (w - 1) win (rankTree.get (win % size)) (w - 1)

private theorem windowPickTree_go_eq (size : Nat) (rank : Array Nat) (rankTree : BinTree)
    (hs : 0 < size) (hagree : ∀ i, i < size → rankTree.get i = rank.getD i 0) :
    ∀ pos cur bestRank bestPos,
      windowPickTree.go size rankTree pos cur bestRank bestPos =
      windowPick.go size rank pos cur bestRank bestPos := by
  intro pos
  induction pos with
  | zero => intro _ _ _; rfl
  | succ p ih =>
    intro cur bestRank bestPos
    unfold windowPickTree.go windowPick.go
    dsimp only
    rw [hagree ((cur / 4) % size) (Nat.mod_lt _ hs)]
    by_cases hle : rank.getD ((cur / 4) % size) 0 ≤ bestRank
    · rw [if_pos hle, if_pos hle]; exact ih _ _ _
    · rw [if_neg hle, if_neg hle]; exact ih _ _ _

theorem windowPickTree_eq (size w : Nat) (rank : Array Nat) (rankTree : BinTree) (win : Nat)
    (hs : 0 < size) (hagree : ∀ i, i < size → rankTree.get i = rank.getD i 0) :
    windowPickTree size w rankTree win = windowPick size w rank win := by
  unfold windowPickTree windowPick
  rw [hagree (win % size) (Nat.mod_lt _ hs)]
  exact windowPickTree_go_eq size rank rankTree hs hagree (w - 1) win _ (w - 1)

/-- Fast chunked charged-context counter using a precomputed `picksTree` of depth `dPicks`
where `2 ^ dPicks = wCount = size * 4 ^ (w - 1)`. -/
def chargedChunkTree (wCount : Nat) (picksTree : BinTree) (start len : Nat) : Nat :=
  let rec go (rem ctx acc : Nat) : Nat :=
    match rem with
    | 0 => acc
    | r + 1 =>
      let left := picksTree.get (ctx / 4)
      let right := picksTree.get (ctx % wCount) + 1
      go r (ctx + 1) (if left ≠ right then acc + 1 else acc)
  go len start 0

private theorem chargedCount_go_add (size w : Nat) (rank : Array Nat) (wCount : Nat) :
    ∀ rem acc, chargedCount.go size w rank wCount rem acc =
      acc + chargedCount.go size w rank wCount rem 0 := by
  intro rem
  induction rem with
  | zero => intro acc; unfold chargedCount.go; omega
  | succ ctx ih =>
    intro acc
    unfold chargedCount.go
    dsimp only
    by_cases hne : windowPick size w rank (ctx / 4) ≠ windowPick size w rank (ctx % wCount) + 1
    · rw [if_pos hne, if_pos hne, ih (acc + 1), ih 1]; omega
    · rw [if_neg hne, if_neg hne, ih acc]

private theorem chargedChunkTree_go_add (wCount : Nat) (picksTree : BinTree) :
    ∀ rem ctx acc, chargedChunkTree.go wCount picksTree rem ctx acc =
      acc + chargedChunkTree.go wCount picksTree rem ctx 0 := by
  intro rem
  induction rem with
  | zero => intro ctx acc; unfold chargedChunkTree.go; omega
  | succ r ih =>
    intro ctx acc
    unfold chargedChunkTree.go
    dsimp only
    by_cases hne : picksTree.get (ctx / 4) ≠ picksTree.get (ctx % wCount) + 1
    · rw [if_pos hne, if_pos hne, ih (ctx + 1) (acc + 1), ih (ctx + 1) 1]; omega
    · rw [if_neg hne, if_neg hne, ih (ctx + 1) acc]

/-- Split a charged-context range `[start, start + a + b)` into `[start, start + a)` + `[start + a, start + a + b)`. -/
theorem chargedChunkTree_split (wCount : Nat) (picksTree : BinTree) (start a b : Nat) :
    chargedChunkTree wCount picksTree start (a + b) =
    chargedChunkTree wCount picksTree start a + chargedChunkTree wCount picksTree (start + a) b := by
  induction a generalizing start with
  | zero =>
    simp [chargedChunkTree, chargedChunkTree.go]
  | succ a' ih =>
    have h1 : a' + 1 + b = (a' + b) + 1 := by omega
    have h2 : start + (a' + 1) = (start + 1) + a' := by omega
    unfold chargedChunkTree
    rw [h1, h2]
    conv => lhs; unfold chargedChunkTree.go
    conv => rhs; arg 1; unfold chargedChunkTree.go
    dsimp only
    by_cases hne : picksTree.get (start / 4) ≠ picksTree.get (start % wCount) + 1
    · rw [if_pos hne,
          chargedChunkTree_go_add wCount picksTree (a' + b) (start + 1) (0 + 1),
          chargedChunkTree_go_add wCount picksTree a' (start + 1) (0 + 1)]
      have hih := ih (start + 1)
      unfold chargedChunkTree at hih
      omega
    · rw [if_neg hne]
      have hih := ih (start + 1)
      unfold chargedChunkTree at hih
      exact hih

/-- Exact bridge: `chargedChunkTree wCount picksTree 0 (4 * wCount) = chargedCount size w rank`
whenever `picksTree.get j = windowPick size w rank j` for all `j < wCount`. -/
theorem chargedChunkTree_eq_chargedCount (size w : Nat) (rank : Array Nat) (picksTree : BinTree)
    (hs : 0 < size)
    (hpicks : ∀ j, j < size * 4 ^ (w - 1) → picksTree.get j = windowPick size w rank j) :
    chargedChunkTree (size * 4 ^ (w - 1)) picksTree 0 (4 * (size * 4 ^ (w - 1))) =
    chargedCount size w rank := by
  have hwc : 0 < size * 4 ^ (w - 1) := Nat.mul_pos hs (Nat.pow_pos (by decide : 0 < 4))
  suffices hgen : ∀ n, n ≤ 4 * (size * 4 ^ (w - 1)) →
      chargedChunkTree (size * 4 ^ (w - 1)) picksTree 0 n =
      chargedCount.go size w rank (size * 4 ^ (w - 1)) n 0 by
    exact hgen _ (Nat.le_refl _)
  intro n
  induction n with
  | zero =>
    intro _
    rfl
  | succ m ih =>
    intro hm
    have hsplit := chargedChunkTree_split (size * 4 ^ (w - 1)) picksTree 0 m 1
    rw [hsplit, Nat.zero_add, ih (by omega)]
    have hdiv : m / 4 < size * 4 ^ (w - 1) := by omega
    have hmod : m % (size * 4 ^ (w - 1)) < size * 4 ^ (w - 1) := Nat.mod_lt m hwc
    have h1 : chargedChunkTree (size * 4 ^ (w - 1)) picksTree m 1 =
        if windowPick size w rank (m / 4) ≠ windowPick size w rank (m % (size * 4 ^ (w - 1))) + 1
        then 1 else 0 := by
      unfold chargedChunkTree chargedChunkTree.go
      dsimp only
      unfold chargedChunkTree.go
      rw [hpicks (m / 4) hdiv, hpicks (m % (size * 4 ^ (w - 1))) hmod]
    rw [h1]
    conv => rhs; unfold chargedCount.go
    dsimp only
    by_cases hne : windowPick size w rank (m / 4) ≠ windowPick size w rank (m % (size * 4 ^ (w - 1))) + 1
    · rw [if_pos hne, chargedCount_go_add size w rank (size * 4 ^ (w - 1)) m (0 + 1)]
      omega
    · rw [if_neg hne]
      omega

/-- Fast `O(n log n)` bijection checker using balanced binary trees `rankTree` and `invTree`. -/
def checkBijectionTrees (n : Nat) (rankTree invTree : BinTree) : Bool :=
  let rec go (i : Nat) : Bool :=
    match i with
    | 0 => true
    | m + 1 =>
      let r := rankTree.get m
      if r < n && invTree.get r == m then go m else false
  go n

private theorem checkBijectionTrees_go_sound (n : Nat) (rankTree invTree : BinTree) :
    ∀ k, checkBijectionTrees.go n rankTree invTree k = true →
      ∀ i, i < k → rankTree.get i < n ∧ invTree.get (rankTree.get i) = i := by
  intro k
  induction k with
  | zero => intro _ i hi; omega
  | succ m ih =>
    unfold checkBijectionTrees.go
    dsimp only
    intro h i hi
    split at h
    · rename_i hcond
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcond
      by_cases him : i = m
      · subst him; exact hcond
      · exact ih h i (by omega)
    · cases h

/-- Verify a binary tree `t` matches array `arr` on `[0, arr.size)` in one `O(n log n)` pass
(or directly construct `t = BinTree.ofFn d (fun i => arr.getD i 0) 0 1`!). -/
theorem isBijection_of_trees (d : Nat) (rank inv : Array Nat)
    (hsz : rank.size = 2 ^ d)
    (hchk : checkBijectionTrees (2 ^ d)
      (BinTree.ofFn d (fun i => rank.getD i 0) 0 1)
      (BinTree.ofFn d (fun i => inv.getD i 0) 0 1) = true) :
    IsBijection (2 ^ d) rank := by
  have hall := checkBijectionTrees_go_sound (2 ^ d) _ _ (2 ^ d) hchk
  refine ⟨hsz, ?_, ?_⟩
  · intro i hi
    have h := (hall i hi).1
    rwa [BinTree.get_ofFn_zero d _ i hi] at h
  · intro i j hi hj heq
    have hi' := hall i hi
    have hj' := hall j hj
    rw [BinTree.get_ofFn_zero d _ i hi] at hi'
    rw [BinTree.get_ofFn_zero d _ j hj] at hj'
    rw [BinTree.get_ofFn_zero d _ (rank.getD i 0) hi'.1] at hi'
    rw [BinTree.get_ofFn_zero d _ (rank.getD j 0) hj'.1] at hj'
    have h1 := hi'.2
    rw [heq] at h1
    rw [← h1, hj'.2]

/-! ### MSB-First `BinTree` (`O(n)` flattening + `O(log n)` kernel lookup) -/

/-- Height predicate for a complete binary tree of depth `d`. -/
def BinTree.HasDepth : Nat → BinTree → Prop
  | 0, .leaf _ => True
  | d + 1, .node l r => l.HasDepth d ∧ r.HasDepth d
  | _, _ => False

/-- Flatten a complete binary tree left-to-right into a list of length `2 ^ d`. -/
def BinTree.toList : BinTree → List Nat
  | .leaf v => [v]
  | .node l r => l.toList ++ r.toList

theorem BinTree.length_toList : ∀ {d : Nat} {t : BinTree}, t.HasDepth d → t.toList.length = 2 ^ d
  | 0, .leaf _, _ => rfl
  | d + 1, .node l r, ⟨hl, hr⟩ => by
    simp only [BinTree.toList, List.length_append, BinTree.length_toList hl, BinTree.length_toList hr]
    rw [Nat.pow_succ]; omega

/-- `O(d)` MSB-first lookup in a complete binary tree of depth `d`. -/
def BinTree.getMSB (d : Nat) (t : BinTree) (idx : Nat) : Nat :=
  match d, t with
  | 0, .leaf v => v
  | d' + 1, .node l r =>
    let half := 2 ^ d'
    if idx < half then l.getMSB d' idx else r.getMSB d' (idx - half)
  | _, _ => 0

private theorem array_toArray_getD_eq (xs : List Nat) (i : Nat) (hi : i < xs.length) :
    xs.toArray.getD i 0 = xs[i] := by
  simp [Array.getD, hi]

/-- Exact correspondence: `t.getMSB d idx = t.toList.toArray.getD idx 0` for all `idx < 2 ^ d`. -/
theorem BinTree.getMSB_eq_toArray_getD :
    ∀ {d : Nat} {t : BinTree}, t.HasDepth d → ∀ (idx : Nat), idx < 2 ^ d →
      t.getMSB d idx = t.toList.toArray.getD idx 0
  | 0, .leaf v, _, idx, hi => by
    have h0 : idx = 0 := by omega
    subst h0
    rfl
  | d' + 1, .node l r, ⟨hl, hr⟩, idx, hi => by
    unfold BinTree.getMSB
    dsimp only
    have hl_len : l.toList.length = 2 ^ d' := BinTree.length_toList hl
    have hr_len : r.toList.length = 2 ^ d' := BinTree.length_toList hr
    have hpow : 2 ^ (d' + 1) = 2 ^ d' + 2 ^ d' := by rw [Nat.pow_succ]; omega
    have h2 : idx < (l.toList ++ r.toList).length := by
      simp [List.length_append, hl_len, hr_len]; omega
    by_cases hlt : idx < 2 ^ d'
    · rw [if_pos hlt, BinTree.getMSB_eq_toArray_getD hl idx hlt]
      have h1 : idx < l.toList.length := by omega
      rw [array_toArray_getD_eq l.toList idx h1]
      change l.toList[idx] = (l.toList ++ r.toList).toArray.getD idx 0
      rw [array_toArray_getD_eq (l.toList ++ r.toList) idx h2, List.getElem_append_left h1]
    · rw [if_neg hlt, BinTree.getMSB_eq_toArray_getD hr (idx - 2 ^ d') (by omega)]
      have h1 : idx - 2 ^ d' < r.toList.length := by omega
      rw [array_toArray_getD_eq r.toList (idx - 2 ^ d') h1]
      change r.toList[idx - 2 ^ d'] = (l.toList ++ r.toList).toArray.getD idx 0
      rw [array_toArray_getD_eq (l.toList ++ r.toList) idx h2, List.getElem_append_right (by omega)]
      simp [hl_len]

/-- Fast MSB-tree bijection checker: checks `inv.getMSB d (rank.getMSB d i) = i` for all `i < 2 ^ d`. -/
def checkBijectionMSB (d : Nat) (rankTree invTree : BinTree) : Bool :=
  let n := 2 ^ d
  let rec go (i : Nat) : Bool :=
    match i with
    | 0 => true
    | m + 1 =>
      let r := rankTree.getMSB d m
      if r < n && invTree.getMSB d r == m then go m else false
  go n

private theorem checkBijectionMSB_go_sound (d : Nat) (rankTree invTree : BinTree) :
    ∀ k, checkBijectionMSB.go d rankTree invTree (2 ^ d) k = true →
      ∀ i, i < k → rankTree.getMSB d i < 2 ^ d ∧ invTree.getMSB d (rankTree.getMSB d i) = i := by
  intro k
  induction k with
  | zero => intro _ i hi; omega
  | succ m ih =>
    unfold checkBijectionMSB.go
    dsimp only
    intro h i hi
    split at h
    · rename_i hcond
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcond
      by_cases him : i = m
      · subst him; exact hcond
      · exact ih h i (by omega)
    · cases h

theorem isBijection_of_MSB (d : Nat) (rankTree invTree : BinTree)
    (hr : rankTree.HasDepth d)
    (hchk : checkBijectionMSB d rankTree invTree = true) :
    IsBijection (2 ^ d) rankTree.toList.toArray := by
  have hall := checkBijectionMSB_go_sound d rankTree invTree (2 ^ d) hchk
  refine ⟨by simp [BinTree.length_toList hr], ?_, ?_⟩
  · intro i hlt
    have h := (hall i hlt).1
    rwa [BinTree.getMSB_eq_toArray_getD hr i hlt] at h
  · intro i j hi_lt hj_lt heq
    have hi' := hall i hi_lt
    have hj' := hall j hj_lt
    rw [BinTree.getMSB_eq_toArray_getD hr i hi_lt] at hi'
    rw [BinTree.getMSB_eq_toArray_getD hr j hj_lt] at hj'
    have h1 := hi'.2
    rw [heq] at h1
    rw [← h1, hj'.2]

/-- Fast MSB-tree `windowPick`. -/
def windowPickMSB (dRank size w : Nat) (rankTree : BinTree) (win : Nat) : Nat :=
  let rec go (pos cur bestRank bestPos : Nat) : Nat :=
    match pos with
    | 0 => bestPos
    | p + 1 =>
      let cur' := cur / 4
      let cand := rankTree.getMSB dRank (cur' % size)
      if cand ≤ bestRank then go p cur' cand p
      else go p cur' bestRank bestPos
  go (w - 1) win (rankTree.getMSB dRank (win % size)) (w - 1)

private theorem windowPickMSB_go_eq (dRank : Nat) (rankTree : BinTree)
    (hr : rankTree.HasDepth dRank) :
    ∀ pos cur bestRank bestPos,
      windowPickMSB.go dRank (2 ^ dRank) rankTree pos cur bestRank bestPos =
      windowPick.go (2 ^ dRank) rankTree.toList.toArray pos cur bestRank bestPos := by
  intro pos
  have hpos : 0 < 2 ^ dRank := Nat.pow_pos (by decide : 0 < 2)
  induction pos with
  | zero => intro _ _ _; rfl
  | succ p ih =>
    intro cur bestRank bestPos
    unfold windowPickMSB.go windowPick.go
    dsimp only
    rw [BinTree.getMSB_eq_toArray_getD hr _ (Nat.mod_lt _ hpos)]
    by_cases hle : rankTree.toList.toArray.getD ((cur / 4) % 2 ^ dRank) 0 ≤ bestRank
    · rw [if_pos hle, if_pos hle]; exact ih _ _ _
    · rw [if_neg hle, if_neg hle]; exact ih _ _ _

theorem windowPickMSB_eq (dRank w : Nat) (rankTree : BinTree) (hr : rankTree.HasDepth dRank) (win : Nat) :
    windowPickMSB dRank (2 ^ dRank) w rankTree win = windowPick (2 ^ dRank) w rankTree.toList.toArray win := by
  have hpos : 0 < 2 ^ dRank := Nat.pow_pos (by decide : 0 < 2)
  unfold windowPickMSB windowPick
  rw [BinTree.getMSB_eq_toArray_getD hr _ (Nat.mod_lt _ hpos)]
  exact windowPickMSB_go_eq dRank rankTree hr (w - 1) win _ (w - 1)

/-- Fast MSB-tree precomputed picks tree builder (`dPicks = dRank + 2*(w-1)`). -/
def buildPicksMSB (dRank w : Nat) (rankTree : BinTree) : Nat → Nat → BinTree
  | 0, idx => .leaf (windowPickMSB dRank (2 ^ dRank) w rankTree idx)
  | d + 1, idx =>
    .node (buildPicksMSB dRank w rankTree d idx)
          (buildPicksMSB dRank w rankTree d (idx + 2 ^ d))

private theorem buildPicksMSB_spec (dRank w : Nat) (rankTree : BinTree) (hr : rankTree.HasDepth dRank) :
    ∀ d off,
      (buildPicksMSB dRank w rankTree d off).HasDepth d ∧
      ∀ j, j < 2 ^ d →
        (buildPicksMSB dRank w rankTree d off).getMSB d j =
        windowPick (2 ^ dRank) w rankTree.toList.toArray (off + j) := by
  intro d
  induction d with
  | zero =>
    intro off
    refine ⟨trivial, fun j hj => ?_⟩
    have hj0 : j = 0 := by omega
    subst hj0
    simp [buildPicksMSB, BinTree.getMSB, windowPickMSB_eq dRank w rankTree hr]
  | succ d' ih =>
    intro off
    have hL := ih off
    have hR := ih (off + 2 ^ d')
    refine ⟨⟨hL.1, hR.1⟩, fun j hj => ?_⟩
    unfold buildPicksMSB BinTree.getMSB
    dsimp only
    have hpow : 2 ^ (d' + 1) = 2 ^ d' + 2 ^ d' := by rw [Nat.pow_succ]; omega
    by_cases hlt : j < 2 ^ d'
    · rw [if_pos hlt]; exact hL.2 j hlt
    · rw [if_neg hlt, hR.2 (j - 2 ^ d') (by omega)]
      congr 1; omega

/-- Fast MSB-tree chunked charged-context counter. -/
def chargedChunkMSB (dPicks wCount : Nat) (picksTree : BinTree) (start len : Nat) : Nat :=
  let rec go (rem ctx acc : Nat) : Nat :=
    match rem with
    | 0 => acc
    | r + 1 =>
      let left := picksTree.getMSB dPicks (ctx / 4)
      let right := picksTree.getMSB dPicks (ctx % wCount) + 1
      go r (ctx + 1) (if left ≠ right then acc + 1 else acc)
  go len start 0

private theorem chargedChunkMSB_go_add (dPicks wCount : Nat) (picksTree : BinTree) :
    ∀ rem ctx acc, chargedChunkMSB.go dPicks wCount picksTree rem ctx acc =
      acc + chargedChunkMSB.go dPicks wCount picksTree rem ctx 0 := by
  intro rem
  induction rem with
  | zero => intro ctx acc; unfold chargedChunkMSB.go; omega
  | succ r ih =>
    intro ctx acc
    unfold chargedChunkMSB.go
    dsimp only
    by_cases hne : picksTree.getMSB dPicks (ctx / 4) ≠ picksTree.getMSB dPicks (ctx % wCount) + 1
    · rw [if_pos hne, if_pos hne, ih (ctx + 1) (acc + 1), ih (ctx + 1) (0 + 1)]; omega
    · rw [if_neg hne, if_neg hne, ih (ctx + 1) acc]

theorem chargedChunkMSB_split (dPicks wCount : Nat) (picksTree : BinTree) (start a b : Nat) :
    chargedChunkMSB dPicks wCount picksTree start (a + b) =
    chargedChunkMSB dPicks wCount picksTree start a +
    chargedChunkMSB dPicks wCount picksTree (start + a) b := by
  induction a generalizing start with
  | zero => simp [chargedChunkMSB, chargedChunkMSB.go]
  | succ a' ih =>
    have h1 : a' + 1 + b = (a' + b) + 1 := by omega
    have h2 : start + (a' + 1) = (start + 1) + a' := by omega
    unfold chargedChunkMSB
    rw [h1, h2]
    conv => lhs; unfold chargedChunkMSB.go
    conv => rhs; arg 1; unfold chargedChunkMSB.go
    dsimp only
    by_cases hne : picksTree.getMSB dPicks (start / 4) ≠ picksTree.getMSB dPicks (start % wCount) + 1
    · rw [if_pos hne,
          chargedChunkMSB_go_add dPicks wCount picksTree (a' + b) (start + 1) (0 + 1),
          chargedChunkMSB_go_add dPicks wCount picksTree a' (start + 1) (0 + 1)]
      have hih := ih (start + 1)
      unfold chargedChunkMSB at hih
      omega
    · rw [if_neg hne]
      have hih := ih (start + 1)
      unfold chargedChunkMSB at hih
      exact hih

/-- Exact kernel-verified bridge from `chargedChunkMSB` over `buildPicksMSB` to canonical `chargedCount`. -/
theorem chargedChunkMSB_eq_chargedCount (dRank dPicks w : Nat) (rankTree : BinTree)
    (hr : rankTree.HasDepth dRank)
    (hd : 2 ^ dPicks = 2 ^ dRank * 4 ^ (w - 1)) :
    chargedChunkMSB dPicks (2 ^ dRank * 4 ^ (w - 1))
      (buildPicksMSB dRank w rankTree dPicks 0) 0 (4 * (2 ^ dRank * 4 ^ (w - 1))) =
    chargedCount (2 ^ dRank) w rankTree.toList.toArray := by
  have hwc : 0 < 2 ^ dRank * 4 ^ (w - 1) :=
    Nat.mul_pos (Nat.pow_pos (by decide : 0 < 2)) (Nat.pow_pos (by decide : 0 < 4))
  have hspec := (buildPicksMSB_spec dRank w rankTree hr dPicks 0).2
  suffices hgen : ∀ n, n ≤ 4 * (2 ^ dRank * 4 ^ (w - 1)) →
      chargedChunkMSB dPicks (2 ^ dRank * 4 ^ (w - 1))
        (buildPicksMSB dRank w rankTree dPicks 0) 0 n =
      chargedCount.go (2 ^ dRank) w rankTree.toList.toArray (2 ^ dRank * 4 ^ (w - 1)) n 0 by
    exact hgen _ (Nat.le_refl _)
  intro n
  induction n with
  | zero => intro _; rfl
  | succ m ih =>
    intro hm
    have hsplit := chargedChunkMSB_split dPicks (2 ^ dRank * 4 ^ (w - 1))
      (buildPicksMSB dRank w rankTree dPicks 0) 0 m 1
    rw [hsplit, Nat.zero_add, ih (by omega)]
    have hdiv : m / 4 < 2 ^ dPicks := by omega
    have hmod : m % (2 ^ dRank * 4 ^ (w - 1)) < 2 ^ dPicks := by
      rw [hd]; exact Nat.mod_lt m hwc
    have h1 : chargedChunkMSB dPicks (2 ^ dRank * 4 ^ (w - 1))
        (buildPicksMSB dRank w rankTree dPicks 0) m 1 =
        if windowPick (2 ^ dRank) w rankTree.toList.toArray (m / 4) ≠
           windowPick (2 ^ dRank) w rankTree.toList.toArray (m % (2 ^ dRank * 4 ^ (w - 1))) + 1
        then 1 else 0 := by
      unfold chargedChunkMSB chargedChunkMSB.go
      dsimp only
      unfold chargedChunkMSB.go
      rw [hspec (m / 4) hdiv, hspec (m % (2 ^ dRank * 4 ^ (w - 1))) hmod, Nat.zero_add, Nat.zero_add]
    rw [h1]
    conv => rhs; unfold chargedCount.go
    dsimp only
    by_cases hne : windowPick (2 ^ dRank) w rankTree.toList.toArray (m / 4) ≠
        windowPick (2 ^ dRank) w rankTree.toList.toArray (m % (2 ^ dRank * 4 ^ (w - 1))) + 1
    · rw [if_pos hne, chargedCount_go_add (2 ^ dRank) w rankTree.toList.toArray (2 ^ dRank * 4 ^ (w - 1)) m (0 + 1)]
      omega
    · rw [if_neg hne]; omega

/-! ### Logarithmic-Depth Divide-and-Conquer Checkers (Stack Depth `≤ 14`, Zero `native_decide`) -/

/-- Logarithmic-depth (`O(log n)` stack!) bijection checker on `[off, off + 2 ^ k)`. -/
def checkBijectionPow2 (d : Nat) (rankTree invTree : BinTree) : Nat → Nat → Bool
  | 0, idx =>
    let r := rankTree.getMSB d idx
    r < 2 ^ d && invTree.getMSB d r == idx
  | k + 1, off =>
    checkBijectionPow2 d rankTree invTree k off &&
    checkBijectionPow2 d rankTree invTree k (off + 2 ^ k)

private theorem checkBijectionPow2_sound (d : Nat) (rankTree invTree : BinTree) :
    ∀ k off, checkBijectionPow2 d rankTree invTree k off = true →
      ∀ i, off ≤ i → i < off + 2 ^ k →
        rankTree.getMSB d i < 2 ^ d ∧ invTree.getMSB d (rankTree.getMSB d i) = i := by
  intro k
  induction k with
  | zero =>
    intro off h i h1 h2
    have hi : i = off := by omega
    subst hi
    unfold checkBijectionPow2 at h
    dsimp only at h
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    exact h
  | succ k' ih =>
    intro off h i h1 h2
    unfold checkBijectionPow2 at h
    simp only [Bool.and_eq_true] at h
    have hpow : 2 ^ (k' + 1) = 2 ^ k' + 2 ^ k' := by rw [Nat.pow_succ]; omega
    by_cases hlt : i < off + 2 ^ k'
    · exact ih off h.1 i h1 hlt
    · exact ih (off + 2 ^ k') h.2 i (by omega) (by omega)

theorem isBijection_of_pow2 (d : Nat) (rankTree invTree : BinTree)
    (hr : rankTree.HasDepth d)
    (hchk : checkBijectionPow2 d rankTree invTree d 0 = true) :
    IsBijection (2 ^ d) rankTree.toList.toArray := by
  have hall := checkBijectionPow2_sound d rankTree invTree d 0 hchk
  refine ⟨by simp [BinTree.length_toList hr], ?_, ?_⟩
  · intro i hi
    have h := (hall i (Nat.zero_le _) (by omega)).1
    rwa [BinTree.getMSB_eq_toArray_getD hr i hi] at h
  · intro i j hi hj heq
    have hi' := hall i (Nat.zero_le _) (by omega)
    have hj' := hall j (Nat.zero_le _) (by omega)
    rw [BinTree.getMSB_eq_toArray_getD hr i hi] at hi'
    rw [BinTree.getMSB_eq_toArray_getD hr j hj] at hj'
    have h1 := hi'.2
    rw [heq] at h1
    rw [← h1, hj'.2]

/-- Logarithmic-depth (`O(log n)` stack!) charged-context counter over `[start, start + 2 ^ d)`. -/
def chargedPow2 (dPicks wCount : Nat) (picksTree : BinTree) : Nat → Nat → Nat
  | 0, ctx =>
    if picksTree.getMSB dPicks (ctx / 4) ≠ picksTree.getMSB dPicks (ctx % wCount) + 1 then 1 else 0
  | d + 1, start =>
    chargedPow2 dPicks wCount picksTree d start +
    chargedPow2 dPicks wCount picksTree d (start + 2 ^ d)

theorem chargedPow2_eq_chunk (dPicks wCount : Nat) (picksTree : BinTree) :
    ∀ d start, chargedPow2 dPicks wCount picksTree d start =
      chargedChunkMSB dPicks wCount picksTree start (2 ^ d) := by
  intro d
  induction d with
  | zero =>
    intro start
    unfold chargedPow2 chargedChunkMSB chargedChunkMSB.go
    dsimp only
    unfold chargedChunkMSB.go
    rfl
  | succ d' ih =>
    intro start
    unfold chargedPow2
    rw [ih start, ih (start + 2 ^ d')]
    have hpow : 2 ^ (d' + 1) = 2 ^ d' + 2 ^ d' := by rw [Nat.pow_succ]; omega
    rw [hpow, chargedChunkMSB_split]

/-- Direct logarithmic-depth bridge from `chargedPow2` to canonical `chargedCount`. -/
theorem chargedPow2_eq_chargedCount (dRank dPicks dTot w : Nat) (rankTree : BinTree)
    (hr : rankTree.HasDepth dRank)
    (hd : 2 ^ dPicks = 2 ^ dRank * 4 ^ (w - 1))
    (htot : 2 ^ dTot = 4 * (2 ^ dRank * 4 ^ (w - 1))) :
    chargedPow2 dPicks (2 ^ dRank * 4 ^ (w - 1))
      (buildPicksMSB dRank w rankTree dPicks 0) dTot 0 =
    chargedCount (2 ^ dRank) w rankTree.toList.toArray := by
  rw [chargedPow2_eq_chunk, htot]
  exact chargedChunkMSB_eq_chargedCount dRank dPicks w rankTree hr hd

/-- Logarithmic-depth verifier checking a pre-materialized `picksTree` equals `windowPickMSB`
on `[off, off + 2 ^ k)`. Avoids recomputing `windowPickMSB` across overlapping contexts! -/
def checkPicksPow2 (dRank dPicks w : Nat) (rankTree picksTree : BinTree) : Nat → Nat → Bool
  | 0, j => picksTree.getMSB dPicks j == windowPickMSB dRank (2 ^ dRank) w rankTree j
  | k + 1, off =>
    checkPicksPow2 dRank dPicks w rankTree picksTree k off &&
    checkPicksPow2 dRank dPicks w rankTree picksTree k (off + 2 ^ k)

private theorem checkPicksPow2_sound (dRank dPicks w : Nat) (rankTree picksTree : BinTree)
    (hr : rankTree.HasDepth dRank) :
    ∀ k off, checkPicksPow2 dRank dPicks w rankTree picksTree k off = true →
      ∀ j, off ≤ j → j < off + 2 ^ k →
        picksTree.getMSB dPicks j = windowPick (2 ^ dRank) w rankTree.toList.toArray j := by
  intro k
  induction k with
  | zero =>
    intro off h j h1 h2
    have hj : j = off := by omega
    subst hj
    unfold checkPicksPow2 at h
    simp only [beq_iff_eq] at h
    rw [h, windowPickMSB_eq dRank w rankTree hr]
  | succ k' ih =>
    intro off h j h1 h2
    unfold checkPicksPow2 at h
    simp only [Bool.and_eq_true] at h
    have hpow : 2 ^ (k' + 1) = 2 ^ k' + 2 ^ k' := by rw [Nat.pow_succ]; omega
    by_cases hlt : j < off + 2 ^ k'
    · exact ih off h.1 j h1 hlt
    · exact ih (off + 2 ^ k') h.2 j (by omega) (by omega)

/-- Exact bridge from a pre-materialized `picksTree` (checked once by `checkPicksPow2`) to
canonical `chargedCount`! -/
theorem chargedPow2_of_picksTree (dRank dPicks dTot w : Nat) (rankTree picksTree : BinTree)
    (hr : rankTree.HasDepth dRank)
    (hd : 2 ^ dPicks = 2 ^ dRank * 4 ^ (w - 1))
    (htot : 2 ^ dTot = 4 * (2 ^ dRank * 4 ^ (w - 1)))
    (hchk : checkPicksPow2 dRank dPicks w rankTree picksTree dPicks 0 = true) :
    chargedPow2 dPicks (2 ^ dRank * 4 ^ (w - 1)) picksTree dTot 0 =
    chargedCount (2 ^ dRank) w rankTree.toList.toArray := by
  rw [chargedPow2_eq_chunk, htot]
  have hwc : 0 < 2 ^ dRank * 4 ^ (w - 1) :=
    Nat.mul_pos (Nat.pow_pos (by decide : 0 < 2)) (Nat.pow_pos (by decide : 0 < 4))
  have hpicks := checkPicksPow2_sound dRank dPicks w rankTree picksTree hr dPicks 0 hchk
  suffices hgen : ∀ n, n ≤ 4 * (2 ^ dRank * 4 ^ (w - 1)) →
      chargedChunkMSB dPicks (2 ^ dRank * 4 ^ (w - 1)) picksTree 0 n =
      chargedCount.go (2 ^ dRank) w rankTree.toList.toArray (2 ^ dRank * 4 ^ (w - 1)) n 0 by
    exact hgen _ (Nat.le_refl _)
  intro n
  induction n with
  | zero => intro _; rfl
  | succ m ih =>
    intro hm
    have hsplit := chargedChunkMSB_split dPicks (2 ^ dRank * 4 ^ (w - 1)) picksTree 0 m 1
    rw [hsplit, Nat.zero_add, ih (by omega)]
    have hdiv : m / 4 < 2 ^ dPicks := by omega
    have hmod : m % (2 ^ dRank * 4 ^ (w - 1)) < 2 ^ dPicks := by
      rw [hd]; exact Nat.mod_lt m hwc
    have h1 : chargedChunkMSB dPicks (2 ^ dRank * 4 ^ (w - 1)) picksTree m 1 =
        if windowPick (2 ^ dRank) w rankTree.toList.toArray (m / 4) ≠
           windowPick (2 ^ dRank) w rankTree.toList.toArray (m % (2 ^ dRank * 4 ^ (w - 1))) + 1
        then 1 else 0 := by
      unfold chargedChunkMSB chargedChunkMSB.go
      dsimp only
      unfold chargedChunkMSB.go
      rw [hpicks (m / 4) (Nat.zero_le _) (by omega),
          hpicks (m % (2 ^ dRank * 4 ^ (w - 1))) (Nat.zero_le _) (by omega)]
    rw [h1]
    conv => rhs; unfold chargedCount.go
    dsimp only
    by_cases hne : windowPick (2 ^ dRank) w rankTree.toList.toArray (m / 4) ≠
        windowPick (2 ^ dRank) w rankTree.toList.toArray (m % (2 ^ dRank * 4 ^ (w - 1))) + 1
    · rw [if_pos hne, chargedCount_go_add (2 ^ dRank) w rankTree.toList.toArray (2 ^ dRank * 4 ^ (w - 1)) m (0 + 1)]
      omega
    · rw [if_neg hne]; omega

end DnaMinimizerCerts
