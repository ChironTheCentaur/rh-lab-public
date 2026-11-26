import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Combinatorics.Enumerative.Catalan.Basic
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.IntervalCases

/-!
# Raney's cycle lemma and the Catalan numbers

* `GraphClassics.CycleLemma.existsUnique_good` (Raney 1960; the cycle lemma of Dvoretzky and
  Motzkin 1947): if integers `a 0, …, a (n − 1)` add up to `1`, exactly one of their `n` cyclic
  rotations has all its nonempty prefix sums positive;
* `GraphClassics.CycleLemma.card_good_mul` and `GraphClassics.CycleLemma.card_good_eq_catalan`:
  the cycle-lemma count of the Catalan numbers. Among the `±1` sequences of length `2n + 1` with sum
  `1`, those with all nonempty prefix sums positive number `C(2n + 1, n) / (2n + 1)`, which is the
  Catalan number `catalan n` of Mathlib.

## Proof

Extend `a` periodically and let `S t = a 0 + ⋯ + a (t − 1)`, so `S (t + n) = S t + 1`. Rotation `r`
is good when `S m > S r` for `r < m ≤ r + n`. The last index `r < n` at which `S` takes its least
value on `[0, n)` is good: later indices below `n` give larger values, and an index `m ≥ n` gives
`S m = S (m − n) + 1 > S r`. Two good rotations `r₁ < r₂` would give `S r₂ > S r₁` and
`S r₁ + 1 = S (r₁ + n) > S r₂`, which no integers satisfy.

For the count, every sequence of sum `1` is the rotation by a unique `r < 2n + 1` of a unique
sequence with positive prefixes, so the `C(2n + 1, n + 1)` sequences of sum `1` are `2n + 1` times as
many as the good ones.
-/

namespace GraphClassics.CycleLemma

open Finset

/-- Rotation `r` of `a` is good: every nonempty prefix of `a r, a (r + 1), …, a (r + n − 1)` has
positive sum. -/
def Good (a : ℕ → ℤ) (n r : ℕ) : Prop := ∀ t, 1 ≤ t → t ≤ n → 0 < ∑ i ∈ range t, a (r + i)

variable {a : ℕ → ℤ} {n : ℕ}

theorem psum_add_period (ha : ∀ i, a (i + n) = a i) (hs : ∑ i ∈ range n, a i = 1) (t : ℕ) :
    ∑ i ∈ range (t + n), a i = ∑ i ∈ range t, a i + 1 := by
  induction t with
  | zero => simpa using hs
  | succ t ih =>
    rw [show t + 1 + n = (t + n) + 1 by omega, sum_range_succ, sum_range_succ, ih, ha]
    ring

theorem sum_rot (r t : ℕ) :
    ∑ i ∈ range t, a (r + i) = ∑ i ∈ range (r + t), a i - ∑ i ∈ range r, a i := by
  rw [sum_range_add]
  ring

/-- Some rotation is good. -/
theorem exists_good (ha : ∀ i, a (i + n) = a i) (hs : ∑ i ∈ range n, a i = 1) :
    ∃ r < n, Good a n r := by
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h
      simp at hs
    · exact h
  set S : ℕ → ℤ := fun t => ∑ i ∈ range t, a i with hS
  obtain ⟨m0, hm0, hmin⟩ := exists_min_image (range n) S ⟨0, mem_range.mpr hn⟩
  set F := (range n).filter (fun i => S i = S m0) with hFdef
  have hF : F.Nonempty := ⟨m0, mem_filter.mpr ⟨hm0, rfl⟩⟩
  have hrF : F.max' hF ∈ F := max'_mem F hF
  set r := F.max' hF with hr
  rw [hFdef, mem_filter, mem_range] at hrF
  refine ⟨r, hrF.1, fun t ht1 htn => ?_⟩
  rw [sum_rot]
  change 0 < S (r + t) - S r
  by_cases hm : r + t < n
  · have h1 := hmin (r + t) (mem_range.mpr hm)
    have h2 : S (r + t) ≠ S m0 := fun h => by
      have := le_max' F (r + t) (mem_filter.mpr ⟨mem_range.mpr hm, h⟩)
      omega
    have h3 := hrF.2
    have h4 : S m0 < S (r + t) := lt_of_le_of_ne h1 (Ne.symm h2)
    omega
  · have h1 := hmin (r + t - n) (mem_range.mpr (by omega))
    have h3 := psum_add_period ha hs (r + t - n)
    rw [show r + t - n + n = r + t by omega] at h3
    change S (r + t) = S (r + t - n) + 1 at h3
    have h4 := hrF.2
    omega

/-- At most one rotation is good. -/
theorem good_unique (ha : ∀ i, a (i + n) = a i) (hs : ∑ i ∈ range n, a i = 1) {r₁ r₂ : ℕ}
    (h₁ : Good a n r₁) (h₂ : Good a n r₂) (hr₁ : r₁ < n) (hr₂ : r₂ < n) : r₁ = r₂ := by
  wlog hlt : r₁ < r₂ generalizing r₁ r₂
  · rcases lt_trichotomy r₁ r₂ with h | h | h
    · exact absurd h hlt
    · exact h
    · exact (this h₂ h₁ hr₂ hr₁ h).symm
  exfalso
  have e1 := h₁ (r₂ - r₁) (by omega) (by omega)
  have e2 := h₂ (r₁ + n - r₂) (by omega) (by omega)
  rw [sum_rot] at e1 e2
  rw [show r₁ + (r₂ - r₁) = r₂ by omega] at e1
  rw [show r₂ + (r₁ + n - r₂) = r₁ + n by omega, psum_add_period ha hs] at e2
  omega

/-- **Raney's cycle lemma**: if `a` has period `n` and `a 0 + ⋯ + a (n − 1) = 1`, exactly one
rotation `r < n` has all nonempty prefix sums positive. -/
theorem existsUnique_good (ha : ∀ i, a (i + n) = a i) (hs : ∑ i ∈ range n, a i = 1) :
    ∃! r, r < n ∧ Good a n r := by
  obtain ⟨r, hr, hg⟩ := exists_good ha hs
  exact ⟨r, ⟨hr, hg⟩, fun r' ⟨hr', hg'⟩ => good_unique ha hs hg' hg hr' hr⟩

/-! ### The Catalan count -/

section Count

variable {N : ℕ} (hN : 0 < N)

/-- The `±1` sequence of a word `w`, extended periodically. -/
def ext (w : Fin N → Bool) (i : ℕ) : ℤ := if w ⟨i % N, Nat.mod_lt _ hN⟩ then 1 else -1

/-- Rotation of a word by `r`. -/
def rot (r : ℕ) (w : Fin N → Bool) : Fin N → Bool := fun i => w ⟨(i.val + r) % N, Nat.mod_lt _ hN⟩

theorem ext_add_period (w : Fin N → Bool) (i : ℕ) : ext hN w (i + N) = ext hN w i := by
  simp [ext, Nat.add_mod_right]

theorem ext_rot (r : ℕ) (w : Fin N → Bool) (i : ℕ) :
    ext hN (rot hN r w) i = ext hN w (i + r) := by
  simp [ext, rot, Nat.mod_add_mod]

theorem rot_rot (r s : ℕ) (w : Fin N → Bool) : rot hN s (rot hN r w) = rot hN (r + s) w := by
  funext i
  simp only [rot]
  congr 2
  rw [Nat.mod_add_mod, add_assoc, add_comm s r]

theorem rot_period (w : Fin N → Bool) : rot hN N w = w := by
  funext i
  simp only [rot, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]

theorem sum_shift (f : ℕ → ℤ) (hf : ∀ i, f (i + N) = f i) (r : ℕ) :
    ∑ i ∈ range N, f (i + r) = ∑ i ∈ range N, f i := by
  induction r with
  | zero => simp
  | succ r ih =>
    have h1 : ∑ i ∈ range (N + 1), f (i + r) = ∑ i ∈ range N, f (i + r) + f (N + r) :=
      sum_range_succ (fun i => f (i + r)) N
    have h2 : ∑ i ∈ range (N + 1), f (i + r) = ∑ i ∈ range N, f (i + 1 + r) + f (0 + r) :=
      sum_range_succ' (fun i => f (i + r)) N
    have h3 : f (N + r) = f (0 + r) := by rw [add_comm N r, hf, zero_add]
    have : ∑ i ∈ range N, f (i + (r + 1)) = ∑ i ∈ range N, f (i + 1 + r) :=
      sum_congr rfl fun i _ => by rw [show i + (r + 1) = i + 1 + r by omega]
    rw [this]
    linarith

theorem sum_ext_rot (r : ℕ) (w : Fin N → Bool) :
    ∑ i ∈ range N, ext hN (rot hN r w) i = ∑ i ∈ range N, ext hN w i := by
  simp_rw [ext_rot]
  exact sum_shift (ext hN w) (ext_add_period hN w) r

theorem good_rot_iff (r : ℕ) (w : Fin N → Bool) :
    Good (ext hN (rot hN r w)) N 0 ↔ Good (ext hN w) N r := by
  simp only [Good, ext_rot, zero_add, add_comm r]

open Classical in
/-- Words of sum `1`. -/
noncomputable def sumOne : Finset (Fin N → Bool) := univ.filter fun w => ∑ i ∈ range N, ext hN w i = 1

open Classical in
/-- Words of sum `1` whose nonempty prefixes all have positive sum. -/
noncomputable def goodWords : Finset (Fin N → Bool) := (sumOne hN).filter fun w => Good (ext hN w) N 0

/-- Every word of sum `1` is a rotation of exactly `N` good-word-and-shift pairs: `#sumOne = N · #good`. -/
theorem card_sumOne_eq : #(sumOne hN) = #(goodWords hN) * N := by
  classical
  have hex : ∀ w ∈ sumOne hN, ∃! r, r < N ∧ Good (ext hN w) N r := fun w hw =>
    existsUnique_good (ext_add_period hN w) (mem_filter.mp hw).2
  let ρ : (w : Fin N → Bool) → w ∈ sumOne hN → ℕ := fun w hw => (hex w hw).exists.choose
  have hρ : ∀ w hw, ρ w hw < N ∧ Good (ext hN w) N (ρ w hw) := fun w hw =>
    (hex w hw).exists.choose_spec
  trans #(goodWords hN ×ˢ range N)
  swap
  · rw [card_product, card_range]
  refine card_bij' (fun w hw => (rot hN (ρ w hw) w, ρ w hw))
    (fun p _ => rot hN (N - p.2) p.1) ?_ ?_ ?_ ?_
  · intro w hw
    rw [mem_product, goodWords, mem_filter, sumOne, mem_filter, mem_range]
    refine ⟨⟨⟨mem_univ _, ?_⟩, (good_rot_iff hN _ w).mpr (hρ w hw).2⟩, (hρ w hw).1⟩
    rw [sum_ext_rot]
    exact (mem_filter.mp hw).2
  · intro p hp
    rw [mem_product, goodWords, mem_filter, sumOne, mem_filter] at hp
    rw [sumOne, mem_filter]
    refine ⟨mem_univ _, ?_⟩
    rw [sum_ext_rot]
    exact hp.1.1.2
  · intro w hw
    simp only
    rw [rot_rot, Nat.add_sub_of_le (hρ w hw).1.le, rot_period]
  · intro p hp
    rw [mem_product, goodWords, mem_filter, mem_range] at hp
    have hw' : rot hN (N - p.2) p.1 ∈ sumOne hN := by
      rw [sumOne, mem_filter]
      refine ⟨mem_univ _, ?_⟩
      rw [sum_ext_rot]
      exact (mem_filter.mp hp.1.1).2
    have hg : Good (ext hN (rot hN (N - p.2) p.1)) N p.2 := by
      rw [← good_rot_iff, rot_rot, Nat.sub_add_cancel hp.2.le, rot_period]
      exact hp.1.2
    have hr : ρ _ hw' = p.2 := (hex _ hw').unique (hρ _ hw') ⟨hp.2, hg⟩
    rw [hr, rot_rot, Nat.sub_add_cancel hp.2.le, rot_period]

/-- The sum of a word's `±1` sequence over one period. -/
theorem sum_ext_eq (w : Fin N → Bool) :
    ∑ i ∈ range N, ext hN w i = 2 * (#(univ.filter fun j => w j = true) : ℤ) - N := by
  rw [← Fin.sum_univ_eq_sum_range (fun i => ext hN w i)]
  have : ∀ j : Fin N, ext hN w j = 2 * (if w j = true then 1 else 0) - 1 := by
    intro j
    simp only [ext, Nat.mod_eq_of_lt j.isLt]
    cases w j <;> simp
  simp_rw [this]
  rw [sum_sub_distrib, ← mul_sum, sum_boole]
  simp

end Count

theorem two_mul_add_one_pos (n : ℕ) : 0 < 2 * n + 1 := by omega

/-- The sequences of length `2n + 1` with sum `1` number `C(2n + 1, n)`. -/
theorem card_sumOne (n : ℕ) : #(sumOne (two_mul_add_one_pos n)) = (2 * n + 1).choose n := by
  classical
  have h : sumOne (two_mul_add_one_pos n) =
      univ.filter fun w : Fin (2 * n + 1) → Bool => #(univ.filter fun j => w j = true) = n + 1 := by
    ext w
    simp only [sumOne, mem_filter, mem_univ, true_and, sum_ext_eq]
    push_cast
    constructor <;> intro h <;> omega
  rw [h, ← Nat.choose_symm_half]
  trans #(powersetCard (n + 1) (univ : Finset (Fin (2 * n + 1))))
  swap
  · rw [card_powersetCard, card_univ, Fintype.card_fin]
  refine card_bij' (fun w _ => univ.filter fun j => w j = true) (fun s _ => fun j => decide (j ∈ s))
    ?_ ?_ ?_ ?_
  · intro w hw
    rw [mem_filter] at hw
    exact mem_powersetCard.mpr ⟨subset_univ _, hw.2⟩
  · intro s hs
    rw [mem_powersetCard] at hs
    rw [mem_filter]
    refine ⟨mem_univ _, ?_⟩
    rw [← hs.2]
    congr 1
    ext j
    simp
  · intro w _
    funext j
    simp
  · intro s _
    ext j
    simp

/-- **The cycle-lemma count of the Catalan numbers**: among the `±1` sequences of length `2n + 1`,
those with sum `1` and all nonempty prefix sums positive, times `2n + 1`, give `C(2n + 1, n)`. -/
theorem card_good_mul (n : ℕ) :
    #(goodWords (two_mul_add_one_pos n)) * (2 * n + 1) = (2 * n + 1).choose n := by
  rw [← card_sumOne, card_sumOne_eq]

/-- The good sequences of length `2n + 1` number Mathlib's `catalan n`. -/
theorem card_good_eq_catalan (n : ℕ) : #(goodWords (two_mul_add_one_pos n)) = catalan n := by
  have h1 := card_good_mul n
  have h2 := succ_mul_catalan_eq_centralBinom n
  have h3 := Nat.add_one_mul_choose_eq (2 * n) n
  rw [Nat.centralBinom_eq_two_mul_choose] at h2
  rw [Nat.choose_symm_half] at h3
  set G := #(goodWords (two_mul_add_one_pos n))
  have h4 : (2 * n + 1) * ((n + 1) * G) = (2 * n + 1) * ((n + 1) * catalan n) := by
    calc (2 * n + 1) * ((n + 1) * G) = (n + 1) * (G * (2 * n + 1)) := by ring
      _ = (n + 1) * (2 * n + 1).choose n := by rw [h1]
      _ = (2 * n + 1) * (2 * n).choose n := by rw [h3]; ring
      _ = (2 * n + 1) * ((n + 1) * catalan n) := by rw [h2]
  have h5 := Nat.eq_of_mul_eq_mul_left (two_mul_add_one_pos n) h4
  exact Nat.eq_of_mul_eq_mul_left (Nat.succ_pos n) h5

/-- Control: the five good sequences of length 7 (`catalan 3 = 5`). -/
theorem card_good_three : #(goodWords (two_mul_add_one_pos 3)) = 5 := by
  rw [card_good_eq_catalan, catalan_three]

/-- Control: for `(1, 1, −1)`, only the rotation starting at index `0` is good (`2` and `1` are
not). -/
theorem good_example :
    Good (fun i => ![(1 : ℤ), 1, -1] ⟨i % 3, Nat.mod_lt _ (by norm_num)⟩) 3 0 ∧
      ¬ Good (fun i => ![(1 : ℤ), 1, -1] ⟨i % 3, Nat.mod_lt _ (by norm_num)⟩) 3 2 := by
  refine ⟨?_, ?_⟩
  · intro t h1 h3
    interval_cases t <;> simp [Finset.sum_range_succ]
  · intro h
    have := h 1 le_rfl (by norm_num)
    simp at this

end GraphClassics.CycleLemma
