import Mathlib.Combinatorics.SetFamily.LYM
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Linarith

/-!
# The Littlewood–Offord problem (Erdős's bound)

For elements `a_i` of a linearly ordered field (such as `ℝ` or `ℚ`) with `|a_i| ≥ 1` (`i` in a set
of size `n`), at most `C(n, ⌊n/2⌋)` of the `2 ^ n` signed sums `∑ ±a_i` lie in any open interval
of length `2` (Erdős 1945, sharpening Littlewood and Offord 1943):
`GraphClassics.LittlewoodOfford.card_signedSum_mem_Ioo_le`. A choice of signs is the set `s` of
indices taking `+`.

## Proof

Flipping the signs of the negative `a_i` turns the sums into
`w(t) = ∑_{i ∈ t} |a_i| - ∑_{i ∉ t} |a_i|` for `t = s ∆ {i | a_i < 0}`, a bijection on sign
choices. If `t ⊂ t'` then `w(t') - w(t) = 2 ∑_{i ∈ t' \ t} |a_i| ≥ 2`, so the `t` with `w(t)` in
the interval form an antichain, and Sperner's theorem (Mathlib's `IsAntichain.sperner`) bounds
them.
-/

open Finset

namespace GraphClassics.LittlewoodOfford

variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K] [LinearOrder K]
  [IsStrictOrderedRing K]

/-- The signed sum with `+` on `s` and `-` off it. -/
def signedSum (a : ι → K) (s : Finset ι) : K := ∑ i, if i ∈ s then a i else -a i

lemma signedSum_symmDiff (a : ι → K) (s : Finset ι) :
    signedSum a s = signedSum (fun i => |a i|) (symmDiff s (univ.filter fun i => a i < 0)) := by
  unfold signedSum
  refine sum_congr rfl fun i _ => ?_
  simp only [mem_symmDiff, mem_filter, mem_univ, true_and]
  by_cases hi : a i < 0
  · rw [abs_of_neg hi]
    by_cases hs : i ∈ s <;> simp [hs, hi]
  · rw [abs_of_nonneg (not_lt.1 hi)]
    by_cases hs : i ∈ s <;> simp [hs, hi]

lemma two_le_sub (a : ι → K) (ha : ∀ i, 1 ≤ |a i|) {t t' : Finset ι} (h : t ⊆ t')
    (hne : t ≠ t') : 2 ≤ signedSum (fun i => |a i|) t' - signedSum (fun i => |a i|) t := by
  obtain ⟨j, hj', hj⟩ : ∃ j ∈ t', j ∉ t := by
    by_contra! hall
    exact hne (Subset.antisymm h hall)
  unfold signedSum
  rw [← sum_sub_distrib]
  have hterm : ∀ i ∈ univ, 0 ≤ (if i ∈ t' then |a i| else -|a i|) -
      (if i ∈ t then |a i| else -|a i|) := by
    intro i _
    have := abs_nonneg (a i)
    by_cases hit : i ∈ t
    · simp [hit, h hit]
    · by_cases hit' : i ∈ t' <;> simp [hit, hit']
  refine le_trans ?_ (single_le_sum hterm (mem_univ j))
  simp only [hj', ↓reduceIte, hj]
  linarith [ha j]

/-- **Erdős's Littlewood–Offord bound.** If `|a_i| ≥ 1` for all `i`, at most `C(n, ⌊n/2⌋)` of the
signed sums `∑ ±a_i` lie in any open interval of length `2`. -/
theorem card_signedSum_mem_Ioo_le (a : ι → K) (ha : ∀ i, 1 ≤ |a i|) (x : K) :
    #(univ.filter fun s : Finset ι => signedSum a s ∈ Set.Ioo x (x + 2)) ≤
      (Fintype.card ι).choose (Fintype.card ι / 2) := by
  set P := univ.filter fun i => a i < 0
  set 𝒜 := univ.filter fun t : Finset ι => signedSum (fun i => |a i|) t ∈ Set.Ioo x (x + 2)
  have hcard : #(univ.filter fun s : Finset ι => signedSum a s ∈ Set.Ioo x (x + 2)) = #𝒜 := by
    refine card_nbij' (fun s => symmDiff s P) (fun t => symmDiff t P) ?_ ?_ ?_ ?_
    · intro s hs
      simp only [mem_coe, mem_filter, mem_univ, true_and, 𝒜] at hs ⊢
      rwa [← signedSum_symmDiff]
    · intro t ht
      simp only [mem_coe, mem_filter, mem_univ, true_and, 𝒜] at ht ⊢
      rwa [signedSum_symmDiff, symmDiff_assoc, symmDiff_self, symmDiff_bot]
    · intro s _
      simp only [symmDiff_assoc, symmDiff_self, symmDiff_bot]
    · intro t _
      simp only [symmDiff_assoc, symmDiff_self, symmDiff_bot]
  rw [hcard]
  refine IsAntichain.sperner fun t ht t' ht' hne hsub => ?_
  simp only [mem_coe, mem_filter, mem_univ, true_and, Set.mem_Ioo, 𝒜] at ht ht'
  have := two_le_sub a ha hsub hne
  linarith [ht.1, ht'.2]

end GraphClassics.LittlewoodOfford
