import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fisher's inequality (non-uniform form)

If nonempty subsets of an `n`-element set pairwise meet in exactly `λ ≥ 1` elements, there are at
most `n` of them (Fisher 1940 for block designs; this general form is due to Majumdar 1953 and
Isbell 1959): `card_le_of_card_inter_eq`.

## Proof

With two or more sets, every set has at least `λ` elements and at most one has exactly `λ`. The
indicator vectors in `ℚⁿ` are linearly independent: if `∑ cᵢ χᵢ = 0` then
`0 = |∑ cᵢ χᵢ|² = λ (∑ cᵢ)² + ∑ cᵢ² (|Aᵢ| - λ)`, a sum of non-negative terms, which forces every
`cᵢ = 0`.
-/

open Finset

/-- **Fisher's inequality** (non-uniform, Majumdar–Isbell): nonempty sets pairwise meeting in
exactly `λ ≥ 1` elements number at most `n`. -/
theorem card_le_of_card_inter_eq {α : Type*} [Fintype α] [DecidableEq α]
    (F : Finset (Finset α)) (l : ℕ) (hl : 1 ≤ l) (hne : ∀ A ∈ F, A.Nonempty)
    (hF : ∀ A ∈ F, ∀ B ∈ F, A ≠ B → #(A ∩ B) = l) :
    #F ≤ Fintype.card α := by
  rcases Nat.lt_or_ge (#F) 2 with hF1 | hF2
  · rcases Nat.lt_or_ge (#F) 1 with hF0 | hF1'
    · omega
    · obtain ⟨A, hA⟩ := card_pos.1 hF1'
      obtain ⟨a, -⟩ := hne A hA
      have : 0 < Fintype.card α := Fintype.card_pos_iff.2 ⟨a⟩
      omega
  -- every set has at least `l` elements, and at most one has exactly `l`
  have hge : ∀ A ∈ F, l ≤ #A := by
    intro A hA
    obtain ⟨B, hB, hBA⟩ := exists_mem_ne hF2 A
    rw [← hF A hA B hB (Ne.symm hBA)]
    exact card_le_card inter_subset_left
  have huniq : ∀ A ∈ F, ∀ B ∈ F, #A = l → #B = l → A = B := by
    intro A hA B hB hAl hBl
    by_contra hAB
    have h := hF A hA B hB hAB
    have h1 : A ∩ B = A := eq_of_subset_of_card_le inter_subset_left (by omega)
    have h2 : A ∩ B = B := eq_of_subset_of_card_le inter_subset_right (by omega)
    exact hAB (h1.symm.trans h2)
  let χ : Finset α → α → ℚ := fun A a => if a ∈ A then 1 else 0
  have hdot : ∀ A B : Finset α, ∑ a, χ A a * χ B a = (#(A ∩ B) : ℚ) := by
    intro A B
    simp only [χ, mul_ite, mul_one, mul_zero, ← ite_and]
    rw [Finset.sum_boole]
    congr 2
    ext a
    simp [and_comm]
  -- `|A ∩ B| = l + [A = B] (|A| - l)` on `F`
  let d : Finset α → ℚ := fun A => (#A : ℚ) - l
  have hinter : ∀ A ∈ F, ∀ B ∈ F,
      (#(A ∩ B) : ℚ) = l + if A = B then d A else 0 := by
    intro A hA B hB
    by_cases hAB : A = B
    · subst hAB; simp [d]
    · simp [hAB, hF A hA B hB hAB]
  have hli : LinearIndependent ℚ (fun A : F => χ A.1) := by
    rw [linearIndependent_iff']
    intro s g hsum i hi
    have h0 : ∑ a, (∑ j ∈ s, g j • χ j.1) a * (∑ k ∈ s, g k • χ k.1) a = 0 := by
      rw [hsum]
      simp
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul,
      Finset.mul_sum] at h0
    -- reorder to `∑ j ∑ k g j g k ⟨χ j, χ k⟩`
    have h1' : ∑ k ∈ s, ∑ j ∈ s, g j * g k * (#(j.1 ∩ k.1) : ℚ) = 0 := by
      rw [← h0, Finset.sum_comm (s := (univ : Finset α))]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_comm (s := (univ : Finset α))]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← hdot, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      ring
    have h1 : ∑ j ∈ s, ∑ k ∈ s, g j * g k * (#(j.1 ∩ k.1) : ℚ) = 0 := by
      rw [Finset.sum_comm]
      exact h1'
    have h2 : ∑ j ∈ s, ∑ k ∈ s, g j * g k * (#(j.1 ∩ k.1) : ℚ) =
        l * (∑ j ∈ s, g j) ^ 2 + ∑ j ∈ s, g j ^ 2 * d j.1 := by
      have : ∀ j ∈ s, ∑ k ∈ s, g j * g k * (#(j.1 ∩ k.1) : ℚ) =
          l * g j * ∑ k ∈ s, g k + g j ^ 2 * d j.1 := by
        intro j hj
        simp only [hinter _ j.2 _ (Subtype.coe_prop _), mul_add, Finset.sum_add_distrib]
        congr 1
        · rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          ring
        · rw [Finset.sum_eq_single j]
          · simp only [↓reduceIte]; ring
          · intro k _ hkj
            have : j.1 ≠ k.1 := fun h => hkj (Subtype.ext h).symm
            simp [this]
          · intro h; exact absurd hj h
      rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
      ring
    have hd0 : ∀ j : F, 0 ≤ d j.1 := fun j => by
      have := hge _ j.2
      simp only [d, sub_nonneg]
      exact_mod_cast this
    have hA : 0 ≤ (l : ℚ) * (∑ j ∈ s, g j) ^ 2 := mul_nonneg (by positivity) (sq_nonneg _)
    have hB : 0 ≤ ∑ j ∈ s, g j ^ 2 * d j.1 :=
      Finset.sum_nonneg fun j _ => mul_nonneg (sq_nonneg _) (hd0 j)
    rw [h2] at h1
    have hA0 : (l : ℚ) * (∑ j ∈ s, g j) ^ 2 = 0 := by linarith
    have hB0 : ∑ j ∈ s, g j ^ 2 * d j.1 = 0 := by linarith
    have hsum0 : ∑ j ∈ s, g j = 0 := by
      have hl' : (l : ℚ) ≠ 0 := by exact_mod_cast (by omega : l ≠ 0)
      exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 ((mul_eq_zero.1 hA0).resolve_left hl')
    have hterm := (Finset.sum_eq_zero_iff_of_nonneg
      fun j _ => mul_nonneg (sq_nonneg (g j)) (hd0 j)).1 hB0
    -- `g j = 0` whenever `|j| > l`
    have hbig : ∀ j ∈ s, d j.1 ≠ 0 → g j = 0 := fun j hj hdj =>
      pow_eq_zero_iff (n := 2) (by norm_num) |>.1 ((mul_eq_zero.1 (hterm j hj)).resolve_right hdj)
    by_cases hdi : d i.1 = 0
    · -- `i` is the only set of size `l`; the others have `g = 0`, so `g i = ∑ g = 0`
      rw [Finset.sum_eq_single i] at hsum0
      · exact hsum0
      · intro j hj hji
        refine hbig j hj fun hdj => hji (Subtype.ext ?_)
        have hjl : #j.1 = l := by
          simp only [d, sub_eq_zero] at hdj; exact_mod_cast hdj
        have hil : #i.1 = l := by
          simp only [d, sub_eq_zero] at hdi; exact_mod_cast hdi
        exact huniq _ j.2 _ i.2 hjl hil
      · intro h; exact absurd hi h
    · exact hbig i hi hdi
  have := hli.fintype_card_le_finrank
  rwa [Fintype.card_coe, Module.finrank_fintype_fun_eq_card] at this
