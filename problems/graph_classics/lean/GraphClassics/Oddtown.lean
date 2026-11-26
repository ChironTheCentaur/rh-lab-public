import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Dimension.Finite

/-!
# The oddtown theorem

A family of subsets of an `n`-element set in which every set has odd size and any two distinct sets
meet in an even number of elements has at most `n` members (Berlekamp 1969; Graver 1975):
`card_le_of_odd_of_even_inter`.

## Proof

The indicator vectors in `(ZMod 2)ⁿ` are linearly independent: their dot products are
`|A ∩ B| mod 2`, which is `1` on the diagonal and `0` off it. So there are at most `n` of them.
-/

open Finset

/-- **Oddtown**: odd sets with pairwise even intersections number at most `n`. -/
theorem card_le_of_odd_of_even_inter {α : Type*} [Fintype α] [DecidableEq α]
    (F : Finset (Finset α)) (hodd : ∀ A ∈ F, Odd #A)
    (heven : ∀ A ∈ F, ∀ B ∈ F, A ≠ B → Even #(A ∩ B)) :
    #F ≤ Fintype.card α := by
  let χ : Finset α → α → ZMod 2 := fun A a => if a ∈ A then 1 else 0
  have hdot : ∀ A B : Finset α, ∑ a, χ A a * χ B a = (#(A ∩ B) : ZMod 2) := by
    intro A B
    simp only [χ, mul_ite, mul_one, mul_zero, ← ite_and]
    rw [Finset.sum_boole]
    congr 2
    ext a
    simp [and_comm]
  have hli : LinearIndependent (ZMod 2) (fun A : F => χ A.1) := by
    rw [linearIndependent_iff']
    intro s g hsum i hi
    have h0 : ∑ a, (∑ j ∈ s, g j • χ j.1) a * χ i.1 a = 0 := by
      rw [hsum]
      simp
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul] at h0
    rw [Finset.sum_comm] at h0
    simp only [mul_assoc, ← Finset.mul_sum, hdot] at h0
    rw [Finset.sum_eq_single i] at h0
    · rw [inter_self, (ZMod.natCast_eq_one_iff_odd).2 (hodd _ i.2), mul_one] at h0
      exact h0
    · intro j _ hji
      rw [(ZMod.natCast_eq_zero_iff_even).2
        (heven _ j.2 _ i.2 fun h => hji (Subtype.ext h)), mul_zero]
    · intro h
      exact absurd hi h
  have := hli.fintype_card_le_finrank
  rwa [Fintype.card_coe, Module.finrank_fintype_fun_eq_card] at this
