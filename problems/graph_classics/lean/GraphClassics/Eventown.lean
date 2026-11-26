import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.FieldTheory.Finiteness
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod

/-!
# The eventown theorem

A family of subsets of an `n`-element set in which every two members, equal or not, meet in an
even number of elements has at most `2^⌊n/2⌋` members (Berlekamp 1969; Graver 1975):
`GraphClassics.Eventown.card_le_of_even_inter`. The bound is attained:
`GraphClassics.Eventown.exists_card_eq` builds `2^m` such sets on `m` pairs.

## Proof

The indicator vectors span a subspace `W` of `(ZMod 2)ⁿ` on which the dot product vanishes, so `W`
lies in its own orthogonal complement. That complement is the preimage of the annihilator of `W`
under the injective map `x ↦ (y ↦ x ⬝ y)` into the dual, which has dimension `n − dim W`
(Mathlib's `Subspace.finrank_add_finrank_dualAnnihilator_eq`). So `2 dim W ≤ n`, and the family
injects into `W`, which has `2^dim W` elements.
-/

open Finset

namespace GraphClassics.Eventown

/-- **Eventown** (Berlekamp; Graver): if every two members of `F` (equal or not) meet in an even
number of elements, then `F` has at most `2^⌊n/2⌋` members. -/
theorem card_le_of_even_inter {α : Type*} [Fintype α] [DecidableEq α]
    (F : Finset (Finset α)) (heven : ∀ A ∈ F, ∀ B ∈ F, Even #(A ∩ B)) :
    #F ≤ 2 ^ (Fintype.card α / 2) := by
  classical
  let χ : Finset α → α → ZMod 2 := fun A a => if a ∈ A then 1 else 0
  have hdot : ∀ A B : Finset α, ∑ a, χ A a * χ B a = (#(A ∩ B) : ZMod 2) := by
    intro A B
    simp only [χ, mul_ite, mul_one, mul_zero, ← ite_and]
    rw [Finset.sum_boole]
    congr 2
    ext a
    simp [and_comm]
  let D : (α → ZMod 2) →ₗ[ZMod 2] Module.Dual (ZMod 2) (α → ZMod 2) :=
    LinearMap.mk₂ (ZMod 2) (fun x y => ∑ a, x a * y a)
      (fun x x' y => by simp [add_mul, sum_add_distrib])
      (fun c x y => by simp [mul_assoc, mul_sum])
      (fun x y y' => by simp [mul_add, sum_add_distrib])
      (fun c x y => by simp [mul_left_comm, mul_sum])
  have hD : ∀ x y, D x y = ∑ a, x a * y a := fun x y => rfl
  have hDinj : Function.Injective D := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    funext a
    have := LinearMap.congr_fun hx (Pi.single a 1)
    rw [hD] at this
    simpa [Pi.single_apply] using this
  let W : Submodule (ZMod 2) (α → ZMod 2) := Submodule.span (ZMod 2) (χ '' (F : Set (Finset α)))
  let U : Submodule (ZMod 2) (α → ZMod 2) := W.dualAnnihilator.comap D
  have hWU : W ≤ U := by
    rw [Submodule.span_le]
    rintro _ ⟨A, hA, rfl⟩
    change D (χ A) ∈ W.dualAnnihilator
    rw [Submodule.mem_dualAnnihilator]
    intro w hw
    rw [← LinearMap.mem_ker]
    refine (Submodule.span_le.2 ?_) hw
    rintro _ ⟨B, hB, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, hD, hdot, (ZMod.natCast_eq_zero_iff_even).2
      (heven A hA B hB)]
  have hU : Module.finrank (ZMod 2) U + Module.finrank (ZMod 2) W ≤ Fintype.card α := by
    have h1 := Subspace.finrank_add_finrank_dualAnnihilator_eq W
    have h2 : Module.finrank (ZMod 2) (U.map D) ≤
        Module.finrank (ZMod 2) W.dualAnnihilator :=
      Submodule.finrank_mono (Submodule.map_comap_le D _)
    rw [← (Submodule.equivMapOfInjective D hDinj U).finrank_eq] at h2
    rw [Module.finrank_fintype_fun_eq_card] at h1
    omega
  have hWle : 2 * Module.finrank (ZMod 2) W ≤ Fintype.card α := by
    have := Submodule.finrank_mono hWU
    omega
  have hcard : Fintype.card W = 2 ^ Module.finrank (ZMod 2) W := by
    rw [Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card]
  have hχinj : Function.Injective χ := by
    intro A B h
    ext a
    have := congrFun h a
    by_cases hA : a ∈ A <;> by_cases hB : a ∈ B <;> simp_all [χ]
  calc #F = Fintype.card F := (Fintype.card_coe F).symm
    _ ≤ Fintype.card W :=
      Fintype.card_le_of_injective (fun A => ⟨χ A.1, Submodule.subset_span ⟨A.1, A.2, rfl⟩⟩)
        (fun A B h => Subtype.ext (hχinj (congrArg Subtype.val h)))
    _ = 2 ^ Module.finrank (ZMod 2) W := hcard
    _ ≤ 2 ^ (Fintype.card α / 2) := Nat.pow_le_pow_right (by norm_num) (by omega)

/-- The eventown bound is attained: on the `2m`-element set `Fin m × Bool` the `2^m` unions of
pairs `S × {false, true}` meet pairwise in even sets. -/
theorem exists_card_eq (m : ℕ) :
    ∃ F : Finset (Finset (Fin m × Bool)), #F = 2 ^ m ∧ ∀ A ∈ F, ∀ B ∈ F, Even #(A ∩ B) := by
  refine ⟨(univ : Finset (Finset (Fin m))).image fun S => S ×ˢ univ, ?_, ?_⟩
  · rw [card_image_of_injective, card_univ, Fintype.card_finset, Fintype.card_fin]
    intro S T h
    have := congrArg (Finset.image Prod.fst) h
    rwa [product_image_fst univ_nonempty, product_image_fst univ_nonempty] at this
  · simp only [mem_image, mem_univ, true_and]
    rintro _ ⟨S, rfl⟩ _ ⟨T, rfl⟩
    rw [product_inter_product, inter_self, card_product, card_univ, Fintype.card_bool]
    exact ⟨_, mul_two _⟩

end GraphClassics.Eventown
