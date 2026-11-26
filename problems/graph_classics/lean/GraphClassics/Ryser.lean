import Mathlib.LinearAlgebra.Matrix.Permanent
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.BigOperators.Pi

/-!
# Ryser's formula for the permanent

For a square matrix `M` over a commutative ring, indexed by a type of size `n`,
`perm M = (-1) ^ n ∑_S (-1) ^ |S| ∏_i ∑_{j ∈ S} M i j`, the sum over all sets `S` of columns
(Ryser 1963): `Matrix.permanent_eq_ryser`.

## Proof

Expanding the product, `∏_i ∑_{j ∈ S} M i j` sums `∏_i M i (f i)` over the maps `f` into `S`.
Exchanging sums, `f` collects `∑_{S ⊇ f(univ)} (-1) ^ |S|`, which is `(-1) ^ |f(univ)|` times
`∑_{U ⊆ f(univ)ᶜ} (-1) ^ |U|`, so it vanishes unless `f` is onto. The maps onto are the
permutations, and `∑_σ ∏_i M i (σ i)` is the permanent of the transpose.
-/

open Finset

namespace GraphClassics.Ryser

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {R : Type*} [CommRing R]

/-- The alternating sum over the supersets of `T`. -/
lemma sum_superset_neg_one_pow (T : Finset ι) :
    ∑ S ∈ univ.filter (T ⊆ ·), ((-1 : R) ^ #S) = if T = univ then (-1) ^ #T else 0 := by
  have himage : univ.filter (T ⊆ ·) = Tᶜ.powerset.image (T ∪ ·) := by
    ext S
    simp only [mem_filter, mem_univ, true_and, mem_image, mem_powerset]
    constructor
    · intro h
      refine ⟨S \ T, fun x hx => ?_, union_sdiff_of_subset h⟩
      rw [mem_compl]
      exact (mem_sdiff.1 hx).2
    · rintro ⟨U, -, rfl⟩
      exact subset_union_left
  have hinj : Set.InjOn (T ∪ ·) (Tᶜ.powerset : Set (Finset ι)) := by
    intro U hU U' hU' h
    simp only [coe_powerset, Set.mem_preimage, Set.mem_powerset_iff, coe_subset] at hU hU'
    have h1 : Disjoint T U := disjoint_of_subset_right hU disjoint_compl_right
    have h2 : Disjoint T U' := disjoint_of_subset_right hU' disjoint_compl_right
    have := congrArg (· \ T) h
    simp only [union_sdiff_left, h1.sdiff_eq_right, h2.sdiff_eq_right] at this
    exact this
  rw [himage, sum_image hinj]
  have hcard : ∀ U ∈ Tᶜ.powerset, ((-1 : R) ^ #(T ∪ U)) = (-1) ^ #T * (-1) ^ #U := by
    intro U hU
    rw [card_union_of_disjoint (disjoint_of_subset_right (mem_powerset.1 hU) disjoint_compl_right),
      pow_add]
  have hz := congrArg (Int.cast : ℤ → R) (sum_powerset_neg_one_pow_card (x := Tᶜ))
  push_cast at hz
  rw [sum_congr rfl hcard, ← mul_sum, hz]
  by_cases hT : T = univ
  · simp [hT]
  · have : Tᶜ ≠ ∅ := by
      rwa [Ne, compl_eq_empty_iff]
    simp [this, hT]

/-- The sum over the maps onto `ι` is the sum over permutations. -/
lemma sum_surjective (g : (ι → ι) → R) :
    ∑ f : ι → ι, (if univ.image f = univ then g f else 0) = ∑ σ : Equiv.Perm ι, g σ := by
  rw [← sum_filter]
  have : univ.filter (fun f : ι → ι => univ.image f = univ) =
      (univ : Finset (Equiv.Perm ι)).image (⇑) := by
    ext f
    simp only [mem_filter, mem_univ, true_and, mem_image]
    constructor
    · intro h
      have hs : Function.Surjective f := fun y => by
        have : y ∈ univ.image f := by
          rw [h]
          exact mem_univ y
        obtain ⟨x, -, hx⟩ := mem_image.1 this
        exact ⟨x, hx⟩
      exact ⟨Equiv.ofBijective f
        (show Function.Bijective f from ⟨Finite.injective_iff_surjective.2 hs, hs⟩), rfl⟩
    · rintro ⟨σ, rfl⟩
      exact eq_univ_of_forall fun y => mem_image.2 ⟨σ.symm y, mem_univ _, σ.apply_symm_apply y⟩
  rw [this, sum_image fun σ _ τ _ h => Equiv.coe_fn_injective h]

end GraphClassics.Ryser

open GraphClassics.Ryser in
/-- **Ryser's formula.** `perm M = (-1) ^ n ∑_S (-1) ^ |S| ∏_i ∑_{j ∈ S} M i j` for a square
matrix over a commutative ring, the sum over all sets `S` of columns. -/
theorem Matrix.permanent_eq_ryser {ι : Type*} [Fintype ι] [DecidableEq ι] {R : Type*}
    [CommRing R] (M : Matrix ι ι R) :
    M.permanent = (-1) ^ Fintype.card ι *
      ∑ S : Finset ι, (-1) ^ #S * ∏ i, ∑ j ∈ S, M i j := by
  -- expand the products into sums over maps
  have hexp : ∀ S : Finset ι, (∏ i, ∑ j ∈ S, M i j) =
      ∑ f : ι → ι, if ∀ i, f i ∈ S then ∏ i, M i (f i) else 0 := by
    intro S
    rw [prod_univ_sum (t := fun _ => S) (f := fun i j => M i j), ← sum_filter]
    congr 1
    ext f
    simp [Fintype.mem_piFinset]
  have hinner : ∀ f : ι → ι, (∑ S : Finset ι, (-1 : R) ^ #S *
      (if ∀ i, f i ∈ S then ∏ i, M i (f i) else 0)) =
      (if univ.image f = univ then (-1) ^ Fintype.card ι * ∏ i, M i (f i) else 0) := by
    intro f
    have h1 : ∀ S : Finset ι, (-1 : R) ^ #S * (if ∀ i, f i ∈ S then ∏ i, M i (f i) else 0) =
        (if univ.image f ⊆ S then (-1) ^ #S else 0) * ∏ i, M i (f i) := by
      intro S
      have : (∀ i, f i ∈ S) ↔ univ.image f ⊆ S := by
        simp [subset_iff]
      by_cases h : ∀ i, f i ∈ S
      · rw [ite_eq_left h, ite_eq_left (this.1 h)]
      · rw [ite_eq_right h, ite_eq_right (fun h' => h (this.2 h')), mul_zero, zero_mul]
    rw [sum_congr rfl fun S _ => h1 S, ← sum_mul, ← sum_filter, sum_superset_neg_one_pow]
    by_cases h : univ.image f = univ
    · rw [ite_eq_left h, ite_eq_left h, h, card_univ]
    · rw [ite_eq_right h, ite_eq_right h, zero_mul]
  have hswap : (∑ S : Finset ι, (-1 : R) ^ #S * ∏ i, ∑ j ∈ S, M i j) =
      ∑ f : ι → ι, ∑ S : Finset ι,
        (-1 : R) ^ #S * (if ∀ i, f i ∈ S then ∏ i, M i (f i) else 0) := by
    simp_rw [hexp, mul_sum]
    exact sum_comm
  rw [hswap, sum_congr rfl fun f _ => hinner f, sum_surjective, ← mul_sum, ← mul_assoc, ← pow_add,
    ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul, ← Matrix.permanent_transpose]
  rfl
