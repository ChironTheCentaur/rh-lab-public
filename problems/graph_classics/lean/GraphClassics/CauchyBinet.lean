import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Finset.Sort

/-!
# The Cauchy–Binet formula

For an `m × n` matrix `A` and an `n × m` matrix `B` over a commutative ring, with the `n` columns
of `A` indexed by a finite linear order, `det (A B) = ∑_S det (A_S) det (B_S)`, the sum over the
`m`-element sets `S` of columns of `A` (rows of `B`), each listed in increasing order
(Binet, Cauchy 1812): `Matrix.det_mul_eq_sum_strictMono`. The sets `S` are written as the
strictly increasing maps `g : Fin m → ι`, and `A_S`, `B_S` as `A.submatrix id g` and
`B.submatrix g id`. With `B = Aᵀ` this gives `det (A Aᵀ) = ∑_S det (A_S) ^ 2`:
`Matrix.det_mul_transpose_eq_sum_sq`.

## Proof

Expanding `det (A B)` over permutations and the products of the entry sums gives
`∑_f (∏_i B (f i) i) det (A.submatrix id f)` over all maps `f : Fin m → ι`. Columns repeat unless
`f` is injective, and an injective `f` is uniquely `g ∘ τ` with `g` strictly increasing and `τ` a
permutation; then `det (A.submatrix id (g ∘ τ)) = sign τ det (A.submatrix id g)`, and the sum over
`τ` of `sign τ ∏_i B (g (τ i)) i` is `det (B.submatrix g id)`.
-/

set_option linter.unusedSectionVars false

open Finset

namespace GraphClassics.CauchyBinet

variable {m : ℕ} {ι : Type*} [Fintype ι] [LinearOrder ι] {R : Type*} [CommRing R]

/-- An injective map is uniquely a strictly increasing map after a permutation. -/
lemma exists_strictMono_perm {f : Fin m → ι} (hf : Function.Injective f) :
    ∃ g : Fin m → ι, StrictMono g ∧ ∃ τ : Equiv.Perm (Fin m), g ∘ τ = f := by
  set S := univ.image f
  have hS : #S = m := by rw [card_image_of_injective _ hf, card_univ, Fintype.card_fin]
  let g := S.orderEmbOfFin hS
  have hk : ∀ i, ∃ k, g k = f i := fun i => by
    have : f i ∈ Set.range g := by
      rw [range_orderEmbOfFin]
      exact mem_coe.2 (mem_image_of_mem f (mem_univ i))
    exact this
  choose k hk using hk
  have hkinj : Function.Injective k := fun i j h => hf (by rw [← hk i, ← hk j, h])
  refine ⟨g, g.strictMono, Equiv.ofBijective k (Finite.injective_iff_bijective.1 hkinj), ?_⟩
  funext i
  exact hk i

lemma eq_of_comp_eq {g g' : Fin m → ι} (hg : StrictMono g) (hg' : StrictMono g')
    {τ τ' : Equiv.Perm (Fin m)} (h : g ∘ τ = g' ∘ τ') : g = g' ∧ τ = τ' := by
  have himage : univ.image g' = univ.image g := by
    ext y
    simp only [mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨j, rfl⟩
      refine ⟨τ (τ'.symm j), ?_⟩
      have := congrFun h (τ'.symm j)
      simpa using this
    · rintro ⟨j, rfl⟩
      refine ⟨τ' (τ.symm j), ?_⟩
      have := congrFun h (τ.symm j)
      simpa using this.symm
  have hS : #(univ.image g) = m := by
    rw [card_image_of_injective _ hg.injective, card_univ, Fintype.card_fin]
  have h1 : g = ⇑((univ.image g).orderEmbOfFin hS) :=
    orderEmbOfFin_unique hS (fun x => mem_image_of_mem g (mem_univ x)) hg
  have h2 : g' = ⇑((univ.image g).orderEmbOfFin hS) :=
    orderEmbOfFin_unique hS (fun x => himage ▸ mem_image_of_mem g' (mem_univ x)) hg'
  have hgg : g = g' := h1.trans h2.symm
  refine ⟨hgg, Equiv.ext fun i => hg.injective ?_⟩
  have := congrFun h i
  rw [← hgg] at this
  exact this

end GraphClassics.CauchyBinet

open GraphClassics.CauchyBinet Classical in
/-- **The Cauchy–Binet formula.** `det (A B) = ∑_S det (A_S) det (B_S)` over the `m`-element sets
`S` of column indices of `A`, written as strictly increasing maps `g : Fin m → ι`. -/
theorem Matrix.det_mul_eq_sum_strictMono {m : ℕ} {ι : Type*} [Fintype ι] [LinearOrder ι]
    {R : Type*} [CommRing R] (A : Matrix (Fin m) ι R) (B : Matrix ι (Fin m) R) :
    (A * B).det = ∑ g ∈ univ.filter (fun g : Fin m → ι => StrictMono g),
      (A.submatrix id g).det * (B.submatrix g id).det := by
  let F : (Fin m → ι) → R := fun f => (∏ i, B (f i) i) * (A.submatrix id f).det
  -- expand over all maps `f`
  have h1 : (A * B).det = ∑ f : Fin m → ι, F f := by
    rw [det_apply']
    simp_rw [mul_apply, Fintype.prod_sum, prod_mul_distrib, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun f _ => ?_
    simp only [F, det_apply', submatrix_apply, id, mul_sum]
    refine sum_congr rfl fun σ _ => ?_
    ring
  -- only injective maps contribute
  have h2 : ∑ f : Fin m → ι, F f = ∑ f ∈ univ.filter (fun f : Fin m → ι => Function.Injective f),
      F f := by
    rw [sum_filter]
    refine sum_congr rfl fun f _ => ?_
    split_ifs with hf
    · rfl
    · simp only [Function.Injective, not_forall] at hf
      obtain ⟨i, j, hij, hne⟩ := hf
      simp only [F]
      rw [det_zero_of_column_eq hne fun k => by simp [hij], mul_zero]
  -- group the injective maps by their strictly increasing part
  have h3 : ∑ f ∈ univ.filter (fun f : Fin m → ι => Function.Injective f), F f =
      ∑ p ∈ (univ.filter fun g : Fin m → ι => StrictMono g) ×ˢ (univ : Finset (Equiv.Perm (Fin m))),
        F (p.1 ∘ p.2) := by
    symm
    refine sum_bij (fun p _ => p.1 ∘ p.2) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro p hp
      simp only [mem_product, mem_filter, mem_univ, true_and, and_true] at hp ⊢
      exact hp.injective.comp p.2.injective
    · intro p hp q hq h
      simp only [mem_product, mem_filter, mem_univ, true_and, and_true] at hp hq
      obtain ⟨h1, h2⟩ := eq_of_comp_eq hp hq h
      exact Prod.ext h1 h2
    · intro f hf
      simp only [mem_filter, mem_univ, true_and] at hf
      obtain ⟨g, hg, τ, rfl⟩ := exists_strictMono_perm hf
      exact ⟨(g, τ), by simp [hg], rfl⟩
  rw [h1, h2, h3, sum_product]
  refine sum_congr rfl fun g _ => ?_
  have h4 : ∀ τ : Equiv.Perm (Fin m), F (g ∘ τ) =
      (A.submatrix id g).det * (Equiv.Perm.sign τ * ∏ i, B (g (τ i)) i) := by
    intro τ
    simp only [F]
    rw [show A.submatrix id (g ∘ τ) = (A.submatrix id g).submatrix id τ from rfl, det_permute']
    simp only [Function.comp]
    ring
  rw [sum_congr rfl fun τ _ => h4 τ, ← mul_sum, det_apply' (B.submatrix g id)]
  congr 1

open Classical in
/-- **Cauchy–Binet for `A Aᵀ`.** `det (A Aᵀ) = ∑_S det (A_S) ^ 2` over the `m`-element sets `S`
of column indices of `A`, written as strictly increasing maps `g : Fin m → ι`. -/
theorem Matrix.det_mul_transpose_eq_sum_sq {m : ℕ} {ι : Type*} [Fintype ι] [LinearOrder ι]
    {R : Type*} [CommRing R] (A : Matrix (Fin m) ι R) :
    (A * A.transpose).det = ∑ g ∈ univ.filter (fun g : Fin m → ι => StrictMono g),
      (A.submatrix id g).det ^ 2 := by
  rw [Matrix.det_mul_eq_sum_strictMono]
  refine sum_congr rfl fun g _ => ?_
  rw [show A.transpose.submatrix g id = (A.submatrix id g).transpose from rfl, det_transpose,
    sq]
