import GraphClassics.ShannonCapacity
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Haemers' rank bound on the Shannon capacity

Let `B` be a square matrix over a field, indexed by the vertices of `G`, with nonzero diagonal and
`B i j = 0` whenever `i ≠ j` are nonadjacent ("`B` fits `G`"). Then every independent set of `G`
has at most `rank B` vertices, and every independent set of the strong power `G^{⊠ι}` has at most
`(rank B)^{|ι|}` (Haemers 1979). So the Shannon capacity of `G` is at most `rank B`.

* `GraphClassics.Haemers.card_le_rank`: `α(G) ≤ rank B`.
* `GraphClassics.Haemers.exists_factor`: a rank factorization `B = X Y` through `Fin (rank B)`.
* `GraphClassics.Haemers.rank_kron_le`: the product kernel `∏ᵢ B (x i) (y i)` has rank at most
  `(rank B)^{|ι|}`.
* `GraphClassics.Haemers.card_le_rank_pow`: **Haemers' bound** `α(G^{⊠ι}) ≤ (rank B)^{|ι|}`.
* `GraphClassics.Haemers.complete_example`, `diag_control`: the all-ones matrix fits a complete
  graph and gives `α ≤ 1` in every strong power; and without the nonzero diagonal the bound fails
  (the zero matrix, rank 0, and the edgeless graph on two vertices).

## Proof

On an independent set the principal submatrix of `B` is diagonal with nonzero entries, hence
invertible, and a submatrix has rank at most `rank B`. The product kernel fits `G^{⊠ι}`, and a
factorization `B = X Y` with inner dimension `r` gives one of the product kernel with inner
dimension `r^{|ι|}` (expand the product of sums).
-/

open Finset Matrix Module

namespace GraphClassics.Haemers

set_option linter.unusedSectionVars false

open GraphClassics.ShannonCapacity (strongPow)

variable {K : Type*} [Field K]

/-- `B` fits `G`: nonzero diagonal, zero at distinct nonadjacent pairs. -/
def Fits {V : Type*} (G : SimpleGraph V) (B : Matrix V V K) : Prop :=
  (∀ i, B i i ≠ 0) ∧ ∀ i j, i ≠ j → ¬ G.Adj i j → B i j = 0

/-- **`α(G) ≤ rank B`.** -/
theorem card_le_rank {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (B : Matrix V V K)
    (hB : Fits G B) (S : Finset V) (hS : G.IsIndepSet (S : Set V)) : #S ≤ B.rank := by
  set A : Matrix S S K := B.submatrix Subtype.val Subtype.val
  have hA : A = diagonal fun i : S => B i i := by
    ext i j
    by_cases h : i = j
    · subst h; simp [A]
    · have hne : (i : V) ≠ j := fun e => h (Subtype.ext e)
      simp [A, diagonal_apply_ne _ h, hB.2 _ _ hne (hS i.2 j.2 hne)]
  have hu : IsUnit A := by
    rw [hA, isUnit_diagonal]
    exact ⟨⟨_, fun i => (B i i)⁻¹, funext fun i => mul_inv_cancel₀ (hB.1 i),
      funext fun i => inv_mul_cancel₀ (hB.1 i)⟩, rfl⟩
  have := rank_of_isUnit A hu
  rw [Fintype.card_coe] at this
  rw [← this]
  exact rank_submatrix_le B _ _

/-- A rank factorization `B = X Y` through `Fin (rank B)`. -/
theorem exists_factor {m n : Type*} [Fintype m] [Fintype n] (B : Matrix m n K) :
    ∃ X : Matrix m (Fin B.rank) K, ∃ Y : Matrix (Fin B.rank) n K, B = X * Y := by
  set W := Submodule.span K (Set.range B.col)
  have : Module.Finite K W := Module.Finite.span_of_finite K (Set.finite_range _)
  have hr : B.rank = finrank K W := rank_eq_finrank_span_cols B
  let b := (Module.finBasis K W).reindex (finCongr hr.symm)
  have hmem : ∀ j, B.col j ∈ W := fun j => Submodule.subset_span ⟨j, rfl⟩
  refine ⟨Matrix.of fun i t => (b t : m → K) i, Matrix.of fun t j => b.repr ⟨B.col j, hmem j⟩ t, ?_⟩
  ext i j
  have h := congrArg (fun v : W => (v : m → K) i) (b.sum_repr ⟨B.col j, hmem j⟩)
  simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul] at h
  rw [mul_apply, ← show B.col j i = B i j from rfl, ← h]
  exact sum_congr rfl fun t _ => by simp only [of_apply]; exact mul_comm _ _

variable {V : Type*} [Fintype V] [DecidableEq V] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The product kernel on `ι → V`. -/
def kron (B : Matrix V V K) (κ : Type*) [Fintype κ] : Matrix (κ → V) (κ → V) K :=
  fun x y => ∏ i, B (x i) (y i)

/-- The product kernel fits the strong power. -/
theorem kron_fits (G : SimpleGraph V) (B : Matrix V V K) (hB : Fits G B) :
    Fits (strongPow G ι) (kron B ι) := by
  refine ⟨fun x => by simp only [kron]; exact prod_ne_zero_iff.mpr fun i _ => hB.1 _,
    fun x y hxy hn => ?_⟩
  simp only [strongPow, not_and, not_forall, not_or] at hn
  obtain ⟨i, hi1, hi2⟩ := hn hxy
  simp only [kron]
  exact prod_eq_zero (mem_univ i) (hB.2 _ _ hi1 hi2)

/-- A factorization of `B` through dimension `r` gives one of the product kernel through
dimension `r^{|ι|}`. -/
theorem rank_kron_le {r : ℕ} (B : Matrix V V K) (X : Matrix V (Fin r) K) (Y : Matrix (Fin r) V K)
    (h : B = X * Y) : (kron B ι).rank ≤ r ^ Fintype.card ι := by
  have hk : kron B ι = (Matrix.of fun x (ρ : ι → Fin r) => ∏ i, X (x i) (ρ i)) *
      (Matrix.of fun (ρ : ι → Fin r) y => ∏ i, Y (ρ i) (y i)) := by
    ext x y
    simp only [kron, h, mul_apply, of_apply]
    rw [Fintype.prod_sum]
    exact sum_congr rfl fun ρ _ => prod_mul_distrib
  rw [hk]
  refine (rank_mul_le_left _ _).trans ((rank_le_card_width _).trans ?_)
  simp

/-- **Haemers (1979).** If `B` fits `G` then `α(G^{⊠ι}) ≤ (rank B)^{|ι|}`; so the Shannon
capacity of `G` is at most `rank B`. -/
theorem card_le_rank_pow (G : SimpleGraph V) (B : Matrix V V K) (hB : Fits G B)
    (S : Finset (ι → V)) (hS : (strongPow G ι).IsIndepSet (S : Set _)) :
    #S ≤ B.rank ^ Fintype.card ι := by
  obtain ⟨X, Y, h⟩ := exists_factor B
  exact (card_le_rank _ _ (kron_fits G B hB) S hS).trans (rank_kron_le B X Y h)

/-- Example: the all-ones matrix fits `K_n` and has rank at most 1, so every independent set of
every strong power of `K_n` has at most one vertex. -/
theorem complete_example (n : ℕ) (S : Finset (ι → Fin n))
    (hS : (strongPow (⊤ : SimpleGraph (Fin n)) ι).IsIndepSet (S : Set _)) : #S ≤ 1 := by
  have hB : Fits (⊤ : SimpleGraph (Fin n)) (Matrix.of fun _ _ => (1 : ℚ)) :=
    ⟨fun _ => one_ne_zero, fun i j hij hn => absurd ((SimpleGraph.top_adj i j).mpr hij) hn⟩
  have h := card_le_rank (V := ι → Fin n) (strongPow ⊤ ι) _ (kron_fits ⊤ _ hB) S hS
  have hr := rank_kron_le (ι := ι) (V := Fin n) (Matrix.of fun _ _ => (1 : ℚ)) (Matrix.of fun (_ : Fin n) (_ : Fin 1) => (1 : ℚ))
    (Matrix.of fun (_ : Fin 1) (_ : Fin n) => (1 : ℚ)) (by ext; simp [mul_apply])
  simpa using h.trans hr

/-- Control: the nonzero diagonal is needed. The zero matrix has rank 0, vanishes on every
nonadjacent pair of the edgeless graph on two vertices, and that graph has an independent set of
size 2. -/
theorem diag_control :
    (∀ i j : Fin 2, i ≠ j → ¬ (⊥ : SimpleGraph (Fin 2)).Adj i j → (0 : Matrix (Fin 2) (Fin 2) ℚ) i j = 0) ∧
      (⊥ : SimpleGraph (Fin 2)).IsIndepSet ((univ : Finset (Fin 2)) : Set (Fin 2)) ∧
      ¬ #(univ : Finset (Fin 2)) ≤ (0 : Matrix (Fin 2) (Fin 2) ℚ).rank := by
  refine ⟨fun _ _ _ _ => rfl, fun _ _ _ _ _ h => h, ?_⟩
  rw [rank_zero]; decide

end GraphClassics.Haemers
