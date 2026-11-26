import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Combinatorics.Enumerative.DoubleCounting

/-!
# Latin rectangles extend to Latin squares

An `r × n` Latin rectangle (`r` rows, each a permutation of the `n` symbols, with no symbol twice
in a column) with `r < n` has a further row keeping it Latin (Marshall Hall 1945):
`GraphClassics.LatinRectangle.exists_perm_ne`. Iterating, every Latin rectangle is the top of an
`n × n` Latin square: `GraphClassics.LatinRectangle.exists_latinSquare`.

## Proof

Column `j` may take any of the `n - r` symbols missing from it, and each symbol is missing from
exactly `n - r` columns (it appears once in each row, in distinct columns). Double counting gives
Hall's condition, and Mathlib's Hall theorem gives an injective, hence bijective, choice.
-/

open Finset

namespace GraphClassics.LatinRectangle

/-- The symbols missing from column `j`. -/
def avail {n r : ℕ} (L : Fin r → Equiv.Perm (Fin n)) (j : Fin n) : Finset (Fin n) :=
  univ.filter fun s => ∀ i, L i j ≠ s

lemma card_avail {n r : ℕ} (L : Fin r → Equiv.Perm (Fin n))
    (hcol : ∀ j, Function.Injective fun i => L i j) (j : Fin n) : #(avail L j) = n - r := by
  have : avail L j = univ \ univ.image fun i => L i j := by
    ext s
    simp [avail]
  rw [this, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin,
    card_image_of_injective _ (hcol j), card_univ, Fintype.card_fin]

lemma card_cols {n r : ℕ} (L : Fin r → Equiv.Perm (Fin n))
    (hcol : ∀ j, Function.Injective fun i => L i j) (s : Fin n) :
    #(univ.filter fun j => s ∈ avail L j) = n - r := by
  have : (univ.filter fun j => s ∈ avail L j) = univ \ univ.image fun i => (L i).symm s := by
    ext j
    simp only [avail, mem_filter, mem_univ, true_and, mem_sdiff, mem_image, not_exists]
    constructor
    · intro h i hi
      exact h i (by rw [← hi, Equiv.apply_symm_apply])
    · intro h i hi
      exact h i (by rw [← hi, Equiv.symm_apply_apply])
  have hinj : Function.Injective fun i => (L i).symm s := by
    intro i i' h
    apply hcol ((L i).symm s)
    simp only [Equiv.apply_symm_apply]
    rw [show (L i).symm s = (L i').symm s from h, Equiv.apply_symm_apply]
  rw [this, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin,
    card_image_of_injective _ hinj, card_univ, Fintype.card_fin]

/-- **Marshall Hall's extension theorem.** An `r × n` Latin rectangle with `r < n` has a further
row: a permutation `σ` of the symbols differing from every row in every column. -/
theorem exists_perm_ne {n r : ℕ} (hr : r < n) (L : Fin r → Equiv.Perm (Fin n))
    (hcol : ∀ j, Function.Injective fun i => L i j) :
    ∃ σ : Equiv.Perm (Fin n), ∀ i j, σ j ≠ L i j := by
  obtain ⟨f, hf, hfa⟩ := (all_card_le_biUnion_card_iff_exists_injective (avail L)).1 fun S => by
    have h := card_mul_le_card_mul (s := S) (t := S.biUnion (avail L)) (m := n - r) (n := n - r)
      (fun j s => s ∈ avail L j) (fun j hj => by
        rw [bipartiteAbove, filter_mem_eq_inter,
          inter_eq_right.2 (subset_biUnion_of_mem _ hj), card_avail L hcol])
      (fun s _ => by
        rw [bipartiteBelow, ← card_cols L hcol s]
        exact card_le_card (filter_subset_filter _ (subset_univ _)))
    exact Nat.le_of_mul_le_mul_right h (by omega)
  have hbij : Function.Bijective f := (Finite.injective_iff_bijective).1 hf
  refine ⟨Equiv.ofBijective f hbij, fun i j => ?_⟩
  have := hfa j
  simp only [avail, mem_filter, mem_univ, true_and] at this
  exact (this i).symm

/-- **Latin squares from Latin rectangles.** Every `r × n` Latin rectangle with `r ≤ n` is the
first `r` rows of an `n × n` Latin square. -/
theorem exists_latinSquare {n : ℕ} : ∀ (k r : ℕ) (hrn : r + k = n)
    (L : Fin r → Equiv.Perm (Fin n)), (∀ j, Function.Injective fun i => L i j) →
    ∃ M : Fin n → Equiv.Perm (Fin n), (∀ i : Fin r, M (Fin.castLE (by omega) i) = L i) ∧
      ∀ j, Function.Injective fun i => M i j
  | 0, r, hrn, L, hcol => by
    subst hrn
    exact ⟨L, fun i => rfl, hcol⟩
  | k + 1, r, hrn, L, hcol => by
    obtain ⟨σ, hσ⟩ := exists_perm_ne (by omega) L hcol
    let L' : Fin (r + 1) → Equiv.Perm (Fin n) := Fin.snoc L σ
    have hcol' : ∀ j, Function.Injective fun i => L' i j := by
      intro j i i' h
      induction i using Fin.lastCases with
      | last =>
        induction i' using Fin.lastCases with
        | last => rfl
        | cast i' =>
          simp only [L', Fin.snoc_last, Fin.snoc_castSucc] at h
          exact (hσ i' j h).elim
      | cast i =>
        induction i' using Fin.lastCases with
        | last =>
          simp only [L', Fin.snoc_last, Fin.snoc_castSucc] at h
          exact (hσ i j h.symm).elim
        | cast i' =>
          simp only [L', Fin.snoc_castSucc] at h
          rw [hcol j h]
    obtain ⟨M, hM, hMcol⟩ := exists_latinSquare k (r + 1) (by omega) L' hcol'
    refine ⟨M, fun i => ?_, hMcol⟩
    have := hM (Fin.castSucc i)
    simp only [L', Fin.snoc_castSucc] at this
    rw [← this]
    rfl

end GraphClassics.LatinRectangle
