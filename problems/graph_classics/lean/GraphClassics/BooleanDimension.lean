import GraphClassics.DushnikMiller
import Mathlib.Combinatorics.Colex

/-!
# The Boolean lattice `2^[n]` has order dimension `n`

The subsets of an `n`-set ordered by inclusion form a poset of dimension exactly `n`
(Komm 1948): it is the product of `n` two-element chains, so `n` lexicographic orders realize it,
and no fewer will do.

* `GraphClassics.BooleanDimension.le_of_isRealizer`: every realizer of `(Finset (Fin n), ⊆)` has at
  least `n` linear extensions.
* `GraphClassics.BooleanDimension.rank_injective`, `isLinExt_rank`, `isRealizer_rank`: the `n`
  binary rankings, each putting one coordinate first, are linear extensions realizing inclusion.
* `GraphClassics.BooleanDimension.dim_boolean`: both, so `dim 2^[n] = n`.
* `GraphClassics.BooleanDimension.three_example`, `subset_control`: a realizer of `2^[3]` of size 3,
  and the ranking `rank 0` of `2^[2]` alone is not a realizer.

## Proof

Lower bound: as for the standard example (`DushnikMiller.lean`), the pairs `({i}, [n] ∖ {i})`
must each be reversed, and one extension reverses at most one of them since
`[n]∖{i} ≤ {i} ⊆ [n]∖{j} ≤ {j} ⊆ [n]∖{i}`.
Upper bound: `rank k A = ∑_{i ∈ A} 2^{σₖ i}` with `σₖ k = n` and `σₖ i = i` otherwise; it is
injective (Mathlib's `Finset.geomSum_injective`) and monotone, and if `i ∈ A \ B` then
`rank i B < 2^n ≤ rank i A` (Mathlib's `Nat.geomSum_lt`).
-/

open Finset GraphClassics.DushnikMiller

namespace GraphClassics.BooleanDimension

/-- **Lower bound.** A realizer of `2^[n]` has at least `n` members. -/
theorem le_of_isRealizer {n t : ℕ} (L : Fin t → Finset (Fin n) → Finset (Fin n) → Prop)
    (h : IsRealizer (· ⊆ ·) L) : n ≤ t := by
  have hrev : ∀ i : Fin n, ∃ j, ¬ L j {i} (univ.erase i) := by
    intro i
    by_contra hc
    simp only [not_exists, not_not] at hc
    have := h.2 _ _ hc (mem_singleton_self i)
    simp at this
  choose f hf using hrev
  have hinj : Function.Injective f := by
    intro i i' hii'
    by_contra hne
    have Lj := h.1 (f i)
    have h1 : L (f i) (univ.erase i) {i} := (Lj.total _ _).resolve_left (hf i)
    have h2 : L (f i) (univ.erase i') {i'} := by
      rw [hii']; exact ((h.1 (f i')).total _ _).resolve_left (hf i')
    have h3 : L (f i) {i} (univ.erase i') :=
      Lj.ext _ _ (by simpa [subset_iff] using hne)
    have h4 : L (f i) {i'} (univ.erase i) :=
      Lj.ext _ _ (by simpa [subset_iff] using Ne.symm hne)
    exact hf i (Lj.trans _ _ _ h3 (Lj.trans _ _ _ h2 h4))
  simpa using Fintype.card_le_of_injective f hinj

/-- Coordinate `k` moved to the top. -/
def σ (n : ℕ) (k i : Fin n) : ℕ := if i = k then n else i

theorem σ_injective (n : ℕ) (k : Fin n) : Function.Injective (σ n k) := by
  intro i j h
  have := i.2; have := j.2
  unfold σ at h
  split_ifs at h with hi hj hj
  · rw [hi, hj]
  · omega
  · omega
  · exact Fin.ext h

/-- The `k`-th binary ranking. -/
def rank (n : ℕ) (k : Fin n) (A : Finset (Fin n)) : ℕ := ∑ i ∈ A.image (σ n k), 2 ^ i

theorem rank_injective (n : ℕ) (k : Fin n) : Function.Injective (rank n k) := fun _ _ h =>
  image_injective (σ_injective n k) (Finset.geomSum_injective le_rfl h)

theorem rank_mono (n : ℕ) (k : Fin n) {A B : Finset (Fin n)} (h : A ⊆ B) :
    rank n k A ≤ rank n k B :=
  sum_le_sum_of_subset (image_subset_image h)

theorem isLinExt_rank (n : ℕ) (k : Fin n) :
    IsLinExt (· ⊆ ·) fun A B : Finset (Fin n) => rank n k A ≤ rank n k B where
  refl _ := le_refl _
  antisymm _ _ h1 h2 := rank_injective n k (le_antisymm h1 h2)
  trans _ _ _ := le_trans
  total _ _ := le_total _ _
  ext _ _ := rank_mono n k

/-- **Upper bound.** The `n` rankings realize inclusion. -/
theorem isRealizer_rank (n : ℕ) :
    IsRealizer (· ⊆ ·) fun (k : Fin n) (A B : Finset (Fin n)) => rank n k A ≤ rank n k B := by
  refine ⟨isLinExt_rank n, fun A B h => ?_⟩
  by_contra hAB
  obtain ⟨i, hiA, hiB⟩ := not_subset.mp hAB
  have hB : rank n i B < 2 ^ n := by
    refine Nat.geomSum_lt le_rfl fun j hj => ?_
    obtain ⟨l, hl, rfl⟩ := mem_image.mp hj
    have hli : l ≠ i := fun e => hiB (e ▸ hl)
    simp [σ, hli]
  have hA : 2 ^ n ≤ rank n i A := by
    have : 2 ^ σ n i i ≤ rank n i A :=
      single_le_sum (f := fun j => 2 ^ j) (fun _ _ => Nat.zero_le _) (mem_image_of_mem _ hiA)
    simpa [σ] using this
  exact absurd (h i) (by omega)

/-- **Komm (1948).** The Boolean lattice `2^[n]` has a realizer of size `n` and none smaller. -/
theorem dim_boolean (n : ℕ) :
    (∃ L : Fin n → Finset (Fin n) → Finset (Fin n) → Prop, IsRealizer (· ⊆ ·) L) ∧
      ∀ t (L : Fin t → Finset (Fin n) → Finset (Fin n) → Prop), IsRealizer (· ⊆ ·) L → n ≤ t :=
  ⟨⟨_, isRealizer_rank n⟩, fun _ L h => le_of_isRealizer L h⟩

/-- Example: `2^[3]` has a realizer of size 3. -/
theorem three_example :
    ∃ L : Fin 3 → Finset (Fin 3) → Finset (Fin 3) → Prop, IsRealizer (· ⊆ ·) L :=
  (dim_boolean 3).1

/-- Control: `rank 2 0` is a linear extension of `2^[2]`, but on its own it is not a realizer. -/
theorem subset_control :
    IsLinExt (· ⊆ ·) (fun A B : Finset (Fin 2) => rank 2 0 A ≤ rank 2 0 B) ∧
      ¬ IsRealizer (· ⊆ ·) (fun (_ : Fin 1) (A B : Finset (Fin 2)) => rank 2 0 A ≤ rank 2 0 B) :=
  ⟨isLinExt_rank 2 0, fun h => absurd (le_of_isRealizer _ h) (by decide)⟩

end GraphClassics.BooleanDimension
