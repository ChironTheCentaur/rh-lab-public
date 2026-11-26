import GraphClassics.Graceful

/-!
# Complete bipartite graphs are graceful

`K_(m,n)` (Mathlib's `completeBipartiteGraph (Fin m) (Fin n)`) has `mn` edges and the graceful
labelling (`m, n ≥ 1`) that gives the left vertex `i` the label `i` and the right vertex `j` the
label `(j + 1) m`: `GraphClassics.GracefulBipartite.graceful`. The edge `{i, j}` gets the gap
`(j + 1) m − i`. That every `K_(m,n)` is graceful is credited to A. Rosa and to S. W. Golomb by
J. A. Gallian, "A Dynamic Survey of Graph Labeling", Electron. J. Combin. DS6, 9th ed. (2005),
Section 2.4, read 2026-10-14; neither original paper was checked, and this labelling is not
claimed to be theirs.

* `GraphClassics.GracefulBipartite.card_edgeFinset`: `K_(m,n)` has `mn` edges.
* `GraphClassics.GracefulBipartite.control`: on `K_(2,2)` the labelling with right labels `j + 2`
  in place of `(j + 1) · 2` is not graceful.

`m, n ≥ 1` is assumed: `K_(m,0)` with `m ≥ 2` has no edges and so no graceful labelling.
-/

namespace GraphClassics.GracefulBipartite

open Finset SimpleGraph GraphClassics.Graceful

instance (m n : ℕ) : DecidableRel (completeBipartiteGraph (Fin m) (Fin n)).Adj := fun _ _ =>
  decidable_of_iff _ (Iff.of_eq (completeBipartiteGraph_adj _ _ _ _).symm)

/-- The edge `{inl i, inr j}`. -/
def edgeOf (m n : ℕ) (p : Fin m × Fin n) : Sym2 (Fin m ⊕ Fin n) := s(Sum.inl p.1, Sum.inr p.2)

lemma edgeOf_injective (m n : ℕ) : Function.Injective (edgeOf m n) := by
  rintro ⟨i, j⟩ ⟨i', j'⟩ h
  rw [edgeOf, edgeOf, Sym2.eq_iff] at h
  rcases h with ⟨h1, h2⟩ | ⟨h1, -⟩
  · exact Prod.ext (Sum.inl_injective h1) (Sum.inr_injective h2)
  · exact absurd h1 Sum.inl_ne_inr

lemma edgeFinset_eq (m n : ℕ) :
    (completeBipartiteGraph (Fin m) (Fin n)).edgeFinset = univ.image (edgeOf m n) := by
  ext e
  induction e using Sym2.ind with
  | h a b =>
  rw [mem_edgeFinset, mem_edgeSet, completeBipartiteGraph_adj, mem_image]
  constructor
  · rintro (⟨ha, hb⟩ | ⟨ha, hb⟩)
    · obtain ⟨i, rfl⟩ := Sum.isLeft_iff.mp ha
      obtain ⟨j, rfl⟩ := Sum.isRight_iff.mp hb
      exact ⟨(i, j), mem_univ _, rfl⟩
    · obtain ⟨i, rfl⟩ := Sum.isLeft_iff.mp hb
      obtain ⟨j, rfl⟩ := Sum.isRight_iff.mp ha
      exact ⟨(i, j), mem_univ _, Sym2.eq_swap⟩
  · rintro ⟨⟨i, j⟩, -, h⟩
    rw [edgeOf, Sym2.eq_iff] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · left; exact ⟨rfl, rfl⟩
    · right; exact ⟨rfl, rfl⟩

/-- **`K_(m,n)` has `mn` edges.** -/
theorem card_edgeFinset (m n : ℕ) :
    #(completeBipartiteGraph (Fin m) (Fin n)).edgeFinset = m * n := by
  rw [edgeFinset_eq, card_image_of_injective _ (edgeOf_injective m n), card_univ,
    Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]

/-- The labelling: `i` on the left, `(j + 1) m` on the right. -/
def label (m n : ℕ) : Fin m ⊕ Fin n → ℕ :=
  Sum.elim (fun i => i.val) (fun j => (j.val + 1) * m)

lemma gap_edgeOf (m n : ℕ) (p : Fin m × Fin n) :
    gap (label m n) (edgeOf m n p) = (p.2.val + 1) * m - p.1.val := by
  change p.1.val - (p.2.val + 1) * m + ((p.2.val + 1) * m - p.1.val) = _
  have := p.1.isLt
  have : m ≤ (p.2.val + 1) * m := Nat.le_mul_of_pos_left m (Nat.succ_pos _)
  omega

/-- **Rosa, Golomb: `K_(m,n)` is graceful** (`m, n ≥ 1`). -/
theorem graceful {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    IsGraceful (completeBipartiteGraph (Fin m) (Fin n)) (label m n) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro (i | j) (i' | j') h
    · exact congrArg Sum.inl (Fin.ext h)
    · change i.val = (j'.val + 1) * m at h
      have := i.isLt
      have : m ≤ (j'.val + 1) * m := Nat.le_mul_of_pos_left m (Nat.succ_pos _)
      omega
    · change (j.val + 1) * m = i'.val at h
      have := i'.isLt
      have : m ≤ (j.val + 1) * m := Nat.le_mul_of_pos_left m (Nat.succ_pos _)
      omega
    · change (j.val + 1) * m = (j'.val + 1) * m at h
      have := Nat.eq_of_mul_eq_mul_right hm h
      exact congrArg Sum.inr (Fin.ext (by omega))
  · rintro (i | j)
    · rw [card_edgeFinset]
      change i.val ≤ m * n
      have := i.isLt
      have : m ≤ m * n := Nat.le_mul_of_pos_right m hn
      omega
    · rw [card_edgeFinset]
      change (j.val + 1) * m ≤ m * n
      rw [Nat.mul_comm m n]
      exact Nat.mul_le_mul_right m j.isLt
  · intro e he e' he' h
    rw [← coe_edgeFinset, mem_coe, edgeFinset_eq, mem_image] at he he'
    obtain ⟨⟨i, j⟩, -, rfl⟩ := he
    obtain ⟨⟨i', j'⟩, -, rfl⟩ := he'
    rw [gap_edgeOf, gap_edgeOf] at h
    change (j.val + 1) * m - i.val = (j'.val + 1) * m - i'.val at h
    have := i.isLt
    have := i'.isLt
    have h1 : m ≤ (j.val + 1) * m := Nat.le_mul_of_pos_left m (Nat.succ_pos _)
    have h2 : m ≤ (j'.val + 1) * m := Nat.le_mul_of_pos_left m (Nat.succ_pos _)
    have hj : j = j' := by
      rcases lt_trichotomy j.val j'.val with hlt | heq | hgt
      · have : (j.val + 1) * m ≤ j'.val * m := Nat.mul_le_mul_right m (by omega)
        have : (j'.val + 1) * m = j'.val * m + m := Nat.succ_mul _ _
        omega
      · exact Fin.ext heq
      · have : (j'.val + 1) * m ≤ j.val * m := Nat.mul_le_mul_right m (by omega)
        have : (j.val + 1) * m = j.val * m + m := Nat.succ_mul _ _
        omega
    subst hj
    have hi : i = i' := Fin.ext (by omega)
    rw [hi]

/-- Control: on `K_(2,2)` the labels `0, 1` (left) and `2, 3` (right) give the edges `{0, 2}` and
`{1, 3}` the same gap, so they are not graceful. -/
theorem control :
    ¬ IsGraceful (completeBipartiteGraph (Fin 2) (Fin 2)) (Sum.elim (fun i => i.val)
      (fun j => j.val + 2)) := by
  rintro ⟨-, -, h⟩
  have h1 : edgeOf 2 2 (0, 0) ∈ (completeBipartiteGraph (Fin 2) (Fin 2)).edgeSet := by
    rw [← coe_edgeFinset, mem_coe, edgeFinset_eq]; exact mem_image_of_mem _ (mem_univ _)
  have h2 : edgeOf 2 2 (1, 1) ∈ (completeBipartiteGraph (Fin 2) (Fin 2)).edgeSet := by
    rw [← coe_edgeFinset, mem_coe, edgeFinset_eq]; exact mem_image_of_mem _ (mem_univ _)
  have := edgeOf_injective 2 2 (h h1 h2 rfl)
  revert this
  decide

end GraphClassics.GracefulBipartite
