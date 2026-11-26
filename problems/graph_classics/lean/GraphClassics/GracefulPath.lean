import GraphClassics.Graceful
import Mathlib.Combinatorics.SimpleGraph.Hasse

/-!
# Paths are graceful

Mathlib's path `pathGraph n` on `0, 1, …, n − 1` has `n − 1` edges and the graceful labelling
`0, n − 1, 1, n − 2, 2, …` (vertex `i` gets `i / 2` if `i` is even and `n − 1 − (i − 1) / 2` if
`i` is odd): `GraphClassics.GracefulPath.graceful`, in the sense of
`GraphClassics.Graceful.IsGraceful`. The edge `{i, i + 1}` gets the gap `n − 1 − i`. That every path
is graceful is credited to A. Rosa (1967) by the Wikipedia article "Graceful labeling", read
2026-10-14; Rosa's paper was not checked, and this labelling is not claimed to be his.

* `GraphClassics.GracefulPath.card_edgeFinset`: `pathGraph n` has `n − 1` edges.
* `GraphClassics.GracefulPath.gap_label`: the edge `{i, i + 1}` has gap `n − 1 − i`.
* `GraphClassics.GracefulPath.control`: the labelling `i ↦ i` of the path on 4 vertices is not
  graceful (all three gaps are 1).
-/

namespace GraphClassics.GracefulPath

open Finset SimpleGraph GraphClassics.Graceful

instance (n : ℕ) : DecidableRel (pathGraph n).Adj := fun _ _ =>
  decidable_of_iff _ pathGraph_adj.symm

/-- The smaller end of an edge, as a number. -/
def low {n : ℕ} : Sym2 (Fin n) → ℕ :=
  Sym2.lift ⟨fun a b => min a.val b.val, fun _ _ => min_comm _ _⟩

/-- An edge of the path is determined by its smaller end. -/
lemma eq_of_low_eq {n : ℕ} {e e' : Sym2 (Fin n)} (he : e ∈ (pathGraph n).edgeSet)
    (he' : e' ∈ (pathGraph n).edgeSet) (h : low e = low e') : e = e' := by
  induction e using Sym2.ind with
  | h a b =>
  induction e' using Sym2.ind with
  | h c d =>
  rw [mem_edgeSet, pathGraph_adj] at he he'
  change min a.val b.val = min c.val d.val at h
  rw [Sym2.eq_iff]
  rcases he with he | he <;> rcases he' with he' | he'
  · left; exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩
  · right; exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩
  · right; exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩
  · left; exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩

/-- **The path has `n − 1` edges.** -/
theorem card_edgeFinset (n : ℕ) : #(pathGraph n).edgeFinset = n - 1 := by
  have himg : (pathGraph n).edgeFinset.image low = range (n - 1) := by
    ext k
    rw [mem_image, mem_range]
    constructor
    · rintro ⟨e, he, rfl⟩
      induction e using Sym2.ind with
      | h a b =>
      rw [mem_edgeFinset, mem_edgeSet, pathGraph_adj] at he
      change min a.val b.val < n - 1
      have := a.isLt
      have := b.isLt
      omega
    · intro hk
      refine ⟨s(⟨k, by omega⟩, ⟨k + 1, by omega⟩), ?_, ?_⟩
      · rw [mem_edgeFinset, mem_edgeSet, pathGraph_adj]; left; rfl
      · change min k (k + 1) = k; omega
  rw [← card_range (n - 1), ← himg, card_image_of_injOn]
  intro e he e' he' h
  exact eq_of_low_eq (mem_edgeFinset.mp he) (mem_edgeFinset.mp he') h

/-- The labelling `0, n − 1, 1, n − 2, 2, …`. -/
def label (n : ℕ) (i : Fin n) : ℕ :=
  if i.val % 2 = 0 then i.val / 2 else n - 1 - (i.val - 1) / 2

/-- **The gap of the edge `{i, i + 1}` is `n − 1 − i`.** -/
theorem gap_label {n : ℕ} {e : Sym2 (Fin n)} (he : e ∈ (pathGraph n).edgeSet) :
    gap (label n) e = n - 1 - low e := by
  induction e using Sym2.ind with
  | h a b =>
  rw [mem_edgeSet, pathGraph_adj] at he
  have ha := a.isLt
  have hb := b.isLt
  change label n a - label n b + (label n b - label n a) = n - 1 - min a.val b.val
  unfold label
  split_ifs <;> omega

/-- **Every path is graceful.** -/
theorem graceful (n : ℕ) : IsGraceful (pathGraph n) (label n) := by
  refine ⟨?_, ?_, ?_⟩
  · intro a b h
    have ha := a.isLt
    have hb := b.isLt
    unfold label at h
    apply Fin.ext
    split_ifs at h <;> omega
  · intro v
    rw [card_edgeFinset]
    have := v.isLt
    unfold label
    split_ifs <;> omega
  · intro e he e' he' h
    rw [gap_label he, gap_label he'] at h
    apply eq_of_low_eq he he'
    have hlow : ∀ x ∈ (pathGraph n).edgeSet, low x < n - 1 := by
      intro x hx
      induction x using Sym2.ind with
      | h a b =>
      rw [mem_edgeSet, pathGraph_adj] at hx
      change min a.val b.val < n - 1
      have := a.isLt
      have := b.isLt
      omega
    have := hlow e he
    have := hlow e' he'
    omega

/-- Control: the labelling `i ↦ i` of the path on 4 vertices is not graceful. -/
theorem control : ¬ IsGraceful (pathGraph 4) (fun i => i.val) := by
  rintro ⟨-, -, h⟩
  have h01 : s((0 : Fin 4), 1) ∈ (pathGraph 4).edgeSet := by
    rw [mem_edgeSet, pathGraph_adj]; decide
  have h12 : s((1 : Fin 4), 2) ∈ (pathGraph 4).edgeSet := by
    rw [mem_edgeSet, pathGraph_adj]; decide
  have := h h01 h12 rfl
  rw [Sym2.eq_iff] at this
  revert this
  decide

end GraphClassics.GracefulPath
