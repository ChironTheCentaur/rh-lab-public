import GraphClassics.PerfectClasses

/-!
# Interval graphs and split graphs are chordal

* An interval graph (vertices are intervals `[l v, r v]` of a linear order, adjacent when they
  meet) is chordal (`GraphClassics.IntervalSplit.isChordal_intervalGraph`), hence perfect
  (Hajós 1957; Lekkerkerker–Boland 1962).
* A split graph (a clique and an independent set covering the vertices) and its complement are
  chordal (`GraphClassics.IntervalSplit.isChordal_of_isSplit`,
  `GraphClassics.IntervalSplit.isChordal_compl_of_isSplit`; the easy direction of
  Földes–Hammer 1977), hence perfect.

## Proof

Both use the Fulkerson–Gross criterion of `GraphClassics.Chordal`: every nonempty finite vertex
set has a simplicial vertex. In an interval graph, the interval in `U` with the smallest right end
`r v` is simplicial: its neighbours in `U` all contain the point `r v`. In a split graph, a vertex
of `U` off the clique has all its neighbours in the clique; if there is none, `U` is a clique.
-/

set_option linter.unusedSectionVars false

open Finset GraphClassics.Chordal

namespace GraphClassics.IntervalSplit

/-- The interval graph of the intervals `[l v, r v]`: distinct vertices are adjacent when their
intervals meet. -/
def intervalGraph {V α : Type*} [LinearOrder α] (l r : V → α) : SimpleGraph V where
  Adj u v := u ≠ v ∧ l u ≤ r v ∧ l v ≤ r u
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- **Interval graphs are chordal.** -/
theorem isChordal_intervalGraph {V α : Type*} [LinearOrder α] (l r : V → α) :
    IsChordal (intervalGraph l r) := by
  classical
  rw [SimpleGraph.isChordal_iff_forall_exists_simplicial]
  intro U hU
  obtain ⟨v, hv, hmin⟩ := exists_min_image U r hU
  refine ⟨v, hv, fun x hx y hy hvx hvy hxy => ⟨hxy, ?_, ?_⟩⟩
  · exact hvx.2.2.trans (hmin y hy)
  · exact hvy.2.2.trans (hmin x hx)

/-- **Interval graphs are perfect.** -/
theorem isPerfect_intervalGraph {V α : Type*} [Fintype V] [DecidableEq V] [LinearOrder α]
    (l r : V → α) : GraphClassics.Perfect.IsPerfect (intervalGraph l r) :=
  GraphClassics.PerfectClasses.isPerfect_of_isChordal (isChordal_intervalGraph l r)

/-- `G` is a split graph: some clique's complement is independent. -/
def IsSplit {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ K : Set V, G.IsClique K ∧ G.IsIndepSet Kᶜ

/-- **Split graphs are chordal.** -/
theorem isChordal_of_isSplit {V : Type*} {G : SimpleGraph V} (hG : IsSplit G) : IsChordal G := by
  classical
  obtain ⟨K, hK, hI⟩ := hG
  rw [SimpleGraph.isChordal_iff_forall_exists_simplicial]
  intro U hU
  by_cases hout : ∃ v ∈ U, v ∉ K
  · obtain ⟨v, hv, hvK⟩ := hout
    refine ⟨v, hv, fun x _ y _ hvx hvy hxy => ?_⟩
    have hxK : x ∈ K := by
      by_contra hx
      exact hI hvK hx hvx.ne hvx
    have hyK : y ∈ K := by
      by_contra hy
      exact hI hvK hy hvy.ne hvy
    exact hK hxK hyK hxy
  · push Not at hout
    obtain ⟨v, hv⟩ := hU
    exact ⟨v, hv, fun x hx y hy _ _ hxy => hK (hout x hx) (hout y hy) hxy⟩

/-- The complement of a split graph is split. -/
lemma isSplit_compl {V : Type*} {G : SimpleGraph V} (hG : IsSplit G) : IsSplit Gᶜ := by
  obtain ⟨K, hK, hI⟩ := hG
  refine ⟨Kᶜ, fun x hx y hy hxy => ⟨hxy, hI hx hy hxy⟩, fun x hx y hy hxy h => ?_⟩
  rw [compl_compl] at hx hy
  exact h.2 (hK hx hy hxy)

/-- **Complements of split graphs are chordal** (the easy direction of Földes–Hammer). -/
theorem isChordal_compl_of_isSplit {V : Type*} {G : SimpleGraph V} (hG : IsSplit G) :
    IsChordal Gᶜ :=
  isChordal_of_isSplit (isSplit_compl hG)

/-- **Split graphs are perfect.** -/
theorem isPerfect_of_isSplit {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (hG : IsSplit G) : GraphClassics.Perfect.IsPerfect G :=
  GraphClassics.PerfectClasses.isPerfect_of_isChordal (isChordal_of_isSplit hG)

end GraphClassics.IntervalSplit
