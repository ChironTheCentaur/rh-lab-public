import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Max

/-!
# Landau's king theorem

In a finite nonempty tournament (an irreflexive relation `R` with `R x y ∨ R y x` for `x ≠ y`)
some vertex `k` reaches every other vertex in at most two steps (Landau 1953):
`exists_king_of_tournament`. In fact every vertex of maximum out-degree is a king.

## Proof

Let `k` have the most out-neighbours. If `y ≠ k` is not reached in two steps, then `y` beats `k`
and every out-neighbour of `k`, so `y` has more out-neighbours than `k`.
-/

open Finset in
/-- **Landau's king theorem**: a finite nonempty tournament has a vertex from which every other
vertex is reachable by a path of length one or two. -/
theorem exists_king_of_tournament {α : Type*} [Fintype α] [Nonempty α] (R : α → α → Prop)
    (hirr : ∀ x, ¬ R x x) (htot : ∀ x y, x ≠ y → R x y ∨ R y x) :
    ∃ k, ∀ y, y ≠ k → R k y ∨ ∃ z, R k z ∧ R z y := by
  classical
  obtain ⟨k, -, hk⟩ := exists_max_image univ (fun x => #(univ.filter (R x))) univ_nonempty
  refine ⟨k, fun y hyk => ?_⟩
  by_contra! h
  obtain ⟨hky, hz⟩ := h
  have hyk' : R y k := (htot k y hyk.symm).resolve_left hky
  have hsub : insert k (univ.filter (R k)) ⊆ univ.filter (R y) := by
    intro z hz'
    rw [mem_filter]
    refine ⟨mem_univ _, ?_⟩
    rcases mem_insert.mp hz' with rfl | hz'
    · exact hyk'
    · have hkz := (mem_filter.mp hz').2
      have hzy : z ≠ y := fun h => hky (h ▸ hkz)
      exact (htot z y hzy).resolve_left (hz z hkz)
  have hnot : k ∉ univ.filter (R k) := fun h => hirr k (mem_filter.mp h).2
  have := card_le_card hsub
  rw [card_insert_of_notMem hnot] at this
  have := hk y (mem_univ _)
  omega
