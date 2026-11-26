import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card

/-!
# Every digraph has a quasi-kernel

Every finite loopless digraph has an independent set `S` such that every vertex is in `S` or is
reached from `S` by a directed path of length at most two (Chvátal and Lovász 1974):
`GraphClassics.exists_quasiKernel`.

## Proof

Induction on the vertex set. Pick a vertex `v`, delete `v` and its out-neighbours, and take a
quasi-kernel `S'` of the rest. If some vertex of `S'` has an arc to `v`, then `S'` already
reaches `v` in one step and the out-neighbours of `v` in two. Otherwise `S' ∪ {v}` is
independent (no vertex of `S'` is an out-neighbour of `v`), and it reaches the out-neighbours of
`v` in one step.
-/

open Finset

namespace GraphClassics

variable {V : Type*} [DecidableEq V] (R : V → V → Prop) [DecidableRel R]

/-- The statement for the sub-digraph on `U`, with the middle vertex of a 2-path inside `U`. -/
lemma exists_quasiKernel_on (hirr : ∀ v, ¬ R v v) (U : Finset V) :
    ∃ S ⊆ U, (∀ a ∈ S, ∀ b ∈ S, ¬ R a b) ∧
      ∀ u ∈ U, u ∈ S ∨ (∃ s ∈ S, R s u) ∨ ∃ s ∈ S, ∃ w ∈ U, R s w ∧ R w u := by
  induction U using Finset.strongInduction with
  | H U ih =>
  rcases U.eq_empty_or_nonempty with rfl | ⟨v, hv⟩
  · exact ⟨∅, subset_refl _, by simp, by simp⟩
  set U' := U.filter fun u => u ≠ v ∧ ¬ R v u
  have hU' : U' ⊂ U := by
    refine ssubset_of_subset_of_ne (filter_subset _ _) fun h => ?_
    have : v ∈ U' := h ▸ hv
    exact (mem_filter.1 this).2.1 rfl
  obtain ⟨S', hS'U, hind, hcov⟩ := ih U' hU'
  have hS'U'' : S' ⊆ U := hS'U.trans hU'.subset
  by_cases hin : ∃ s ∈ S', R s v
  · obtain ⟨s, hs, hsv⟩ := hin
    refine ⟨S', hS'U'', hind, fun u hu => ?_⟩
    by_cases huU' : u ∈ U'
    · rcases hcov u huU' with h | ⟨t, ht, htu⟩ | ⟨t, ht, w, hw, htw, hwu⟩
      · exact Or.inl h
      · exact Or.inr (Or.inl ⟨t, ht, htu⟩)
      · exact Or.inr (Or.inr ⟨t, ht, w, hU'.subset hw, htw, hwu⟩)
    · have : u = v ∨ R v u := by
        by_contra hno
        push Not at hno
        exact huU' (mem_filter.2 ⟨hu, hno⟩)
      rcases this with rfl | hvu
      · exact Or.inr (Or.inl ⟨s, hs, hsv⟩)
      · exact Or.inr (Or.inr ⟨s, hs, v, hv, hsv, hvu⟩)
  · push Not at hin
    refine ⟨insert v S', insert_subset hv hS'U'', ?_, fun u hu => ?_⟩
    · intro a ha b hb
      rw [mem_insert] at ha hb
      rcases ha with ha | ha <;> rcases hb with hb | hb
      · subst ha; subst hb; exact hirr _
      · subst ha; exact (mem_filter.1 (hS'U hb)).2.2
      · subst hb; exact hin a ha
      · exact hind a ha b hb
    · by_cases huU' : u ∈ U'
      · rcases hcov u huU' with h | ⟨t, ht, htu⟩ | ⟨t, ht, w, hw, htw, hwu⟩
        · exact Or.inl (mem_insert_of_mem h)
        · exact Or.inr (Or.inl ⟨t, mem_insert_of_mem ht, htu⟩)
        · exact Or.inr (Or.inr ⟨t, mem_insert_of_mem ht, w, hU'.subset hw, htw, hwu⟩)
      · have : u = v ∨ R v u := by
          by_contra hno
          push Not at hno
          exact huU' (mem_filter.2 ⟨hu, hno⟩)
        rcases this with rfl | hvu
        · exact Or.inl (mem_insert_self _ _)
        · exact Or.inr (Or.inl ⟨v, mem_insert_self _ _, hvu⟩)

/-- **Chvátal–Lovász**: every finite loopless digraph has a quasi-kernel, an independent set `S`
from which every vertex outside `S` is reached by a directed path of length one or two. -/
theorem exists_quasiKernel [Fintype V] (hirr : ∀ v, ¬ R v v) :
    ∃ S : Finset V, (∀ a ∈ S, ∀ b ∈ S, ¬ R a b) ∧
      ∀ u, u ∈ S ∨ (∃ s ∈ S, R s u) ∨ ∃ s ∈ S, ∃ w, R s w ∧ R w u := by
  obtain ⟨S, -, hind, hcov⟩ := exists_quasiKernel_on R hirr univ
  refine ⟨S, hind, fun u => ?_⟩
  rcases hcov u (mem_univ u) with h | h | ⟨s, hs, w, -, hsw, hwu⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr ⟨s, hs, w, hsw, hwu⟩)

end GraphClassics
