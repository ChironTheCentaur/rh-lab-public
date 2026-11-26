import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sigma
import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-!
# Counting cyclic triangles in a tournament

In a tournament on `n` vertices with out-degrees `s v`, the number of cyclic triangles is
`C(n, 3) - ∑ v, C(s v, 2)` (Kendall and Babington Smith 1940; Moon, *Topics on Tournaments*):
`card_cyclic_triples_add_sum_choose_two`.

A 3-set `T` is a cyclic triangle when every vertex of `T` has an in-neighbour in `T`.

## Proof

A 3-set that is not cyclic has a vertex beating the other two, and only one (two such vertices
would beat each other). So `(v, P)` with `P` a pair of out-neighbours of `v` corresponds to exactly
one non-cyclic 3-set `{v} ∪ P`, and there are `∑ v, C(s v, 2)` such pairs.
-/

open Finset

/-- **Kendall–Babington Smith**: in a tournament, (cyclic triangles) `+ ∑ v, C(outdeg v, 2)`
`= C(n, 3)`. -/
theorem card_cyclic_triples_add_sum_choose_two {V : Type*} [Fintype V] [DecidableEq V]
    (R : V → V → Prop) [DecidableRel R] (hasymm : ∀ x y, R x y → ¬ R y x)
    (htot : ∀ x y, x ≠ y → R x y ∨ R y x) :
    #{T ∈ powersetCard 3 (univ : Finset V) | ∀ x ∈ T, ∃ y ∈ T, R y x} +
      ∑ v, (#{w | R v w}).choose 2 = (Fintype.card V).choose 3 := by
  have hirr : ∀ x, ¬ R x x := fun x h => hasymm x x h h
  let out : V → Finset V := fun v => univ.filter fun w => R v w
  let S := (univ : Finset V).sigma fun v => powersetCard 2 (out v)
  have hS : ∑ v, (#{w | R v w}).choose 2 = #S := by
    rw [card_sigma]
    refine sum_congr rfl fun v _ => ?_
    rw [card_powersetCard]
  have hvP : ∀ p ∈ S, p.1 ∉ p.2 := by
    rintro ⟨v, P⟩ hp hv
    simp only [S, mem_sigma, mem_univ, true_and, mem_powersetCard, out] at hp
    have := hp.1 hv
    simp only [mem_filter, mem_univ, true_and] at this
    exact hirr v this
  have hbij : #S = #{T ∈ powersetCard 3 (univ : Finset V) | ¬ ∀ x ∈ T, ∃ y ∈ T, R y x} := by
    refine card_bij (fun p _ => insert p.1 p.2) ?_ ?_ ?_
    · rintro ⟨v, P⟩ hp
      have hv := hvP _ hp
      simp only [S, mem_sigma, mem_univ, true_and, mem_powersetCard, out] at hp hv
      simp only [mem_filter, mem_powersetCard, subset_univ, true_and, card_insert_of_notMem hv,
        hp.2]
      push Not
      refine ⟨v, mem_insert_self v P, fun y hy hyv => ?_⟩
      rcases mem_insert.1 hy with rfl | hy
      · exact hirr y hyv
      · have := hp.1 hy
        simp only [mem_filter, mem_univ, true_and] at this
        exact hasymm _ _ this hyv
    · rintro ⟨v, P⟩ hp ⟨v', P'⟩ hp' heq
      have hv := hvP _ hp
      have hv' := hvP _ hp'
      simp only [S, mem_sigma, mem_univ, true_and, mem_powersetCard, out] at hp hp' hv hv' heq
      have hvv : v = v' := by
        by_contra hne
        have h1 : v' ∈ P := by
          have : v' ∈ insert v P := heq ▸ mem_insert_self v' P'
          exact (mem_insert.1 this).resolve_left (Ne.symm hne)
        have h2 : v ∈ P' := by
          have : v ∈ insert v' P' := heq ▸ mem_insert_self v P
          exact (mem_insert.1 this).resolve_left hne
        have r1 := hp.1 h1
        have r2 := hp'.1 h2
        simp only [mem_filter, mem_univ, true_and] at r1 r2
        exact hasymm _ _ r1 r2
      subst hvv
      have : P = P' := by
        rw [← erase_insert hv, ← erase_insert hv', heq]
      subst this
      rfl
    · intro T hT
      simp only [mem_filter, mem_powersetCard, subset_univ, true_and] at hT
      obtain ⟨hT3, hsrc⟩ := hT
      push Not at hsrc
      obtain ⟨x, hx, hxs⟩ := hsrc
      refine ⟨⟨x, T.erase x⟩, ?_, insert_erase hx⟩
      simp only [S, mem_sigma, mem_univ, true_and, mem_powersetCard, out, card_erase_of_mem hx,
        hT3]
      refine ⟨fun y hy => ?_, trivial⟩
      simp only [mem_filter, mem_univ, true_and]
      obtain ⟨hyx, hyT⟩ := mem_erase.1 hy
      exact (htot x y (Ne.symm hyx)).resolve_right (hxs y hyT)
  rw [hS, hbij, card_filter_add_card_filter_not, card_powersetCard, card_univ]
