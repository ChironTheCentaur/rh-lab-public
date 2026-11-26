import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-!
# The Caro–Wei bound

Every finite graph has an independent set of size at least `∑_v 1 / (deg v + 1)`
(Caro 1979, Wei 1981). With `deg v ≤ d` for all `v` this gives `α(G) ≥ n / (d + 1)`.

* `SimpleGraph.exists_isIndepSet_sum_inv_degree_le`: an independent finset `s` with
  `∑_v 1 / (deg v + 1) ≤ #s` (sum in `ℚ`).
* `SimpleGraph.sum_inv_degree_le_indepNum`: the same with `indepNum`.

## Proof

Strong induction on a vertex set `S`, with degrees taken inside `S`. Pick `v ∈ S` of least degree
in `S`, put `v` in the independent set and delete `v` with its neighbours (`N`, of size
`deg_S v + 1`). Each vertex of `N` has degree at least `deg_S v`, so `N` contributes at most `1`
to the sum; the other vertices only lose neighbours, so their terms only grow.
-/

set_option linter.unusedSectionVars false

namespace GraphClassics.CaroWei

open Finset SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

lemma exists_indep (S : Finset V) :
    ∃ I ⊆ S, G.IsIndepSet (I : Set V) ∧
      ∑ u ∈ S, (1 : ℚ) / (#(S.filter (G.Adj u)) + 1) ≤ #I := by
  induction S using Finset.strongInduction with
  | H S ih =>
  rcases S.eq_empty_or_nonempty with rfl | hS
  · exact ⟨∅, empty_subset _, by simp, by simp⟩
  obtain ⟨v, hv, hmin⟩ := S.exists_min_image (fun u => #(S.filter (G.Adj u))) hS
  set N := insert v (S.filter (G.Adj v)) with hN
  have hNS : N ⊆ S := insert_subset hv (filter_subset _ _)
  obtain ⟨I', hI'S, hI'ind, hI'sum⟩ := ih _ (sdiff_ssubset hNS (insert_nonempty _ _))
  have hoff : ∀ y ∈ I', y ∉ N := fun y hy => (mem_sdiff.mp (hI'S hy)).2
  have hvI' : v ∉ I' := fun h => hoff v h (mem_insert_self _ _)
  have hnadj : ∀ y ∈ I', ¬ G.Adj v y := fun y hy h =>
    hoff y hy (mem_insert_of_mem (mem_filter.mpr ⟨(mem_sdiff.mp (hI'S hy)).1, h⟩))
  refine ⟨insert v I', insert_subset hv (hI'S.trans sdiff_subset), ?_, ?_⟩
  · intro x hx y hy hxy
    simp only [coe_insert, Set.mem_insert_iff, mem_coe] at hx hy
    rcases hx with rfl | hx <;> rcases hy with rfl | hy
    · exact absurd rfl hxy
    · exact hnadj y hy
    · exact fun h => hnadj x hx h.symm
    · exact hI'ind hx hy hxy
  · rw [card_insert_of_notMem hvI', Nat.cast_add, Nat.cast_one, ← sum_sdiff hNS]
    gcongr ?_ + ?_
    · calc ∑ u ∈ S \ N, (1 : ℚ) / (#(S.filter (G.Adj u)) + 1)
          ≤ ∑ u ∈ S \ N, (1 : ℚ) / (#((S \ N).filter (G.Adj u)) + 1) := by
            refine sum_le_sum fun u _ => ?_
            refine one_div_le_one_div_of_le (by positivity) (add_le_add_left ?_ 1)
            exact_mod_cast card_le_card (filter_subset_filter _ sdiff_subset)
        _ ≤ #I' := hI'sum
    · calc ∑ u ∈ N, (1 : ℚ) / (#(S.filter (G.Adj u)) + 1)
          ≤ ∑ _u ∈ N, (1 : ℚ) / (#(S.filter (G.Adj v)) + 1) := by
            refine sum_le_sum fun u hu => ?_
            refine one_div_le_one_div_of_le (by positivity) (add_le_add_left ?_ 1)
            exact_mod_cast hmin u (hNS hu)
        _ = #N * ((1 : ℚ) / (#(S.filter (G.Adj v)) + 1)) := by rw [sum_const, nsmul_eq_mul]
        _ ≤ 1 := by
            have : #N ≤ #(S.filter (G.Adj v)) + 1 := card_insert_le _ _
            rw [mul_one_div, div_le_one (by positivity)]
            exact_mod_cast this

end GraphClassics.CaroWei

open GraphClassics.CaroWei Finset in
/-- **Caro–Wei**: a finite graph has an independent set of size at least `∑_v 1 / (deg v + 1)`. -/
theorem SimpleGraph.exists_isIndepSet_sum_inv_degree_le {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∃ s : Finset V, G.IsIndepSet (s : Set V) ∧ ∑ v, (1 : ℚ) / (G.degree v + 1) ≤ #s := by
  classical
  obtain ⟨I, -, hI, hsum⟩ := exists_indep G univ
  refine ⟨I, hI, le_of_eq_of_le (sum_congr rfl fun v _ => ?_) hsum⟩
  rw [← card_neighborFinset_eq_degree, neighborFinset_eq_filter]

/-- **Caro–Wei**, `indepNum` form: `∑_v 1 / (deg v + 1) ≤ α(G)`. -/
theorem SimpleGraph.sum_inv_degree_le_indepNum {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∑ v, (1 : ℚ) / (G.degree v + 1) ≤ G.indepNum := by
  obtain ⟨s, hs, hsum⟩ := G.exists_isIndepSet_sum_inv_degree_le
  exact hsum.trans (by exact_mod_cast hs.card_le_indepNum)

open Finset in
/-- **Turán's theorem, independence form** (via Caro–Wei and Cauchy–Schwarz): a graph with `n`
vertices and `e` edges has `α(G) (2e + n) ≥ n²`, i.e. `α(G) ≥ n / (d̄ + 1)` for the average
degree `d̄`. -/
theorem SimpleGraph.sq_card_le_indepNum_mul {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    Fintype.card V ^ 2 ≤ G.indepNum * (2 * #G.edgeFinset + Fintype.card V) := by
  classical
  rcases Nat.eq_zero_or_pos (Fintype.card V) with h0 | hpos
  · simp [h0]
  have hg : ∀ v ∈ (univ : Finset V), (0 : ℚ) < G.degree v + 1 := fun v _ => by positivity
  have htitu := sq_sum_div_le_sum_sq_div univ (fun _ => (1 : ℚ)) hg
  simp only [one_pow, sum_const, card_univ, nsmul_eq_mul, mul_one] at htitu
  have hsum : ∑ v, ((G.degree v : ℚ) + 1) = 2 * #G.edgeFinset + Fintype.card V := by
    rw [sum_add_distrib, ← Nat.cast_sum, G.sum_degrees_eq_twice_card_edges]
    simp
  rw [hsum] at htitu
  have hpos' : (0 : ℚ) < 2 * #G.edgeFinset + Fintype.card V := by positivity
  have := htitu.trans G.sum_inv_degree_le_indepNum
  rw [div_le_iff₀ hpos'] at this
  exact_mod_cast this
