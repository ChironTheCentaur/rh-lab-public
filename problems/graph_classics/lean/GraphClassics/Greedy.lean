import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Combinatorics.SimpleGraph.Finite

/-!
# Greedy colouring: `χ ≤ Δ + 1` and the Szekeres–Wilf degeneracy bound

* `SimpleGraph.colorable_succ_of_degenerate` (Szekeres–Wilf 1968): if every nonempty vertex set
  `S` contains a vertex with at most `k` neighbours in `S` (`G` is `k`-degenerate), then `G` is
  `(k + 1)`-colourable.
* `SimpleGraph.colorable_maxDegree_add_one`: every finite graph is `(Δ + 1)`-colourable.
* `SimpleGraph.chromaticNumber_le_maxDegree_add_one`: the same for `chromaticNumber`.

## Proof

Strong induction on `S`: colour `S` minus a vertex `v` of small degree in `S`, then give `v` a
colour not used on its at most `k` neighbours in `S`.
-/

set_option linter.unusedSectionVars false

namespace GraphClassics.Greedy

open Finset SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

lemma exists_proper_on (k : ℕ)
    (h : ∀ S : Finset V, S.Nonempty → ∃ v ∈ S, #(S.filter (G.Adj v)) ≤ k) (S : Finset V) :
    ∃ f : V → Fin (k + 1), ∀ x ∈ S, ∀ y ∈ S, G.Adj x y → f x ≠ f y := by
  induction S using Finset.strongInduction with
  | H S ih =>
  rcases S.eq_empty_or_nonempty with rfl | hS
  · exact ⟨fun _ => 0, by simp⟩
  obtain ⟨v, hv, hdeg⟩ := h S hS
  obtain ⟨f, hf⟩ := ih (S.erase v) (erase_ssubset hv)
  set used := (S.filter (G.Adj v)).image f
  have hused : #used < k + 1 := card_image_le.trans_lt (by omega)
  obtain ⟨c, hc⟩ : ∃ c, c ∉ used := by
    by_contra! hall
    have := card_le_card (fun x _ => hall x : (univ : Finset (Fin (k + 1))) ⊆ used)
    rw [card_univ, Fintype.card_fin] at this
    omega
  have hcy : ∀ y ∈ S, G.Adj v y → c ≠ f y := fun y hy hvy hcy =>
    hc (mem_image.mpr ⟨y, mem_filter.mpr ⟨hy, hvy⟩, hcy.symm⟩)
  refine ⟨Function.update f v c, fun x hx y hy hxy => ?_⟩
  by_cases hxv : x = v <;> by_cases hyv : y = v
  · subst hxv; subst hyv; exact absurd hxy (G.loopless.irrefl _)
  · subst hxv
    rw [Function.update_self, Function.update_of_ne hyv]
    exact hcy y hy hxy
  · subst hyv
    rw [Function.update_self, Function.update_of_ne hxv]
    exact (hcy x hx hxy.symm).symm
  · rw [Function.update_of_ne hxv, Function.update_of_ne hyv]
    exact hf x (mem_erase.mpr ⟨hxv, hx⟩) y (mem_erase.mpr ⟨hyv, hy⟩) hxy

end GraphClassics.Greedy

open GraphClassics.Greedy Finset in
/-- **Szekeres–Wilf**: a graph in which every nonempty vertex set `S` has a vertex with at most
`k` neighbours in `S` is `(k + 1)`-colourable. -/
theorem SimpleGraph.colorable_succ_of_degenerate {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ)
    (h : ∀ S : Finset V, S.Nonempty → ∃ v ∈ S, #(S.filter (G.Adj v)) ≤ k) :
    G.Colorable (k + 1) := by
  obtain ⟨f, hf⟩ := exists_proper_on G k h univ
  exact ⟨Coloring.mk f fun {x y} hxy => hf x (mem_univ _) y (mem_univ _) hxy⟩

open Finset in
/-- **Greedy colouring**: every finite graph is `(Δ + 1)`-colourable. -/
theorem SimpleGraph.colorable_maxDegree_add_one {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : G.Colorable (G.maxDegree + 1) := by
  classical
  refine G.colorable_succ_of_degenerate _ fun S hS => ?_
  obtain ⟨v, hv⟩ := hS
  refine ⟨v, hv, (card_le_card fun y hy => ?_).trans
    ((G.card_neighborFinset_eq_degree v).le.trans (G.degree_le_maxDegree v))⟩
  exact (G.mem_neighborFinset v y).mpr (mem_filter.mp hy).2

/-- **Greedy colouring**, chromatic number form: `χ(G) ≤ Δ(G) + 1`. -/
theorem SimpleGraph.chromaticNumber_le_maxDegree_add_one {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : G.chromaticNumber ≤ G.maxDegree + 1 := by
  exact_mod_cast G.colorable_maxDegree_add_one.chromaticNumber_le

open Finset in
/-- **Szekeres–Wilf**, subgraph form: a graph that is not `(k + 1)`-colourable has a nonempty
vertex set in which every vertex has more than `k` neighbours (a subgraph of minimum degree
`> k`). In particular `χ(G) ≤ 1 + max_H δ(H)` over induced subgraphs `H`. -/
theorem SimpleGraph.exists_forall_lt_card_neighbor_of_not_colorable {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ)
    (h : ¬ G.Colorable (k + 1)) :
    ∃ S : Finset V, S.Nonempty ∧ ∀ v ∈ S, k < #(S.filter (G.Adj v)) := by
  by_contra! hno
  exact h (G.colorable_succ_of_degenerate k hno)
