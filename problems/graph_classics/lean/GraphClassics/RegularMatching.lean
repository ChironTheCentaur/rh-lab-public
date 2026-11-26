import Mathlib.Combinatorics.SimpleGraph.Hall
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Regular bipartite graphs have perfect matchings

* `SimpleGraph.card_le_card_biUnion_neighborFinset_of_isRegularOfDegree`: in a `k`-regular
  finite graph with `k ≥ 1`, every vertex set has at least as many neighbours as elements
  (Hall's condition).
* `SimpleGraph.exists_isPerfectMatching_of_isRegularOfDegree_of_isBipartiteWith` (**Kőnig 1916**):
  a finite `k`-regular bipartite graph with `k ≥ 1` has a perfect matching.

## Proof

Count the edges between `S` and its neighbourhood `N(S)`: each vertex of `S` has all `k` of its
edges there, and each vertex of `N(S)` has at most `k`. So `k |S| ≤ k |N(S)|`. Then apply
Mathlib's Hall theorem for bipartite graphs.
-/

open Finset in
/-- In a `k`-regular finite graph with `k ≥ 1`, every finite set of vertices has at least as many
neighbours as elements. -/
theorem SimpleGraph.card_le_card_biUnion_neighborFinset_of_isRegularOfDegree {V : Type*}
    [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ} (hk : 0 < k)
    (hreg : G.IsRegularOfDegree k) (S : Finset V) :
    #S ≤ #(S.biUnion (fun v => G.neighborFinset v)) := by
  set T := S.biUnion (fun v => G.neighborFinset v)
  have hdc := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := S) (t := T) (r := G.Adj)
  have habove : ∀ a ∈ S, #(T.bipartiteAbove G.Adj a) = k := fun a ha => by
    have : T.bipartiteAbove G.Adj a = G.neighborFinset a := by
      ext b
      simp only [bipartiteAbove, mem_filter, mem_neighborFinset, T, mem_biUnion]
      exact ⟨fun h => h.2, fun h => ⟨⟨a, ha, h⟩, h⟩⟩
    rw [this, card_neighborFinset_eq_degree, hreg a]
  have hbelow : ∀ b ∈ T, #(S.bipartiteBelow G.Adj b) ≤ k := fun b _ => by
    rw [← hreg b, ← card_neighborFinset_eq_degree]
    refine card_le_card fun a ha => ?_
    rw [bipartiteBelow, mem_filter] at ha
    exact (mem_neighborFinset _ _ _).mpr ha.2.symm
  rw [sum_congr rfl habove, sum_const, smul_eq_mul] at hdc
  have := hdc.le.trans (sum_le_sum hbelow)
  rw [sum_const, smul_eq_mul] at this
  rw [mul_comm #S, mul_comm #T] at this
  exact Nat.le_of_mul_le_mul_left this hk

open Finset in
/-- **Kőnig's theorem on regular bipartite graphs**: a finite `k`-regular bipartite graph with
`k ≥ 1` has a perfect matching. -/
theorem SimpleGraph.exists_isPerfectMatching_of_isRegularOfDegree_of_isBipartiteWith {V : Type*}
    [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ} (hk : 0 < k)
    (hreg : G.IsRegularOfDegree k) {p₁ p₂ : Set V} (hb : G.IsBipartiteWith p₁ p₂) :
    ∃ M : G.Subgraph, M.IsPerfectMatching := by
  classical
  refine G.exists_isPerfectMatching_of_forall_ncard_le hb fun s => ?_
  have hS := G.card_le_card_biUnion_neighborFinset_of_isRegularOfDegree hk hreg s.toFinset
  have h1 : s.ncard = #s.toFinset := Set.ncard_eq_toFinset_card' s
  have h2 : (⋃ x ∈ s, G.neighborSet x) = ↑(s.toFinset.biUnion (fun v => G.neighborFinset v)) := by
    ext y
    simp
  rw [h1, h2, Set.ncard_coe_finset]
  exact hS
