import GraphClassics.OreConnected

/-!
# Under Ore's `n + 1` condition every edge lies on a Hamiltonian cycle

If `G` has at least three vertices and `deg u + deg v ≥ n + 1` for every pair of distinct
non-adjacent vertices, then every edge of `G` lies on a Hamiltonian cycle (Kronk 1969, as a
consequence of Ore's Hamiltonian-connectedness theorem):
`SimpleGraph.exists_isHamiltonianCycle_mem_edges_of_ore_add_one`.

## Proof

For an edge `xy`, take a Hamiltonian path from `y` to `x`
(`SimpleGraph.exists_isHamiltonian_walk_of_ore_add_one`) and close it with the edge `xy`. The path
has length `n - 1 ≥ 2`, so it does not itself use the edge `xy`, and the closed walk is a cycle.
-/

open Finset

/-- **Kronk's corollary of Ore's theorem**: with at least three vertices and
`deg u + deg v ≥ n + 1` for distinct non-adjacent `u, v`, every edge lies on a Hamiltonian
cycle. -/
theorem SimpleGraph.exists_isHamiltonianCycle_mem_edges_of_ore_add_one {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (hn : 3 ≤ Fintype.card V)
    (hore : ∀ u v, u ≠ v → ¬ G.Adj u v → Fintype.card V + 1 ≤ G.degree u + G.degree v)
    {x y : V} (hxy : G.Adj x y) :
    ∃ c : G.Walk x x, c.IsHamiltonianCycle ∧ s(x, y) ∈ c.edges := by
  obtain ⟨p, hp⟩ := G.exists_isHamiltonian_walk_of_ore_add_one hore hxy.ne.symm
  refine ⟨.cons hxy p, ?_, by simp⟩
  rw [SimpleGraph.Walk.isHamiltonianCycle_isCycle_and_isHamiltonian_tail]
  refine ⟨(SimpleGraph.Walk.cons_isCycle_iff p hxy).2 ⟨hp.isPath, fun he => ?_⟩, ?_⟩
  · rw [Sym2.eq_swap] at he
    have h1 := hp.isPath.length_eq_one_of_mem_edges he
    have h2 := hp.length_eq
    omega
  · simpa using hp
