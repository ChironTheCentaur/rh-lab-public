import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# A tree has at least as many leaves as its maximum degree

`GraphClassics.TreeLeaves.maxDegree_le_card_leaves`: a finite tree with at least two vertices has
at least `Δ` vertices of degree one, where `Δ` is Mathlib's `maxDegree`. (The star `K_{1,Δ}` shows
this is sharp.) `GraphClassics.TreeLeaves.card_leaves_eq` gives the exact count
`#leaves = 2 + Σ_{deg v ≥ 2} (deg v - 2)`.

## Proof

The handshake lemma and `|E| = n - 1` give `Σ_v deg v = 2n - 2`. Every vertex has degree at least
one, so splitting the sum into leaves and the rest gives the exact count, and a vertex of degree `Δ`
contributes `Δ - 2` to it when it is not a leaf.
-/

open Finset SimpleGraph

namespace GraphClassics.TreeLeaves

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- **Leaf count of a tree**: `#leaves = 2 + Σ_{v not a leaf} (deg v - 2)`. -/
theorem card_leaves_eq [Nontrivial V] (hT : G.IsTree) :
    #{v | G.degree v = 1} = 2 + ∑ v ∈ univ.filter (fun v => ¬ G.degree v = 1), (G.degree v - 2) := by
  have hpos : ∀ v, 0 < G.degree v := fun v => hT.connected.preconnected.degree_pos_of_nontrivial v
  have hsum := G.sum_degrees_eq_twice_card_edges
  have hE := hT.card_edgeFinset
  rw [← sum_filter_add_sum_filter_not univ (fun v => G.degree v = 1)] at hsum
  rw [sum_congr rfl (fun v hv => (mem_filter.1 hv).2), sum_const, smul_eq_mul, mul_one] at hsum
  have hcard := card_filter_add_card_filter_not (s := univ) (fun v => G.degree v = 1)
  rw [card_univ] at hcard
  have h2 : ∀ v ∈ univ.filter (fun v => ¬ G.degree v = 1), G.degree v = (G.degree v - 2) + 2 := by
    intro v hv
    have := hpos v
    have := (mem_filter.1 hv).2
    omega
  rw [sum_congr rfl h2, sum_add_distrib, sum_const, smul_eq_mul] at hsum
  omega

/-- **A finite tree with at least two vertices has at least `Δ` leaves.** -/
theorem maxDegree_le_card_leaves [Nontrivial V] (hT : G.IsTree) :
    G.maxDegree ≤ #{v | G.degree v = 1} := by
  rw [card_leaves_eq hT]
  obtain ⟨m, hm⟩ := G.exists_maximal_degree_vertex
  rw [hm]
  by_cases h1 : G.degree m = 1
  · omega
  · have hm' : m ∈ univ.filter (fun v => ¬ G.degree v = 1) := by simp [h1]
    have := single_le_sum (f := fun v => G.degree v - 2) (fun _ _ => Nat.zero_le _) hm'
    omega

end GraphClassics.TreeLeaves
