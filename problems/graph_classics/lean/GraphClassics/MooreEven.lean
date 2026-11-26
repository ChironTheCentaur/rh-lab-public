import GraphClassics.Moore
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges

/-!
# The Moore bound for even girth

`SimpleGraph.moore_bound_girth_even`: a finite graph with minimum degree at least `d ≥ 1` and
girth at least `2k` has at least `2 ∑_{i<k} (d-1)^i` vertices.

## Proof

Pick an edge `xy` and delete it, giving `H`. In `H` there is no walk from `x` to `y` of length
at most `2k - 2`: with the edge `yx` it would close a cycle of length at most `2k - 1` in `G`.
`H` has no cycle of length `≤ 2k - 1` either, so the layer lemmas of `Moore.lean` (with `k - 1`)
apply to the distance layers of `H` from `x`: layer `1` is `N(x) \ {y}`, of size at least `d - 1`,
and each later layer up to `k - 1` is at least `d - 1` times the previous one (its vertices are
not `x` or `y`, so keep their `G`-degree). So the layers `0, …, k - 1` around `x` hold at least
`∑_{i<k} (d-1)^i` vertices, and so do those around `y`. The two families are disjoint, because a
common vertex would give a walk from `x` to `y` in `H` of length at most `2k - 2`.
-/

set_option linter.unusedSectionVars false

namespace GraphClassics.MooreEven

open Finset SimpleGraph GraphClassics.Moore

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

/-- With the edge `xy` deleted, every walk from `x` to `y` has length at least `2k - 1`. -/
lemma le_length_add_one {k : ℕ} (hg : ∀ (a : V) (c : G.Walk a a), c.IsCycle → 2 * k ≤ c.length)
    {x y : V} (hxy : G.Adj x y) (p : (G.deleteEdges {s(x, y)}).Walk x y) :
    2 * k ≤ p.length + 1 := by
  have hHG : G.deleteEdges {s(x, y)} ≤ G := deleteEdges_le _
  have hq : p.bypass.IsPath := p.bypass_isPath
  have hle : p.bypass.length ≤ p.length := p.length_bypass_le_length
  have hnot : s(y, x) ∉ (p.bypass.mapLe hHG).edges := by
    rw [Walk.edges_mapLe_eq_edges]
    intro h
    have := p.bypass.edges_subset_edgeSet h
    rw [edgeSet_deleteEdges] at this
    exact this.2 (by rw [Sym2.eq_swap]; rfl)
  have hc : (Walk.cons hxy.symm (p.bypass.mapLe hHG)).IsCycle :=
    (Walk.cons_isCycle_iff _ _).mpr ⟨hq.mapLe hHG, hnot⟩
  have := hg y _ hc
  rw [Walk.length_cons, Walk.length_mapLe] at this
  omega

variable [DecidableRel G.Adj]

/-- The layers around `x` in `G` minus the edge `xy`. -/
lemma pow_le_card_layer {k d : ℕ} (hg : ∀ (a : V) (c : G.Walk a a), c.IsCycle → 2 * k ≤ c.length)
    (hd : ∀ w, d ≤ G.degree w) {x y : V} (hxy : G.Adj x y)
    [DecidableRel (G.deleteEdges {s(x, y)}).Adj] :
    ∀ i, i + 1 ≤ k → (d - 1) ^ i ≤ #(layer (G.deleteEdges {s(x, y)}) x i) := by
  set H := G.deleteEdges {s(x, y)} with hH
  have hHG : H ≤ G := deleteEdges_le _
  have hgH : ∀ (a : V) (c : H.Walk a a), c.IsCycle → 2 * (k - 1) < c.length := fun a c hc => by
    have := hg a (c.mapLe hHG) (hc.mapLe hHG)
    have h3 := hc.three_le_length
    rw [Walk.length_mapLe] at this
    omega
  -- `H`-neighbours of a vertex other than `x`, `y` are its `G`-neighbours
  have hdeg : ∀ w, w ≠ x → w ≠ y → d ≤ H.degree w := fun w hwx hwy => by
    have : H.neighborFinset w = G.neighborFinset w := by
      ext z
      rw [mem_neighborFinset, mem_neighborFinset, hH, deleteEdges_adj, Set.mem_singleton_iff]
      refine ⟨fun h => h.1, fun h => ⟨h, fun he => ?_⟩⟩
      rcases Sym2.eq_iff.mp he with ⟨h1, -⟩ | ⟨h1, -⟩
      · exact hwx h1
      · exact hwy h1
    rw [← card_neighborFinset_eq_degree, this, card_neighborFinset_eq_degree]
    exact hd w
  intro i
  induction i with
  | zero => intro _; simp [layer_zero]
  | succ i ih =>
    intro hik
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · -- layer `1` is `N(x) \ {y}`
      rw [layer_one, zero_add, pow_one]
      have : H.neighborFinset x = (G.neighborFinset x).erase y := by
        ext z
        rw [mem_erase, mem_neighborFinset, mem_neighborFinset, hH, deleteEdges_adj,
          Set.mem_singleton_iff]
        constructor
        · rintro ⟨h, hne⟩
          exact ⟨fun hz => hne (by rw [hz]), h⟩
        · rintro ⟨hne, h⟩
          refine ⟨h, fun he => hne ?_⟩
          rcases Sym2.eq_iff.mp he with ⟨-, h2⟩ | ⟨h1, -⟩
          · exact h2
          · exact absurd h1 hxy.ne
      rw [this, card_erase_of_mem ((mem_neighborFinset _ _ _).mpr hxy),
        card_neighborFinset_eq_degree]
      have := hd x
      omega
    · have hlay : ∀ w ∈ layer H x i, d ≤ H.degree w := fun w hw => by
        obtain ⟨hr, hdist⟩ := mem_layer.mp hw
        refine hdeg w ?_ ?_
        · rintro rfl
          rw [dist_self] at hdist
          omega
        · rintro rfl
          obtain ⟨p, hp⟩ := hr.exists_walk_length_eq_dist
          have := le_length_add_one hg hxy p
          omega
      calc (d - 1) ^ (i + 1) = (d - 1) * (d - 1) ^ i := by rw [pow_succ, mul_comm]
        _ ≤ (d - 1) * #(layer H x i) := Nat.mul_le_mul_left _ (ih (by omega))
        _ ≤ #(layer H x (i + 1)) := card_layer_succ_ge hgH x hlay hi (by omega)

end GraphClassics.MooreEven

open GraphClassics.Moore GraphClassics.MooreEven Finset in
/-- **Moore bound, even girth.** A finite graph with minimum degree at least `d ≥ 1` and girth at
least `2k` has at least `2 ∑_{i<k} (d-1)^i` vertices. Here girth is `egirth`, which is `⊤` for an
acyclic graph. -/
theorem SimpleGraph.moore_bound_girth_even {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d k : ℕ} (hd1 : 1 ≤ d) (hd : d ≤ G.minDegree)
    (hg : ((2 * k : ℕ) : ℕ∞) ≤ G.egirth) :
    2 * ∑ i ∈ range k, (d - 1) ^ i ≤ Fintype.card V := by
  classical
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  have hg' : ∀ (a : V) (c : G.Walk a a), c.IsCycle → 2 * k ≤ c.length := fun a c hc => by
    have := (le_egirth.mp hg) a c hc
    exact_mod_cast this
  have hd' : ∀ w, d ≤ G.degree w := fun w => hd.trans (G.minDegree_le_degree w)
  obtain ⟨x⟩ := ‹Nonempty V›
  obtain ⟨y, hxy⟩ : ∃ y, G.Adj x y := by
    have : 0 < G.degree x := by have := hd' x; omega
    have hpos : 0 < #(G.neighborFinset x) := by rwa [card_neighborFinset_eq_degree]
    obtain ⟨y, hy⟩ := card_pos.mp hpos
    exact ⟨y, (mem_neighborFinset _ _ _).mp hy⟩
  have hswap : G.deleteEdges {s(y, x)} = G.deleteEdges {s(x, y)} := by rw [Sym2.eq_swap]
  set H := G.deleteEdges {s(x, y)} with hH
  set X := (range k).biUnion (layer H x)
  set Y := (range k).biUnion (layer H y)
  have hX : ∑ i ∈ range k, (d - 1) ^ i ≤ #X := by
    rw [card_biUnion fun _ _ _ _ hij => layer_disjoint x hij]
    exact sum_le_sum fun i hi => pow_le_card_layer hg' hd' hxy i (by simp at hi; omega)
  have hY : ∑ i ∈ range k, (d - 1) ^ i ≤ #Y := by
    rw [card_biUnion fun _ _ _ _ hij => layer_disjoint y hij]
    refine sum_le_sum fun i hi => ?_
    have := pow_le_card_layer hg' hd' hxy.symm i (by simp at hi; omega)
    rwa [hswap] at this
  have hXY : Disjoint X Y := by
    rw [Finset.disjoint_left]
    intro w hwX hwY
    simp only [X, Y, mem_biUnion, mem_range] at hwX hwY
    obtain ⟨i, hi, hwi⟩ := hwX
    obtain ⟨j, hj, hwj⟩ := hwY
    obtain ⟨p, hp⟩ := (mem_layer.mp hwi).1.exists_walk_length_eq_dist
    obtain ⟨q, hq⟩ := (mem_layer.mp hwj).1.exists_walk_length_eq_dist
    have := le_length_add_one hg' hxy (p.append q.reverse)
    rw [Walk.length_append, Walk.length_reverse, hp, hq, (mem_layer.mp hwi).2,
      (mem_layer.mp hwj).2] at this
    omega
  calc 2 * ∑ i ∈ range k, (d - 1) ^ i ≤ #X + #Y := by omega
    _ = #(X ∪ Y) := (card_union_of_disjoint hXY).symm
    _ ≤ Fintype.card V := card_le_univ _
