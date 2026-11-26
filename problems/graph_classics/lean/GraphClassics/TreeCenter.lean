import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Diam
import Mathlib.Combinatorics.SimpleGraph.Clique

/-!
# Jordan's theorem on the centre of a tree

The centre of a graph is the set of vertices of least eccentricity (Mathlib's
`SimpleGraph.center`). Jordan (1869): the centre of a finite tree is a single vertex or two
adjacent vertices.

* `GraphClassics.TreeCenter.adj_of_mem_center`: two distinct centre vertices of a finite tree are
  adjacent;
* `GraphClassics.TreeCenter.center_eq_singleton_or_pair`: the centre is `{u}` or `{u, w}` with
  `u` and `w` adjacent.

## Proof

Every edge `ux` of a tree is a bridge, so each vertex lies on the `u` side or the `x` side of it,
and a walk between the sides uses the edge. If `u` and `w` are centre vertices, with eccentricity
`r`, at distance `k ≥ 2`, let `x` be the neighbour of `u` towards `w`. A vertex `z` on the `x` side
has `d(x, z) = d(u, z) - 1 ≤ r - 1`; a vertex `z` on the `u` side has
`d(w, z) = d(z, u) + 1 + d(x, w) ≥ d(u, z) + 2`, so `d(x, z) ≤ d(u, z) + 1 ≤ r - 1`. Then `x` has
eccentricity below the radius, which is impossible. Three pairwise adjacent vertices would form a
triangle.
-/

open SimpleGraph

namespace GraphClassics.TreeCenter

variable {V : Type*} {G : SimpleGraph V}

/-- A walk through `u` is at least as long as `d(a, u) + d(u, b)`. -/
lemma dist_add_dist_le_length [DecidableEq V] {a b u : V} (p : G.Walk a b) (h : u ∈ p.support) :
    G.dist a u + G.dist u b ≤ p.length := by
  rw [← p.take_spec h, Walk.length_append]
  exact Nat.add_le_add (dist_le _) (dist_le _)

/-- Without the edge `ux`, every vertex joined to `u` by a walk still reaches `u` or `x`. -/
lemma reach_or {u x : V} (hux : G.Adj u x) : ∀ {y : V} (_ : G.Walk y u),
    (G.deleteEdges {s(u, x)}).Reachable y u ∨ (G.deleteEdges {s(u, x)}).Reachable y x
  | _, .nil => Or.inl (Reachable.refl _)
  | y, .cons (v := y') h p => by
    by_cases he : s(y, y') = s(u, x)
    · rcases Sym2.eq_iff.1 he with ⟨h1, -⟩ | ⟨h1, -⟩
      · rw [h1]; exact Or.inl (Reachable.refl _)
      · rw [h1]; exact Or.inr (Reachable.refl _)
    · have hadj : (G.deleteEdges {s(u, x)}).Adj y y' := by
        rw [deleteEdges_adj]
        exact ⟨h, by simpa using he⟩
      rcases reach_or hux p with hr | hr
      · exact Or.inl (hadj.reachable.trans hr)
      · exact Or.inr (hadj.reachable.trans hr)

/-- A vertex `y` cut off from `x` by deleting the edge `ux` is one step closer to `u`. -/
lemma dist_add_one_le (hconn : G.Connected) {u x y : V} (hux : G.Adj u x)
    (hy : ¬ (G.deleteEdges {s(u, x)}).Reachable x y) : G.dist u y + 1 ≤ G.dist x y := by
  classical
  obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist x y
  have he : s(u, x) ∈ p.edges := by
    by_contra h
    exact hy (reachable_deleteEdges_iff_exists_walk.2 ⟨p, h⟩)
  have h1 := dist_add_dist_le_length p (p.fst_mem_support_of_mem_edges he)
  have hxu : G.dist x u = 1 := dist_eq_one_iff_adj.2 hux.symm
  omega

/-- A shortest walk from the `u` side of the edge `ux` to its `x` side runs through `u` and `x`. -/
lemma le_dist_cross (hconn : G.Connected) {u x z w : V} (hux : G.Adj u x)
    (hz : ¬ (G.deleteEdges {s(u, x)}).Reachable x z)
    (hw : ¬ (G.deleteEdges {s(u, x)}).Reachable u w) :
    G.dist z u + 1 + G.dist x w ≤ G.dist z w := by
  classical
  obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist z w
  have he : s(u, x) ∈ p.edges := by
    by_contra h
    have hzw := reachable_deleteEdges_iff_exists_walk.2 ⟨p, h⟩
    obtain ⟨q⟩ := hconn.preconnected z u
    rcases reach_or hux q with h1 | h1
    · exact hw (h1.symm.trans hzw)
    · exact hz h1.symm
  have h1 := dist_add_dist_le_length p (p.fst_mem_support_of_mem_edges he)
  have h2 := dist_add_one_le hconn hux.symm (u := x) (x := u) (y := w)
    (by rw [Sym2.eq_swap]; exact hw)
  omega

/-- **Jordan (1869)**: two distinct centre vertices of a finite tree are adjacent. -/
theorem adj_of_mem_center [Finite V] (hT : G.IsTree) {u w : V} (hu : u ∈ G.center)
    (hw : w ∈ G.center) (hne : u ≠ w) : G.Adj u w := by
  classical
  have hconn := hT.connected
  have : Nonempty V := ⟨u⟩
  by_contra hadj
  have hrad : G.radius ≠ ⊤ := radius_ne_top_iff.2 hconn
  set R := G.radius.toNat with hR
  have hRc : (R : ℕ∞) = G.radius := ENat.natCast_toNat hrad
  have hbound : ∀ v z, v ∈ G.center → G.dist v z ≤ R := by
    intro v z hv
    have h1 : G.edist v z ≤ G.eccent v := edist_le_eccent
    rw [hv, ← hRc, ← (hconn v z).coe_dist_eq_edist] at h1
    exact_mod_cast h1
  have hk : 2 ≤ G.dist u w := by
    have h0 : G.dist u w ≠ 0 := by
      rw [Ne, dist_eq_zero_iff_eq_or_not_reachable]
      push Not
      exact ⟨hne, hconn u w⟩
    have h1 : G.dist u w ≠ 1 := fun h => hadj (dist_eq_one_iff_adj.1 h)
    omega
  obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist u w
  have hnil : ¬ p.Nil := Walk.not_nil_of_ne hne
  have hxw : G.dist p.snd w + 1 ≤ G.dist u w := by
    have h1 := dist_le p.tail
    rw [Walk.length_tail] at h1
    have h2 := Walk.not_nil_iff_lt_length.1 hnil
    omega
  set x := p.snd
  have hux : G.Adj u x := p.adj_snd hnil
  have hxw1 : 1 ≤ G.dist x w := by
    have h1 : G.dist u w ≤ G.dist u x + G.dist x w := hconn.dist_triangle
    have h2 : G.dist u x = 1 := dist_eq_one_iff_adj.2 hux
    omega
  have hbr : ¬ (G.deleteEdges {s(u, x)}).Reachable u x :=
    isBridge_iff.1 (isAcyclic_iff_forall_adj_isBridge.1 hT.isAcyclic hux)
  have hW : ¬ (G.deleteEdges {s(u, x)}).Reachable u w := by
    intro hr
    have hx : ¬ (G.deleteEdges {s(u, x)}).Reachable x w := fun hx => hbr (hr.trans hx.symm)
    have := dist_add_one_le hconn hux hx
    omega
  have hecc : G.eccent x ≤ ((R - 1 : ℕ) : ℕ∞) := by
    rw [eccent_le_iff]
    intro z
    rw [← (hconn x z).coe_dist_eq_edist]
    norm_cast
    by_cases hz : (G.deleteEdges {s(u, x)}).Reachable x z
    · have hz' : ¬ (G.deleteEdges {s(u, x)}).Reachable u z := fun h => hbr (h.trans hz.symm)
      have h1 := dist_add_one_le hconn hux.symm (u := x) (x := u) (y := z)
        (by rw [Sym2.eq_swap]; exact hz')
      have := hbound u z hu
      omega
    · have h1 := le_dist_cross hconn hux hz hW
      have h2 : G.dist x z ≤ G.dist x u + G.dist u z := hconn.dist_triangle
      have h3 : G.dist x u = 1 := dist_eq_one_iff_adj.2 hux.symm
      have h4 : G.dist z u = G.dist u z := dist_comm
      have h5 : G.dist z w = G.dist w z := dist_comm
      have := hbound w z hw
      omega
  have h1 : G.radius ≤ G.eccent x := radius_le_eccent
  rw [← hRc] at h1
  have h2 : (R : ℕ∞) ≤ ((R - 1 : ℕ) : ℕ∞) := h1.trans hecc
  have h3 : R ≤ R - 1 := by exact_mod_cast h2
  have := hbound u w hu
  omega

/-- **Jordan's theorem (1869)**: the centre of a finite tree is a single vertex or two adjacent
vertices. -/
theorem center_eq_singleton_or_pair [Finite V] (hT : G.IsTree) :
    (∃ u, G.center = {u}) ∨ ∃ u w, G.Adj u w ∧ G.center = {u, w} := by
  classical
  have : Nonempty V := hT.connected.nonempty
  obtain ⟨u, hu⟩ := center_nonempty (G := G)
  by_cases h : ∃ w ∈ G.center, w ≠ u
  · obtain ⟨w, hw, hwu⟩ := h
    have huw := adj_of_mem_center hT hu hw hwu.symm
    refine Or.inr ⟨u, w, huw, ?_⟩
    ext c
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · intro hc
      by_contra hcne
      push Not at hcne
      have hcu := adj_of_mem_center hT hu hc hcne.1.symm
      have hcw := adj_of_mem_center hT hw hc hcne.2.symm
      obtain ⟨a, c', hc', -⟩ := is3Clique_iff_exists_cycle_length_three.1
        ⟨{u, w, c}, is3Clique_triple_iff.2 ⟨huw, hcu, hcw⟩⟩
      exact hT.isAcyclic c' hc'
    · rintro (rfl | rfl) <;> assumption
  · push Not at h
    refine Or.inl ⟨u, Set.eq_singleton_iff_unique_mem.2 ⟨hu, h⟩⟩

end GraphClassics.TreeCenter
