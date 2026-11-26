import Mathlib.Combinatorics.SimpleGraph.Tutte
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.ZMod.Basic

/-!
# Petersen's theorem

Every bridgeless cubic graph has a perfect matching (Petersen, 1891).

Here *cubic* is `G.IsRegularOfDegree 3` and *bridgeless* is "no edge of `G` is a bridge"
(`∀ e ∈ G.edgeSet, ¬ G.IsBridge e`). The graph need not be connected.

## Proof

By Tutte's theorem (`SimpleGraph.tutte`) it suffices to show that no set `u` of vertices is a
Tutte violator. Fix `u` and an odd component `C` of `G - u`, with vertex set `S ⊆ V`.
Every neighbour of a vertex of `S` lies in `S` or in `u`, so
`3 |S| = ∑_{x ∈ S} deg x = 2 e(S) + e(S, u)`, where `e(S, u)` counts the ordered adjacent pairs
`(x, y)` with `x ∈ S`, `y ∈ u`. As `|S|` is odd, `e(S, u)` is odd. It is not `1`, since a single
edge `xy` leaving `S` would be a bridge: any walk from `x` to `y` leaves `S`, and the dart on
which it leaves is that edge. So `e(S, u) ≥ 3`. The sets of pairs counted by `e(S, u)` are
disjoint for distinct components and together count at most `∑_{y ∈ u} deg y = 3 |u|` pairs, so
the number of odd components is at most `|u|`.
-/

set_option linter.unusedSectionVars false

namespace GraphClassics

open Finset SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The number of ordered adjacent pairs `(x, y)` with `x ∈ S` is `∑_{x ∈ S} deg x`. -/
lemma card_adj_pairs_left (S : Finset V) :
    #((S ×ˢ (univ : Finset V)).filter (fun p => G.Adj p.1 p.2)) = ∑ x ∈ S, G.degree x := by
  rw [card_filter, sum_product]
  refine sum_congr rfl fun x _ => ?_
  rw [← card_filter, ← card_neighborFinset_eq_degree, neighborFinset_eq_filter]

/-- The number of ordered adjacent pairs `(x, y)` with `y ∈ U` is `∑_{y ∈ U} deg y`. -/
lemma card_adj_pairs_right (U : Finset V) :
    #(((univ : Finset V) ×ˢ U).filter (fun p => G.Adj p.1 p.2)) = ∑ y ∈ U, G.degree y := by
  rw [card_filter, sum_product_right]
  refine sum_congr rfl fun y _ => ?_
  rw [← card_filter, ← card_neighborFinset_eq_degree, neighborFinset_eq_filter]
  congr 1
  ext x
  simp [G.adj_comm]

/-- Ordered adjacent pairs inside a set come in pairs `(x, y)`, `(y, x)`, so there is an even
number of them. -/
lemma even_card_adj_pairs_inside (S : Finset V) :
    Even #((S ×ˢ S).filter (fun p => G.Adj p.1 p.2)) := by
  rw [← ZMod.natCast_eq_zero_iff_even, card_eq_sum_ones, Nat.cast_sum, Nat.cast_one]
  refine sum_involution (fun p _ => p.swap) (fun _ _ => by decide) (fun p hp _ => ?_)
    (fun p hp => ?_) (fun _ _ => Prod.swap_swap _)
  · simp only [mem_filter] at hp
    intro h
    exact hp.2.ne (congrArg Prod.fst h).symm
  · simp only [mem_filter, mem_product] at hp ⊢
    exact ⟨hp.1.symm, hp.2.symm⟩

/-- The local counting step: in a bridgeless cubic graph, a set `S` of odd size whose only
outside neighbours lie in a set `U` disjoint from it sends at least three edges into `U`. -/
lemma three_le_card_cross (h3 : G.IsRegularOfDegree 3) (hb : ∀ e ∈ G.edgeSet, ¬ G.IsBridge e)
    (S U : Finset V) (hSU : Disjoint S U) (hcl : ∀ x ∈ S, ∀ y, G.Adj x y → y ∉ U → y ∈ S)
    (hodd : Odd #S) :
    3 ≤ #((S ×ˢ U).filter (fun p => G.Adj p.1 p.2)) := by
  set A := (S ×ˢ (univ : Finset V)).filter (fun p => G.Adj p.1 p.2)
  set Q := (S ×ˢ S).filter (fun p => G.Adj p.1 p.2)
  set B := (S ×ˢ U).filter (fun p => G.Adj p.1 p.2) with hB
  have hA : #A = 3 * #S := by
    rw [card_adj_pairs_left, sum_congr rfl fun x _ => h3 x, sum_const, smul_eq_mul, mul_comm]
  have hQ : A.filter (fun p => p.2 ∈ S) = Q := by
    ext p
    simp only [A, Q, mem_filter, mem_product, mem_univ, and_true]
    tauto
  have hB' : A.filter (fun p => ¬ p.2 ∈ S) = B := by
    ext ⟨x, y⟩
    simp only [A, B, mem_filter, mem_product, mem_univ, and_true]
    constructor
    · rintro ⟨⟨hx, hxy⟩, hy⟩
      exact ⟨⟨hx, by_contra fun hyU => hy (hcl x hx y hxy hyU)⟩, hxy⟩
    · rintro ⟨⟨hx, hyU⟩, hxy⟩
      exact ⟨⟨hx, hxy⟩, fun hyS => Finset.disjoint_left.mp hSU hyS hyU⟩
  have hsplit : #A = #Q + #B := by
    rw [← hQ, ← hB', card_filter_add_card_filter_not]
  have hne : #B ≠ 1 := by
    intro h1
    obtain ⟨⟨x, y⟩, hxy⟩ := card_eq_one.mp h1
    have hmem : (x, y) ∈ B := by rw [hxy]; exact mem_singleton_self _
    simp only [B, mem_filter, mem_product] at hmem
    obtain ⟨⟨hx, hy⟩, hadj⟩ := hmem
    refine hb s(x, y) hadj (isBridge_iff_forall_walk_mem_edges.mpr fun p => ?_)
    have hyS : y ∉ (S : Set V) := fun h => Finset.disjoint_left.mp hSU (mem_coe.mp h) hy
    obtain ⟨d, hd, hd1, hd2⟩ := p.exists_boundary_dart (S : Set V) (mem_coe.mpr hx) hyS
    have hdU : d.snd ∈ U := by
      by_contra h
      exact hd2 (mem_coe.mpr (hcl _ (mem_coe.mp hd1) _ d.adj h))
    have hdB : (d.fst, d.snd) ∈ B := by
      simp only [B, mem_filter, mem_product]
      exact ⟨⟨mem_coe.mp hd1, hdU⟩, d.adj⟩
    rw [hxy, mem_singleton, Prod.mk.injEq] at hdB
    rw [Walk.edges, List.mem_map]
    exact ⟨d, hd, by rw [← hdB.1, ← hdB.2]; rfl⟩
  obtain ⟨k, hk⟩ := even_card_adj_pairs_inside (G := G) S
  obtain ⟨m, hm⟩ := hodd
  change #Q = k + k at hk
  omega

end GraphClassics

open GraphClassics Finset in
/-- **Petersen's theorem** (1891): every bridgeless cubic graph has a perfect matching. -/
theorem SimpleGraph.exists_isPerfectMatching_of_isRegularOfDegree_three_of_bridgeless
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (h3 : G.IsRegularOfDegree 3) (hb : ∀ e ∈ G.edgeSet, ¬ G.IsBridge e) :
    ∃ M : G.Subgraph, M.IsPerfectMatching := by
  classical
  refine G.tutte.mpr fun u hu => ?_
  set H := ((⊤ : G.Subgraph).deleteVerts u).coe
  have : Fintype H.ConnectedComponent := Fintype.ofFinite _
  set U := u.toFinset
  set O := H.oddComponents.toFinset
  let Sc : H.ConnectedComponent → Finset V := fun c =>
    c.supp.toFinset.map (Function.Embedding.subtype _)
  let B : H.ConnectedComponent → Finset (V × V) := fun c =>
    (Sc c ×ˢ U).filter (fun p => G.Adj p.1 p.2)
  have hmemSc : ∀ c x, x ∈ Sc c ↔ ∃ h : x ∉ u, (⟨x, by simpa using h⟩ :
      ((⊤ : G.Subgraph).deleteVerts u).verts) ∈ c.supp := by
    intro c x
    simp only [Sc, mem_map, Set.mem_toFinset, Function.Embedding.subtype_apply]
    constructor
    · rintro ⟨a, ha, rfl⟩
      have := a.2
      simp only [Subgraph.deleteVerts_verts, Subgraph.verts_top, Set.mem_sdiff,
        Set.mem_univ, true_and] at this
      exact ⟨this, ha⟩
    · rintro ⟨h, hx⟩
      exact ⟨_, hx, rfl⟩
  have h3B : ∀ c ∈ O, 3 ≤ #(B c) := by
    intro c hc
    refine three_le_card_cross h3 hb (Sc c) U ?_ ?_ ?_
    · refine Finset.disjoint_left.mpr fun x hx hxU => ?_
      obtain ⟨h, _⟩ := (hmemSc c x).mp hx
      exact h (Set.mem_toFinset.mp hxU)
    · intro x hx y hxy hyU
      obtain ⟨hxu, hxc⟩ := (hmemSc c x).mp hx
      have hyu : y ∉ u := fun h => hyU (Set.mem_toFinset.mpr h)
      refine (hmemSc c y).mpr ⟨hyu, ?_⟩
      rw [ConnectedComponent.mem_supp_iff] at hxc ⊢
      rw [← hxc]
      symm
      apply ConnectedComponent.connectedComponentMk_eq_of_adj
      simp [H, hxu, hyu, hxy]
    · have hc' : Odd c.supp.ncard := by simpa [O] using hc
      simpa [Sc, Set.ncard_eq_toFinset_card'] using hc'
  have hdisj : (O : Set H.ConnectedComponent).PairwiseDisjoint B := by
    intro c _ d _ hcd
    refine Finset.disjoint_left.mpr fun p hpc hpd => hcd ?_
    simp only [B, mem_filter, mem_product] at hpc hpd
    obtain ⟨h1, h1c⟩ := (hmemSc c p.1).mp hpc.1.1
    obtain ⟨_, h1d⟩ := (hmemSc d p.1).mp hpd.1.1
    rw [ConnectedComponent.mem_supp_iff] at h1c h1d
    exact h1c.symm.trans h1d
  have hsub : O.biUnion B ⊆ ((univ : Finset V) ×ˢ U).filter (fun p => G.Adj p.1 p.2) := by
    intro p hp
    simp only [mem_biUnion, B, mem_filter, mem_product] at hp
    obtain ⟨_, _, ⟨_, hpU⟩, hadj⟩ := hp
    simp [hpU, hadj]
  have hT : #(((univ : Finset V) ×ˢ U).filter (fun p => G.Adj p.1 p.2)) = 3 * #U := by
    rw [card_adj_pairs_right, sum_congr rfl fun y _ => h3 y, sum_const, smul_eq_mul, mul_comm]
  have key : 3 * #O ≤ 3 * #U := by
    calc 3 * #O = ∑ _c ∈ O, 3 := by rw [sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ c ∈ O, #(B c) := sum_le_sum h3B
      _ = #(O.biUnion B) := (card_biUnion hdisj).symm
      _ ≤ 3 * #U := hT ▸ card_le_card hsub
  have hu' : #U < #O := by
    simpa [IsTutteViolator, U, O, Set.ncard_eq_toFinset_card'] using hu
  omega
