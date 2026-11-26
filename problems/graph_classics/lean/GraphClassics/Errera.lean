import GraphClassics.Petersen

/-!
# Cubic graphs with at most two bridges

A classical strengthening of Petersen's theorem, often credited to Petersen's 1891 paper: every
cubic graph with at most two bridges has a perfect matching (`SimpleGraph.exists_isPerfectMatching_of_isRegularOfDegree_three_of_ncard_bridges_le_two`).
Errera (1922) extended this to cubic graphs whose bridges lie on one path. Three bridges are too
many: the graph made of a central vertex joined by a bridge to each of three copies of `K₄` with one
edge subdivided is cubic and has no perfect matching (not formalized here).

Here a bridge is an edge of `G` that is a bridge in Mathlib's sense, `e ∈ G.edgeSet ∧ G.IsBridge e`.
(Mathlib's `IsBridge s(u, v)` also holds for non-adjacent mutually unreachable `u`, `v`.)

## Proof

By Tutte's theorem, fix `u` and count the ordered adjacent pairs `(x, y)` with `x` in an odd
component `S` of `G - u` and `y ∈ u`. Their number `e(S, u)` is odd, by `3 |S| = 2 e(S) + e(S, u)`,
and when it is `1` the edge it counts is a bridge (as in `Petersen.lean`). Distinct components give
distinct bridges, the end outside `u` determining the component, so at most two components have
`e(S, u) = 1` and the rest have `e(S, u) ≥ 3`. Hence `3 · odd ≤ 3 |u| + 4`, so `odd ≤ |u| + 1`, and
parity (`|V|` is even for a cubic graph, and `odd ≡ |V| - |u|`) rules out `odd = |u| + 1`.
-/

set_option linter.unusedSectionVars false

namespace GraphClassics.Errera

open Finset SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- In a cubic graph, a set `S` of odd size whose outside neighbours lie in a set `U` disjoint
from it sends an odd number of edges into `U`, and if it sends exactly one, that edge is a
bridge. -/
lemma odd_card_cross (h3 : G.IsRegularOfDegree 3) (S U : Finset V) (hSU : Disjoint S U)
    (hcl : ∀ x ∈ S, ∀ y, G.Adj x y → y ∉ U → y ∈ S) (hodd : Odd #S) :
    Odd #((S ×ˢ U).filter (fun p => G.Adj p.1 p.2)) ∧
      (#((S ×ˢ U).filter (fun p => G.Adj p.1 p.2)) = 1 →
        ∀ x y, (x, y) ∈ (S ×ˢ U).filter (fun p => G.Adj p.1 p.2) → G.IsBridge s(x, y)) := by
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
  refine ⟨?_, fun h1 x y hmem0 => ?_⟩
  · obtain ⟨k, hk⟩ := even_card_adj_pairs_inside (G := G) S
    obtain ⟨m, hm⟩ := hodd
    change #Q = k + k at hk
    exact ⟨3 * m + 1 - k, by omega⟩
  · obtain ⟨⟨x', y'⟩, hxy⟩ := card_eq_one.mp h1
    have hmem := hmem0
    simp only [B, mem_filter, mem_product] at hmem
    obtain ⟨⟨hx, hy⟩, hadj⟩ := hmem
    refine isBridge_iff_forall_walk_mem_edges.mpr fun p => ?_
    have hyS : y ∉ (S : Set V) := fun h => Finset.disjoint_left.mp hSU (mem_coe.mp h) hy
    obtain ⟨d, hd, hd1, hd2⟩ := p.exists_boundary_dart (S : Set V) (mem_coe.mpr hx) hyS
    have hdU : d.snd ∈ U := by
      by_contra h
      exact hd2 (mem_coe.mpr (hcl _ (mem_coe.mp hd1) _ d.adj h))
    have hdB : (d.fst, d.snd) ∈ B := by
      simp only [B, mem_filter, mem_product]
      exact ⟨⟨mem_coe.mp hd1, hdU⟩, d.adj⟩
    have hxyB : (x, y) ∈ B := hmem0
    rw [hxy, mem_singleton] at hdB hxyB
    rw [← hxyB, Prod.mk.injEq] at hdB
    rw [Walk.edges, List.mem_map]
    exact ⟨d, hd, by rw [← hdB.1, ← hdB.2]; rfl⟩

end GraphClassics.Errera

open GraphClassics GraphClassics.Errera Finset in
/-- **Petersen's theorem with two bridges**: a cubic graph with at most two bridges has a perfect
matching. -/
theorem SimpleGraph.exists_isPerfectMatching_of_isRegularOfDegree_three_of_ncard_bridges_le_two
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (h3 : G.IsRegularOfDegree 3) (hb : {e | e ∈ G.edgeSet ∧ G.IsBridge e}.ncard ≤ 2) :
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
  have hcross : ∀ c ∈ O, Odd #(B c) ∧ (#(B c) = 1 → ∀ x y, (x, y) ∈ B c → G.IsBridge s(x, y)) := by
    intro c hc
    refine odd_card_cross h3 (Sc c) U ?_ ?_ ?_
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
  have hcomp : ∀ c d : H.ConnectedComponent, ∀ x, x ∈ Sc c → x ∈ Sc d → c = d := by
    intro c d x hc hd
    obtain ⟨_, h1c⟩ := (hmemSc c x).mp hc
    obtain ⟨_, h1d⟩ := (hmemSc d x).mp hd
    rw [ConnectedComponent.mem_supp_iff] at h1c h1d
    exact h1c.symm.trans h1d
  have hdisj : (O : Set H.ConnectedComponent).PairwiseDisjoint B := by
    intro c _ d _ hcd
    refine Finset.disjoint_left.mpr fun p hpc hpd => hcd ?_
    simp only [B, mem_filter, mem_product] at hpc hpd
    exact hcomp c d p.1 hpc.1.1 hpd.1.1
  have hsub : O.biUnion B ⊆ ((univ : Finset V) ×ˢ U).filter (fun p => G.Adj p.1 p.2) := by
    intro p hp
    simp only [mem_biUnion, B, mem_filter, mem_product] at hp
    obtain ⟨_, _, ⟨_, hpU⟩, hadj⟩ := hp
    simp [hpU, hadj]
  have hT : #(((univ : Finset V) ×ˢ U).filter (fun p => G.Adj p.1 p.2)) = 3 * #U := by
    rw [card_adj_pairs_right, sum_congr rfl fun y _ => h3 y, sum_const, smul_eq_mul, mul_comm]
  -- components sending one edge into `u` give distinct bridges
  set O1 := O.filter (fun c => #(B c) = 1)
  set E : H.ConnectedComponent → Finset (Sym2 V) := fun c => (B c).image (fun p => s(p.1, p.2))
  have hdisjE : (O1 : Set H.ConnectedComponent).PairwiseDisjoint E := by
    intro c _ d _ hcd
    refine Finset.disjoint_left.mpr fun e hec hed => hcd ?_
    simp only [E, mem_image, B, mem_filter, mem_product] at hec hed
    obtain ⟨⟨x, y⟩, ⟨⟨hx, hy⟩, -⟩, rfl⟩ := hec
    obtain ⟨⟨x', y'⟩, ⟨⟨hx', hy'⟩, -⟩, he⟩ := hed
    rcases Sym2.eq_iff.1 he with ⟨h1, -⟩ | ⟨-, h2⟩
    · simp only at h1
      subst h1
      exact (hcomp d c x' hx' hx).symm
    · simp only at h2
      subst h2
      obtain ⟨h, _⟩ := (hmemSc c y').mp hx
      exact absurd (Set.mem_toFinset.mp hy') h
  have hEcard : ∀ c ∈ O1, #(E c) = 1 := by
    intro c hc
    have h1 := (mem_filter.1 hc).2
    obtain ⟨p, hp⟩ := card_eq_one.mp h1
    simp [E, hp]
  set Br := (univ : Finset (Sym2 V)).filter (fun e => e ∈ G.edgeSet ∧ G.IsBridge e)
  have hBr : #Br ≤ 2 := by
    have : (Br : Set (Sym2 V)) = {e | e ∈ G.edgeSet ∧ G.IsBridge e} := by
      ext e
      simp [Br]
    rw [← Set.ncard_coe_finset, this]
    exact hb
  have hsubE : O1.biUnion E ⊆ Br := by
    intro e he
    simp only [mem_biUnion, E, mem_image] at he
    obtain ⟨c, hc, ⟨x, y⟩, hp, rfl⟩ := he
    have hcO := (mem_filter.1 hc)
    have hadj : G.Adj x y := (mem_filter.1 hp).2
    simp only [Br, mem_filter, mem_univ, true_and]
    exact ⟨hadj, (hcross c hcO.1).2 hcO.2 x y hp⟩
  have hO1 : #O1 ≤ 2 := by
    calc #O1 = ∑ c ∈ O1, #(E c) := by
          rw [sum_congr rfl hEcard, sum_const, smul_eq_mul, mul_one]
      _ = #(O1.biUnion E) := (card_biUnion hdisjE).symm
      _ ≤ #Br := card_le_card hsubE
      _ ≤ 2 := hBr
  have hper : ∀ c ∈ O, 3 ≤ #(B c) + 2 * (if #(B c) = 1 then 1 else 0) := by
    intro c hc
    obtain ⟨k, hk⟩ := (hcross c hc).1
    split_ifs with h
    · omega
    · omega
  have key : 3 * #O ≤ 3 * #U + 4 := by
    calc 3 * #O = ∑ _c ∈ O, 3 := by rw [sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ c ∈ O, (#(B c) + 2 * (if #(B c) = 1 then 1 else 0)) := sum_le_sum hper
      _ = #(O.biUnion B) + 2 * #O1 := by
          rw [sum_add_distrib, ← mul_sum, sum_boole, Nat.cast_id, card_biUnion hdisj]
      _ ≤ 3 * #U + 4 := by
          have := card_le_card hsub
          omega
  -- parity
  have heven : Even (Fintype.card V) := by
    have h := G.even_card_odd_degree_vertices
    have : ({v | Odd (G.degree v)} : Finset V) = univ := by
      ext v
      simp [h3 v, show Odd 3 by decide]
    rwa [this, card_univ] at h
  have hcardH : Nat.card ((⊤ : G.Subgraph).deleteVerts u).verts + #U = Fintype.card V := by
    rw [Nat.card_coe_set_eq, Set.ncard_eq_toFinset_card']
    have h1 : ((⊤ : G.Subgraph).deleteVerts u).verts.toFinset = univ.filter (· ∉ u) := by
      ext x
      simp
    have h2 : U = univ.filter (· ∈ u) := by
      ext x
      simp [U]
    rw [h1, h2, add_comm, card_filter_add_card_filter_not, card_univ]
  have hpar := H.odd_ncard_oddComponents
  have hO : H.oddComponents.ncard = #O := by
    rw [Set.ncard_eq_toFinset_card']
  rw [hO] at hpar
  change Odd #O ↔ Odd (Nat.card ((⊤ : G.Subgraph).deleteVerts u).verts) at hpar
  have hu' : #U < #O := by
    simpa [IsTutteViolator, U, O, Set.ncard_eq_toFinset_card'] using hu
  obtain ⟨k, hk⟩ := heven
  rw [Nat.odd_iff, Nat.odd_iff] at hpar
  omega
