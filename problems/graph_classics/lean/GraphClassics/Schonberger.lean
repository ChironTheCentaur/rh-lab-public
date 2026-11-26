import GraphClassics.Petersen

/-!
# Schönberger's theorem

Every edge of a bridgeless cubic graph lies in a perfect matching (Schönberger 1934), and every
edge is also avoided by one:

* `SimpleGraph.exists_isPerfectMatching_adj_of_isRegularOfDegree_three_of_bridgeless`;
* `SimpleGraph.exists_isPerfectMatching_not_adj_of_isRegularOfDegree_three_of_bridgeless`.

Petersen's theorem (`Petersen.lean`) is the case without a prescribed edge.

## Proof

This is Plesník's argument for `k = 3`. Given the edge `ab`, delete the two other edges at `a`;
in the resulting graph `G'` the vertex `a` has `b` as its only neighbour, so a perfect matching of
`G'` contains `ab`, and it is one of `G`. By Tutte's theorem it suffices that no `u` has more odd
components in `G' - u` than `|u|`. An odd component `S` of `G' - u` sends at least three edges of
`G` out of `S` (an odd number, by the degree count in `G`, and not one, since `G` is bridgeless).
Each such edge ends in `u` or is one of the two deleted edges. Edges into `u` number at most
`3 |u|` in total and the deleted edges are met at most four times, so `3 · odd ≤ 3 |u| + 4` and
`odd ≤ |u| + 1`. As `|V|` is even (a cubic graph), `odd ≡ |V| - |u| ≡ |u| (mod 2)`, which rules
out `odd = |u| + 1`.
-/

set_option linter.unusedSectionVars false

open GraphClassics Finset

/-- **Schönberger's theorem** (1934): every edge of a bridgeless cubic graph lies in a perfect
matching. -/
theorem SimpleGraph.exists_isPerfectMatching_adj_of_isRegularOfDegree_three_of_bridgeless
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (h3 : G.IsRegularOfDegree 3) (hb : ∀ e ∈ G.edgeSet, ¬ G.IsBridge e) {a b : V}
    (hab : G.Adj a b) : ∃ M : G.Subgraph, M.IsPerfectMatching ∧ M.Adj a b := by
  classical
  set D : Set (Sym2 V) := {e | a ∈ e ∧ e ≠ s(a, b)} with hD
  set G' := G.deleteEdges D with hG'
  have hG'adj : ∀ x y, G'.Adj x y ↔ G.Adj x y ∧ ¬ (a ∈ s(x, y) ∧ s(x, y) ≠ s(a, b)) := by
    intro x y
    rw [hG', deleteEdges_adj, hD, Set.mem_ofPred_eq]
  -- the main step: `G'` has a perfect matching
  have hM' : ∃ M : G'.Subgraph, M.IsPerfectMatching := by
    refine G'.tutte.mpr fun u hu => ?_
    set H := ((⊤ : G'.Subgraph).deleteVerts u).coe
    have : Fintype H.ConnectedComponent := Fintype.ofFinite _
    set U := u.toFinset
    set O := H.oddComponents.toFinset
    let Sc : H.ConnectedComponent → Finset V := fun c =>
      c.supp.toFinset.map (Function.Embedding.subtype _)
    have hmemSc : ∀ c x, x ∈ Sc c ↔ ∃ h : x ∉ u, (⟨x, by simpa using h⟩ :
        ((⊤ : G'.Subgraph).deleteVerts u).verts) ∈ c.supp := by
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
    -- edges of `G` leaving a component
    let B : H.ConnectedComponent → Finset (V × V) := fun c =>
      (Sc c ×ˢ (univ \ Sc c)).filter (fun p => G.Adj p.1 p.2)
    let P : H.ConnectedComponent → Finset (V × V) := fun c =>
      (Sc c ×ˢ U).filter (fun p => G.Adj p.1 p.2)
    let Q : H.ConnectedComponent → Finset (V × V) := fun c =>
      (Sc c ×ˢ univ).filter (fun p => G.Adj p.1 p.2 ∧ a ∈ s(p.1, p.2) ∧ s(p.1, p.2) ≠ s(a, b))
    have h3B : ∀ c ∈ O, 3 ≤ #(B c) := by
      intro c hc
      refine three_le_card_cross h3 hb (Sc c) (univ \ Sc c) disjoint_sdiff ?_ ?_
      · intro x _ y _ hy
        by_contra h
        exact hy (mem_sdiff.2 ⟨mem_univ _, h⟩)
      · have hc' : Odd c.supp.ncard := by simpa [O] using hc
        simpa [Sc, Set.ncard_eq_toFinset_card'] using hc'
    have hBPQ : ∀ c, B c ⊆ P c ∪ Q c := by
      intro c ⟨x, y⟩ hp
      simp only [B, mem_filter, mem_product, mem_sdiff, mem_univ, true_and] at hp
      obtain ⟨⟨hx, hy⟩, hxy⟩ := hp
      by_cases hyU : y ∈ U
      · exact mem_union_left _ (by simp [P, hx, hyU, hxy])
      · refine mem_union_right _ ?_
        simp only [Q, mem_filter, mem_product, mem_univ, and_true]
        refine ⟨hx, hxy, ?_⟩
        by_contra hnot
        obtain ⟨hxu, hxc⟩ := (hmemSc c x).mp hx
        have hyu : y ∉ u := fun h => hyU (Set.mem_toFinset.mpr h)
        refine hy ((hmemSc c y).mpr ⟨hyu, ?_⟩)
        rw [ConnectedComponent.mem_supp_iff] at hxc ⊢
        rw [← hxc]
        symm
        apply ConnectedComponent.connectedComponentMk_eq_of_adj
        have : G'.Adj x y := (hG'adj x y).2 ⟨hxy, hnot⟩
        simp [H, hxu, hyu, this]
    have hcomp : ∀ c d : H.ConnectedComponent, ∀ x, x ∈ Sc c → x ∈ Sc d → c = d := by
      intro c d x hc hd
      obtain ⟨_, h1c⟩ := (hmemSc c x).mp hc
      obtain ⟨_, h1d⟩ := (hmemSc d x).mp hd
      rw [ConnectedComponent.mem_supp_iff] at h1c h1d
      exact h1c.symm.trans h1d
    have hdisjP : (O : Set H.ConnectedComponent).PairwiseDisjoint P := by
      intro c _ d _ hcd
      refine Finset.disjoint_left.mpr fun p hpc hpd => hcd ?_
      simp only [P, mem_filter, mem_product] at hpc hpd
      exact hcomp c d p.1 hpc.1.1 hpd.1.1
    have hdisjQ : (O : Set H.ConnectedComponent).PairwiseDisjoint Q := by
      intro c _ d _ hcd
      refine Finset.disjoint_left.mpr fun p hpc hpd => hcd ?_
      simp only [Q, mem_filter, mem_product] at hpc hpd
      exact hcomp c d p.1 hpc.1.1 hpd.1.1
    have hsubP : O.biUnion P ⊆ ((univ : Finset V) ×ˢ U).filter (fun p => G.Adj p.1 p.2) := by
      intro p hp
      simp only [mem_biUnion, P, mem_filter, mem_product] at hp
      obtain ⟨_, _, ⟨_, hpU⟩, hadj⟩ := hp
      simp [hpU, hadj]
    have hTP : #(((univ : Finset V) ×ˢ U).filter (fun p => G.Adj p.1 p.2)) = 3 * #U := by
      rw [card_adj_pairs_right, sum_congr rfl fun y _ => h3 y, sum_const, smul_eq_mul, mul_comm]
    -- the pairs on deleted edges
    set N := (G.neighborFinset a).erase b
    have hN : #N = 2 := by
      rw [card_erase_of_mem ((mem_neighborFinset _ _ _).2 hab), card_neighborFinset_eq_degree,
        h3 a]
    have hsubQ : O.biUnion Q ⊆ ({a} ×ˢ N) ∪ (N ×ˢ {a}) := by
      intro p hp
      simp only [mem_biUnion, Q, mem_filter, mem_product, mem_univ, and_true] at hp
      obtain ⟨_, _, _, hadj, ha, hne⟩ := hp
      rcases Sym2.mem_iff.1 ha with h | h
      · refine mem_union_left _ (mem_product.2 ⟨mem_singleton.2 h.symm, ?_⟩)
        rw [mem_erase, mem_neighborFinset]
        refine ⟨fun hpb => hne ?_, h ▸ hadj⟩
        rw [← h, hpb]
      · refine mem_union_right _ (mem_product.2 ⟨?_, mem_singleton.2 h.symm⟩)
        rw [mem_erase, mem_neighborFinset]
        refine ⟨fun hpb => hne ?_, h ▸ hadj.symm⟩
        rw [← h, hpb, Sym2.eq_swap]
    have hQ4 : #(O.biUnion Q) ≤ 4 := by
      calc #(O.biUnion Q) ≤ #(({a} ×ˢ N) ∪ (N ×ˢ {a})) := card_le_card hsubQ
        _ ≤ #({a} ×ˢ N) + #(N ×ˢ {a}) := card_union_le _ _
        _ = 4 := by rw [card_product, card_product, card_singleton, hN]
    have key : 3 * #O ≤ 3 * #U + 4 := by
      calc 3 * #O = ∑ _c ∈ O, 3 := by rw [sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ c ∈ O, #(B c) := sum_le_sum h3B
        _ ≤ ∑ c ∈ O, (#(P c) + #(Q c)) :=
          sum_le_sum fun c _ => (card_le_card (hBPQ c)).trans (card_union_le _ _)
        _ = #(O.biUnion P) + #(O.biUnion Q) := by
          rw [sum_add_distrib, card_biUnion hdisjP, card_biUnion hdisjQ]
        _ ≤ 3 * #U + 4 := Nat.add_le_add (hTP ▸ card_le_card hsubP) hQ4
    -- parity
    have heven : Even (Fintype.card V) := by
      have h := G.even_card_odd_degree_vertices
      have : ({v | Odd (G.degree v)} : Finset V) = univ := by
        ext v
        simp [h3 v, show Odd 3 by decide]
      rwa [this, card_univ] at h
    have hcardH : Nat.card ((⊤ : G'.Subgraph).deleteVerts u).verts + #U = Fintype.card V := by
      rw [Nat.card_coe_set_eq, Set.ncard_eq_toFinset_card']
      have h1 : ((⊤ : G'.Subgraph).deleteVerts u).verts.toFinset = univ.filter (· ∉ u) := by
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
    change Odd #O ↔ Odd (Nat.card ((⊤ : G'.Subgraph).deleteVerts u).verts) at hpar
    have hu' : #U < #O := by
      simpa [IsTutteViolator, U, O, Set.ncard_eq_toFinset_card'] using hu
    obtain ⟨k, hk⟩ := heven
    rw [Nat.odd_iff, Nat.odd_iff] at hpar
    omega
  obtain ⟨M, hM⟩ := hM'
  have hle : G' ≤ G := G.deleteEdges_le _
  let M₀ : G.Subgraph :=
    { verts := M.verts
      Adj := M.Adj
      adj_sub := fun h => hle (M.adj_sub h)
      edge_vert := M.edge_vert
      symm := M.symm }
  have hM₀ : M₀.IsPerfectMatching := by
    rw [Subgraph.isPerfectMatching_iff] at hM ⊢
    exact hM
  refine ⟨M₀, hM₀, ?_⟩
  obtain ⟨w, hw, -⟩ := Subgraph.isPerfectMatching_iff.1 hM a
  have hwb : w = b := by
    have h := (hG'adj a w).1 (M.adj_sub hw)
    by_contra hne
    refine h.2 ⟨Sym2.mem_mk_left _ _, fun heq => hne ?_⟩
    rcases Sym2.eq_iff.1 heq with ⟨-, h2⟩ | ⟨-, h2⟩
    · exact h2
    · exact absurd (h2 ▸ h.1) (G.loopless.irrefl a)
  rw [← hwb]
  exact hw

/-- Every edge of a bridgeless cubic graph is avoided by some perfect matching. -/
theorem SimpleGraph.exists_isPerfectMatching_not_adj_of_isRegularOfDegree_three_of_bridgeless
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (h3 : G.IsRegularOfDegree 3) (hb : ∀ e ∈ G.edgeSet, ¬ G.IsBridge e) {a b : V}
    (hab : G.Adj a b) : ∃ M : G.Subgraph, M.IsPerfectMatching ∧ ¬ M.Adj a b := by
  classical
  have h2 : 2 ≤ #((G.neighborFinset a).erase b) := by
    rw [card_erase_of_mem ((mem_neighborFinset _ _ _).2 hab), card_neighborFinset_eq_degree, h3 a]
  obtain ⟨c, hc⟩ := card_pos.1 (by omega : 0 < #((G.neighborFinset a).erase b))
  rw [mem_erase, mem_neighborFinset] at hc
  obtain ⟨M, hM, hac⟩ :=
    G.exists_isPerfectMatching_adj_of_isRegularOfDegree_three_of_bridgeless h3 hb hc.2
  refine ⟨M, hM, fun hab' => hc.1 ?_⟩
  obtain ⟨w, -, hw⟩ := Subgraph.isPerfectMatching_iff.1 hM a
  exact (hw c hac).trans (hw b hab').symm
