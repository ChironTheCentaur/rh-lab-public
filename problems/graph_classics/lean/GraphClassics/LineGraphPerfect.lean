import GraphClassics.PerfectClasses
import GraphClassics.KonigEdge

/-!
# Line graphs of bipartite graphs are perfect

For a bipartite graph `G`, the line graph `G.lineGraph` (Mathlib's) is perfect
(`GraphClassics.LineGraphPerfect.isPerfect_lineGraph`): a set `S` of edges is the edge set of a
bipartite graph, whose edges König colours with as many colours as its maximum degree, and the
edges at a vertex form a clique of the line graph. By the weak perfect graph theorem the
complement of the line graph is perfect too (`isPerfect_compl_lineGraph`); in Mathlib's terms it
is colourable with as many colours as its largest clique
(`colorable_compl_lineGraph_cliqueNum`). A clique of that complement is a matching of `G` and a
colour class is a set of pairwise-touching edges, which in a bipartite graph is a star, so this
says the edges are covered by `ν` stars: König's theorem `τ = ν`.
-/

set_option linter.unusedSectionVars false

open Finset GraphClassics.Perfect

namespace GraphClassics.LineGraphPerfect

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- **Line graphs of bipartite graphs are perfect** (König's edge colouring theorem). -/
theorem isPerfect_lineGraph (h2 : G.Colorable 2) : IsPerfect G.lineGraph := by
  classical
  intro S
  let s : Set (Sym2 V) := ((S.image Subtype.val : Finset (Sym2 V)) : Set (Sym2 V))
  let H : SimpleGraph V := SimpleGraph.fromEdgeSet s
  have hsG : s ⊆ G.edgeSet := by
    intro e he
    simp only [s, coe_image, Set.mem_image, mem_coe] at he
    obtain ⟨e', -, rfl⟩ := he
    exact e'.2
  have hsdiag : ∀ e ∈ s, e ∉ Sym2.diagSet := fun e he hd =>
    G.not_isDiag_of_mem_edgeSet (hsG he) hd
  have hHedge : H.edgeSet = s := by
    rw [SimpleGraph.edgeSet_fromEdgeSet]
    ext e
    exact ⟨fun h => h.1, fun h => ⟨h, hsdiag e h⟩⟩
  have hHG : H ≤ G := (SimpleGraph.fromEdgeSet_le G).2 fun e he => hsG he.1
  obtain ⟨f, hflt, hfp⟩ := SimpleGraph.exists_edgeColoring_of_colorable_two H (h2.mono_left hHG)
  have hdeg : H.maxDegree ≤ cliqueNumOn G.lineGraph S := by
    refine SimpleGraph.maxDegree_le_of_forall_degree_le _ _ fun v => ?_
    let T : Finset G.edgeSet := S.filter fun e => v ∈ (e : Sym2 V)
    have hT : G.lineGraph.IsClique (T : Set G.edgeSet) := by
      intro x hx y hy hxy
      simp only [T, coe_filter, Set.mem_ofPred_eq] at hx hy
      exact SimpleGraph.lineGraph_adj_iff_exists.2 ⟨hxy, v, hx.2, hy.2⟩
    refine le_trans ?_ (card_le_cliqueNumOn (filter_subset _ _) hT)
    rw [← SimpleGraph.card_incidenceFinset_eq_degree]
    refine le_trans (card_le_card fun e he => ?_) (card_image_le (f := Subtype.val) (s := T))
    rw [SimpleGraph.mem_incidenceFinset] at he
    obtain ⟨he, hve⟩ := he
    rw [hHedge] at he
    simp only [s, coe_image, Set.mem_image, mem_coe] at he
    obtain ⟨e', he', rfl⟩ := he
    exact mem_image.2 ⟨e', mem_filter.2 ⟨he', hve⟩, rfl⟩
  have hmemH : ∀ e ∈ S, (e : Sym2 V) ∈ H.edgeSet := fun e he => by
    rw [hHedge]
    exact mem_coe.2 (mem_image_of_mem _ he)
  refine ⟨fun e => f e, fun e he => (hflt _ (hmemH e he)).trans_le hdeg, ?_⟩
  intro x hx y hy hxy
  obtain ⟨hne, v, hvx, hvy⟩ := SimpleGraph.lineGraph_adj_iff_exists.1 hxy
  exact hfp _ (hmemH x hx) _ (hmemH y hy) (fun h => hne (Subtype.ext h)) v hvx hvy

/-- **Complements of line graphs of bipartite graphs are perfect.** -/
theorem isPerfect_compl_lineGraph (h2 : G.Colorable 2) : IsPerfect G.lineGraphᶜ :=
  isPerfect_compl_iff.2 (isPerfect_lineGraph h2)

/-- In Mathlib's terms: for bipartite `G`, the complement of the line graph is colourable with
as many colours as its largest clique (a clique there is a matching of `G`). -/
theorem colorable_compl_lineGraph_cliqueNum (h2 : G.Colorable 2) :
    G.lineGraphᶜ.Colorable G.lineGraphᶜ.cliqueNum :=
  GraphClassics.PerfectClasses.colorable_cliqueNum_of_isPerfect (isPerfect_compl_lineGraph h2)

end GraphClassics.LineGraphPerfect
