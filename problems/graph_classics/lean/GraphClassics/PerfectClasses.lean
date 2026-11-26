import GraphClassics.Perfect
import GraphClassics.Chordal

/-!
# Classes of perfect graphs

With the definitions of `GraphClassics.Perfect`:

* bipartite graphs (`G.Colorable 2`) are perfect, and so, by the weak perfect graph theorem, are
  their complements (`GraphClassics.PerfectClasses.isPerfect_compl_of_colorable_two`). In
  Mathlib's own terms the complement of a bipartite graph has chromatic number at most its clique
  number (`GraphClassics.PerfectClasses.colorable_compl_cliqueNum_of_colorable_two`): the vertices
  of a bipartite graph are covered by `α` edges and single vertices, which by Gallai's identities is
  König's theorem (a largest matching equals a smallest vertex cover);
* chordal graphs are perfect (Berge 1960), and so are their complements;
* a perfect graph is colourable with `cliqueNum` colours, in Mathlib's `Colorable` and
  `cliqueNum` (`GraphClassics.PerfectClasses.colorable_cliqueNum_of_isPerfect`).

## Proof

A vertex set inside which every clique has at most `k` vertices is coloured below `k` by removing
a simplicial vertex, whose neighbours in the set form with it a clique, so a colour is free
(the induction of `GraphClassics.Chordal.exists_coloring`, run inside the set). For a bipartite
graph, a set whose largest clique has one vertex has no edge, and a set with an edge uses the two
colours.
-/

set_option linter.unusedSectionVars false

open Finset GraphClassics.Perfect GraphClassics.Chordal

namespace GraphClassics.PerfectClasses

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

/-- Inside a chordal graph, a vertex set whose cliques have at most `k` vertices is properly
colourable below `k`. -/
lemma colorableOn_of_isChordal (hG : IsChordal G) {k : ℕ} :
    ∀ (n : ℕ) (U : Finset V), #U = n →
      (∀ t ⊆ U, G.IsClique (t : Set V) → #t ≤ k) → ColorableOn G U k := by
  classical
  intro n
  induction n with
  | zero =>
    intro U hU _
    rw [card_eq_zero] at hU
    subst hU
    exact ⟨fun _ => 0, by simp, by simp⟩
  | succ n ih =>
  intro U hU hk
  obtain ⟨v, hvU, hv⟩ := exists_simp hG U (card_pos.1 (by omega))
  obtain ⟨f, hf, hfp⟩ := ih (U.erase v) (by rw [card_erase_of_mem hvU]; omega)
    fun t ht htc => hk t (ht.trans (erase_subset _ _)) htc
  let N : Finset V := U.filter (G.Adj v)
  have hvN : v ∉ N := by simp [N]
  have hNk : #N < k := by
    have hcl : G.IsClique ((insert v N : Finset V) : Set V) := by
      intro x hx y hy hxy
      simp only [N, coe_insert, coe_filter, Set.mem_insert_iff, Set.mem_ofPred_eq] at hx hy
      rcases hx with rfl | ⟨hxU, hvx⟩ <;> rcases hy with rfl | ⟨hyU, hvy⟩
      · exact absurd rfl hxy
      · exact hvy
      · exact hvx.symm
      · exact hv x hxU y hyU hvx hvy hxy
    have := hk (insert v N) (insert_subset hvU (filter_subset _ _)) hcl
    rw [card_insert_of_notMem hvN] at this
    omega
  obtain ⟨c, hc, hcN⟩ := exists_mem_notMem_of_card_lt_card (s := N.image f) (t := range k)
    (by rw [card_range]; exact card_image_le.trans_lt hNk)
  have hck : c < k := mem_range.1 hc
  refine ⟨Function.update f v c, fun x hx => ?_, fun x hx y hy hxy => ?_⟩
  · by_cases hxv : x = v
    · subst hxv
      simpa using hck
    · rw [Function.update_of_ne hxv]
      exact hf x (mem_erase.2 ⟨hxv, hx⟩)
  · have hfree : ∀ y ∈ U, G.Adj v y → f y ≠ c := fun y hy hvy h =>
      hcN (mem_image.2 ⟨y, mem_filter.2 ⟨hy, hvy⟩, h⟩)
    by_cases hxv : x = v
    · subst hxv
      have hyv : y ≠ x := hxy.ne.symm
      rw [Function.update_self, Function.update_of_ne hyv]
      exact (hfree y hy hxy).symm
    · by_cases hyv : y = v
      · subst hyv
        rw [Function.update_self, Function.update_of_ne hxv]
        exact hfree x hx hxy.symm
      · rw [Function.update_of_ne hxv, Function.update_of_ne hyv]
        exact hfp x (mem_erase.2 ⟨hxv, hx⟩) y (mem_erase.2 ⟨hyv, hy⟩) hxy

/-- **Chordal graphs are perfect** (Berge 1960). -/
theorem isPerfect_of_isChordal (hG : IsChordal G) : IsPerfect G :=
  fun S => colorableOn_of_isChordal hG _ S rfl fun _ ht htc => card_le_cliqueNumOn ht htc

/-- **Complements of chordal graphs are perfect.** -/
theorem isPerfect_compl_of_isChordal (hG : IsChordal G) : IsPerfect Gᶜ :=
  isPerfect_compl_iff.2 (isPerfect_of_isChordal hG)

/-- **Bipartite graphs are perfect.** -/
theorem isPerfect_of_colorable_two (hG : G.Colorable 2) : IsPerfect G := by
  obtain ⟨col⟩ := hG
  intro S
  by_cases hedge : ∃ x ∈ S, ∃ y ∈ S, G.Adj x y
  · obtain ⟨x, hx, y, hy, hxy⟩ := hedge
    have h2 : 2 ≤ cliqueNumOn G S := by
      have hc : G.IsClique (({x, y} : Finset V) : Set V) := by
        rw [coe_pair]
        exact SimpleGraph.isClique_pair.2 fun _ => hxy
      have := card_le_cliqueNumOn (insert_subset hx (singleton_subset_iff.2 hy)) hc
      rwa [card_pair hxy.ne] at this
    refine ⟨fun v => (col v).val, fun v _ => (col v).isLt.trans_le h2, ?_⟩
    intro a _ b _ hab h
    exact col.valid hab (Fin.ext h)
  · push Not at hedge
    by_cases hS : S.Nonempty
    · obtain ⟨x, hx⟩ := hS
      have h1 : 1 ≤ cliqueNumOn G S := by
        have := card_le_cliqueNumOn (G := G) (singleton_subset_iff.2 hx) (by simp)
        rwa [card_singleton] at this
      exact ⟨fun _ => 0, fun _ _ => h1, fun a ha b hb hab => absurd hab (hedge a ha b hb)⟩
    · rw [not_nonempty_iff_eq_empty] at hS
      subst hS
      exact ⟨fun _ => 0, by simp, by simp⟩

/-- **Complements of bipartite graphs are perfect** (König's theorem, through the weak perfect
graph theorem). -/
theorem isPerfect_compl_of_colorable_two (hG : G.Colorable 2) : IsPerfect Gᶜ :=
  isPerfect_compl_iff.2 (isPerfect_of_colorable_two hG)

/-- **A perfect graph is colourable with `cliqueNum` colours**, in Mathlib's terms. -/
theorem colorable_cliqueNum_of_isPerfect (hG : IsPerfect G) : G.Colorable G.cliqueNum := by
  obtain ⟨c, hlt, hc⟩ := hG univ
  obtain ⟨t, -, htc, ht⟩ := exists_clique (G := G) (univ : Finset V)
  have hle : cliqueNumOn G univ ≤ G.cliqueNum := ht ▸ htc.card_le_cliqueNum
  exact ⟨SimpleGraph.Coloring.mk
    (fun x => (⟨c x, (hlt x (mem_univ x)).trans_le hle⟩ : Fin G.cliqueNum))
    fun {x y} hxy h => hc x (mem_univ x) y (mem_univ y) hxy (congrArg Fin.val h)⟩

/-- **König's theorem in colouring form**: the complement of a bipartite graph is colourable with
as many colours as its largest clique. -/
theorem colorable_compl_cliqueNum_of_colorable_two (hG : G.Colorable 2) :
    Gᶜ.Colorable Gᶜ.cliqueNum :=
  colorable_cliqueNum_of_isPerfect (isPerfect_compl_of_colorable_two hG)

/-- **Chordal graphs in Mathlib's terms**: the complement of a chordal graph is colourable with
as many colours as its largest clique. -/
theorem colorable_compl_cliqueNum_of_isChordal (hG : IsChordal G) :
    Gᶜ.Colorable Gᶜ.cliqueNum :=
  colorable_cliqueNum_of_isPerfect (isPerfect_compl_of_isChordal hG)

end GraphClassics.PerfectClasses
