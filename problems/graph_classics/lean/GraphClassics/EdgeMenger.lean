import GraphClassics.Menger
import Mathlib.Combinatorics.SimpleGraph.Connectivity.EdgeConnectivity
import Mathlib.Combinatorics.SimpleGraph.LineGraph
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges

/-!
# Menger's theorem for edges

Two distinct vertices `u`, `v` of a finite graph are `k`-edge-reachable in Mathlib's sense
(`SimpleGraph.IsEdgeReachable`: they stay connected after deleting fewer than `k` edges) if and only
if they are joined by `k` pairwise edge-disjoint paths (Menger 1927; Ford–Fulkerson 1956):
`SimpleGraph.isEdgeReachable_iff_exists_edgeDisjoint_paths`.

## Proof

Apply the vertex form (`GraphClassics.Menger.exists_disjoint_paths`) to the line graph, with `A`
the edges at `u` and `B` the edges at `v`. A `u`–`v` path of `G` avoiding a set of edges gives an
`A`–`B` path of the line graph avoiding it, so a small separator would be a small edge cut. Back in
`G`, the edges of an `A`–`B` path of the line graph connect `u` to `v`, so they contain a `u`–`v`
path; disjoint families of edges give edge-disjoint paths. The converse is pigeonhole: fewer than
`k` deleted edges miss one of the `k` paths.
-/

set_option linter.unusedSectionVars false

open Finset

namespace GraphClassics.EdgeMenger

open GraphClassics.Menger SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The edges at `w`, as vertices of the line graph. -/
def at' (G : SimpleGraph V) [DecidableRel G.Adj] (w : V) : Finset G.edgeSet :=
  univ.filter fun e => w ∈ (e : Sym2 V)

lemma isChain_and {R S : α → α → Prop} : ∀ {l : List α}, l.IsChain R → l.IsChain S →
    l.IsChain fun a b => R a b ∧ S a b
  | [], _, _ => List.isChain_nil
  | [a], _, _ => List.isChain_singleton a
  | a :: b :: l, h₁, h₂ => by
    rw [List.isChain_cons_cons] at h₁ h₂ ⊢
    exact ⟨⟨h₁.1, h₂.1⟩, isChain_and h₁.2 h₂.2⟩

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
lemma darts_getLast_snd : ∀ {u v : V} (p : G.Walk u v) (h : p.darts ≠ []),
    (p.darts.getLast h).snd = v
  | _, _, .nil, h => absurd rfl h
  | _, _, .cons _ .nil, _ => rfl
  | _, _, .cons _ (.cons h'' p), _ => by
    simp only [Walk.darts_cons]
    rw [List.getLast_cons (by simp)]
    exact darts_getLast_snd (.cons h'' p) (by simp)

/-- A `u`–`v` path of `G` (`u ≠ v`) lists, edge by edge, an `A`–`B` path of the line graph. -/
lemma isABPath_lineGraph {u v : V} (huv : u ≠ v) {p : G.Walk u v} (hp : p.IsPath) :
    ∃ q : List G.edgeSet, IsABPath G.lineGraph (at' G u) (at' G v) q ∧
      q.map Subtype.val = p.edges := by
  let toE : G.Dart → G.edgeSet := fun d => ⟨d.edge, d.edge_mem⟩
  refine ⟨p.darts.map toE, ⟨?_, ?_, ?_⟩, ?_⟩
  · refine List.Nodup.of_map Subtype.val ?_
    rw [List.map_map]
    exact hp.isTrail.edges_nodup
  · have h1 : List.IsChain (fun e f : G.edgeSet => ∃ w, w ∈ (e : Sym2 V) ∧ w ∈ (f : Sym2 V))
        (p.darts.map toE) := by
      rw [List.isChain_map]
      exact p.isChain_dartAdj_darts.imp fun d d' h =>
        ⟨d.snd, Sym2.mem_mk_right _ _, by
          show d.snd ∈ s(d'.fst, d'.snd)
          rw [show d.snd = d'.fst from h]; exact Sym2.mem_mk_left _ _⟩
    have h2 : (p.darts.map toE).IsChain (· ≠ ·) := by
      have : (p.darts.map toE).Nodup := List.Nodup.of_map Subtype.val (by
        rw [List.map_map]; exact hp.isTrail.edges_nodup)
      exact List.Pairwise.isChain this
    exact (isChain_and h2 h1).imp fun e f h => lineGraph_adj_iff_exists.2 h
  · have hne : p.darts ≠ [] := by
      cases p with
      | nil => exact absurd rfl huv
      | cons h p' => simp
    refine ⟨by simpa using hne, ?_, ?_⟩
    · cases p with
      | nil => exact absurd rfl huv
      | cons h p' =>
        simp only [Walk.darts_cons, List.map_cons, List.head_cons]
        exact mem_filter.2 ⟨mem_univ _, Sym2.mem_mk_left _ _⟩
    · rw [List.getLast_map]
      refine mem_filter.2 ⟨mem_univ _, ?_⟩
      show v ∈ s((p.darts.getLast hne).fst, (p.darts.getLast hne).snd)
      rw [darts_getLast_snd p hne]
      exact Sym2.mem_mk_right _ _
  · rw [List.map_map]; rfl

/-- The edges of an `A`–`B` path of the line graph contain a `u`–`v` path of `G`. -/
lemma exists_path_of_isABPath {u v : V} {q : List G.edgeSet}
    (hq : IsABPath G.lineGraph (at' G u) (at' G v) q) :
    ∃ P : G.Walk u v, P.IsPath ∧ ∀ e ∈ P.edges, e ∈ q.map Subtype.val := by
  let H : SimpleGraph V := SimpleGraph.fromEdgeSet {e | e ∈ q.map Subtype.val}
  -- within one edge of `q`, reachability from `u` spreads to both ends
  have hedge : ∀ e ∈ q, ∀ x ∈ (e : Sym2 V), H.Reachable u x → ∀ w ∈ (e : Sym2 V),
      H.Reachable u w := by
    intro e he x hx hux w hw
    have hspec := Sym2.other_spec hx
    rw [← hspec, Sym2.mem_iff] at hw
    rcases hw with rfl | rfl
    · exact hux
    by_cases hxw : x = Sym2.Mem.other hx
    · exact hxw ▸ hux
    refine hux.trans (SimpleGraph.Adj.reachable ?_)
    rw [SimpleGraph.fromEdgeSet_adj]
    refine ⟨?_, hxw⟩
    rw [hspec]
    exact List.mem_map_of_mem he
  have hall : ∀ (l : List G.edgeSet), l.IsChain G.lineGraph.Adj → (∀ e ∈ l, e ∈ q) →
      ∀ (hne : l ≠ []) (x : V), x ∈ ((l.head hne : G.edgeSet) : Sym2 V) → H.Reachable u x →
      ∀ e ∈ l, ∀ w ∈ (e : Sym2 V), H.Reachable u w := by
    intro l
    induction l with
    | nil => intro _ _ hne; exact absurd rfl hne
    | cons a l ih =>
      intro hch hlq _ x hx hux e he w hw
      have ha := hedge a (hlq a List.mem_cons_self) x hx hux
      rcases List.mem_cons.1 he with rfl | he
      · exact ha w hw
      obtain ⟨b, l', rfl⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_mem he)
      obtain ⟨-, z, hza, hzb⟩ := lineGraph_adj_iff_exists.1 (List.isChain_cons_cons.1 hch).1
      exact ih (List.isChain_cons_cons.1 hch).2 (fun f hf => hlq f (List.mem_cons_of_mem _ hf))
        (List.cons_ne_nil _ _) z hzb (ha z hza) e he w hw
  obtain ⟨-, hch, hne, hu, hv⟩ := hq
  have hreach : H.Reachable u v :=
    hall q hch (fun e he => he) hne u (mem_filter.1 hu).2 (SimpleGraph.Reachable.refl u)
      _ (List.getLast_mem hne) v (mem_filter.1 hv).2
  obtain ⟨W⟩ := hreach
  have hWq : ∀ e ∈ W.edges, e ∈ q.map Subtype.val := fun e he => by
    have := W.edges_subset_edgeSet he
    rw [SimpleGraph.edgeSet_fromEdgeSet] at this
    exact this.1
  have hWG : ∀ e ∈ W.edges, e ∈ G.edgeSet := fun e he => by
    obtain ⟨f, -, rfl⟩ := List.mem_map.1 (hWq e he)
    exact f.2
  refine ⟨(W.transfer G hWG).bypass, Walk.bypass_isPath _, fun e he => ?_⟩
  have := Walk.edges_bypass_subset_edges _ he
  rw [Walk.edges_transfer] at this
  exact hWq e this

end GraphClassics.EdgeMenger

open GraphClassics.Menger GraphClassics.EdgeMenger in
/-- **Menger's theorem for edges** (Menger 1927; Ford–Fulkerson 1956): two distinct vertices stay
connected after deleting any fewer than `k` edges (Mathlib's `IsEdgeReachable`) if and only if
they are joined by `k` pairwise edge-disjoint paths. -/
theorem SimpleGraph.isEdgeReachable_iff_exists_edgeDisjoint_paths {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {u v : V} (huv : u ≠ v) (k : ℕ) :
    G.IsEdgeReachable k u v ↔ ∃ P : Fin k → G.Walk u v, (∀ i, (P i).IsPath) ∧
      ∀ i j, i ≠ j → (P i).edges.Disjoint (P j).edges := by
  constructor
  · intro h
    -- every `A`–`B` separator of the line graph has at least `k` edges
    have hsep : ∀ X, Separates G.lineGraph (at' G u) (at' G v) X → k ≤ #X := by
      intro X hX
      by_contra hlt
      push Not at hlt
      let s : Set (Sym2 V) := ↑(X.image Subtype.val)
      have hs : s.encard < k := by
        rw [Set.encard_coe_eq_coe_finsetCard]
        exact_mod_cast (card_image_le).trans_lt hlt
      obtain ⟨W⟩ := h hs
      have hWG : ∀ e ∈ W.bypass.edges, e ∈ G.edgeSet := fun e he => by
        have := W.bypass.edges_subset_edgeSet he
        rw [SimpleGraph.edgeSet_deleteEdges] at this
        exact this.1
      have hWs : ∀ e ∈ W.bypass.edges, e ∉ s := fun e he => by
        have := W.bypass.edges_subset_edgeSet he
        rw [SimpleGraph.edgeSet_deleteEdges] at this
        exact this.2
      let P := W.bypass.transfer G hWG
      obtain ⟨q, hq, hqP⟩ := isABPath_lineGraph huv (W.bypass_isPath.transfer hWG : P.IsPath)
      obtain ⟨e, he, heX⟩ := hX q hq
      have : (e : Sym2 V) ∈ P.edges := by
        rw [← hqP]; exact List.mem_map_of_mem he
      rw [Walk.edges_transfer] at this
      exact hWs _ this (by simp [s, heX])
    obtain ⟨PP, hcard, hPP, hd⟩ := exists_disjoint_paths G.lineGraph (at' G u) (at' G v) k hsep
    have hlift : ∀ q ∈ PP, ∃ P : G.Walk u v, P.IsPath ∧ ∀ e ∈ P.edges, e ∈ q.map Subtype.val :=
      fun q hq => exists_path_of_isABPath (hPP q hq)
    choose f hf hfq using hlift
    let ι : Fin k ≃ PP := (PP.equivFin.trans (finCongr hcard)).symm
    refine ⟨fun i => f (ι i) (ι i).2, fun i => hf _ (ι i).2, fun i j hij e hei hej => ?_⟩
    have hne : (ι i : List G.edgeSet) ≠ ι j := fun h' => hij (ι.injective (Subtype.ext h'))
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 (hfq _ (ι i).2 e hei)
    obtain ⟨b, hb, hab⟩ := List.mem_map.1 (hfq _ (ι j).2 _ hej)
    exact hd _ (ι i).2 _ (ι j).2 hne ha (Subtype.ext hab ▸ hb)
  · rintro ⟨P, hP, hd⟩ s hs
    -- some path avoids `s`
    obtain ⟨i, hi⟩ : ∃ i, ∀ e ∈ (P i).edges, e ∉ s := by
      by_contra hno
      push Not at hno
      choose f hfP hfs using hno
      have hinj : Function.Injective f := fun i j hij => by
        by_contra hne
        exact hd i j hne (hfP i) (hij ▸ hfP j)
      have := Set.encard_le_encard (Set.range_subset_iff.2 hfs)
      rw [hinj.encard_range, ENat.card_eq_coe_fintype_card, Fintype.card_fin] at this
      exact absurd (this.trans_lt hs) (lt_irrefl _)
    refine ((P i).transfer (G.deleteEdges s) fun e he => ?_).reachable
    rw [SimpleGraph.edgeSet_deleteEdges]
    exact ⟨(P i).edges_subset_edgeSet he, hi e he⟩

/-- A finite graph is `k`-edge-connected (Mathlib's `IsEdgeConnected`) if and only if any two
distinct vertices are joined by `k` pairwise edge-disjoint paths. -/
theorem SimpleGraph.isEdgeConnected_iff_exists_edgeDisjoint_paths {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    G.IsEdgeConnected k ↔ ∀ u v, u ≠ v → ∃ P : Fin k → G.Walk u v, (∀ i, (P i).IsPath) ∧
      ∀ i j, i ≠ j → (P i).edges.Disjoint (P j).edges := by
  constructor
  · intro h u v huv
    exact (G.isEdgeReachable_iff_exists_edgeDisjoint_paths huv k).1 (h u v)
  · intro h u v
    by_cases huv : u = v
    · exact huv ▸ SimpleGraph.IsEdgeReachable.refl u
    · exact (G.isEdgeReachable_iff_exists_edgeDisjoint_paths huv k).2 (h u v huv)
