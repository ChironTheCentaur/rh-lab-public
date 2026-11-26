import GraphClassics.GraphicMatroid
import GraphClassics.TreeCenter

/-!
# Forests have `n - c` edges, and the rank of the graphic matroid

For a finite graph with `n` vertices, `m` edges and `c` connected components (Mathlib's
`ConnectedComponent`, counted with `Nat.card`):

* `GraphClassics.ForestRank.card_connectedComponent_deleteEdges`: deleting a bridge raises the
  number of components by exactly one;
* `GraphClassics.ForestRank.IsAcyclic.card_edgeSet_add_card_connectedComponent`: a forest has
  `m + c = n`;
* `GraphClassics.ForestRank.card_le_card_edgeSet_add_card_connectedComponent`: every finite graph
  has `n ≤ m + c`;
* `GraphClassics.ForestRank.card_edgeSet_add_card_connectedComponent_eq_iff`: `m + c = n` exactly
  when the graph is acyclic;
* `GraphClassics.ForestRank.ncard_add_card_connectedComponent_of_maximal`: every maximal acyclic
  set of edges of `G` (a spanning forest, a base of `GraphicMatroid.graphicMatroid G`) has
  `n - c(G)` edges, so the graphic matroid has rank `n - c`.

## Proof

Deleting a bridge `uv` sends each component of `G - uv` into a component of `G`; the component of
`u` has the two preimages `[u]` and `[v]`, and every other component one. Induction on the edges of
a forest, every edge being a bridge, gives `m + c = n`. A spanning forest `T` of `G` with the same
reachability (Mathlib's `exists_isAcyclic_reachable_eq_le`) has `c(T) = c(G)`, which gives
`n ≤ m + c` with equality only when `T = G`. Every acyclic edge set `F ⊆ E(G)` has
`|F| = n - c(F) ≤ n - c(G) = |E(T)|`, so `E(T)` is a maximal acyclic set, and all maximal ones have
its size by `GraphicMatroid.ncard_eq_of_maximal_isAcyclic`.
-/

open Finset SimpleGraph

namespace GraphClassics.ForestRank

variable {V : Type*}

/-- **Deleting a bridge** raises the number of connected components by one. -/
theorem card_connectedComponent_deleteEdges [Finite V] {G : SimpleGraph V} {u v : V}
    (huv : G.Adj u v) (hbr : ¬ (G.deleteEdges {s(u, v)}).Reachable u v) :
    Nat.card (G.deleteEdges {s(u, v)}).ConnectedComponent = Nat.card G.ConnectedComponent + 1 := by
  classical
  set H := G.deleteEdges {s(u, v)} with hH
  have hle : H ≤ G := G.deleteEdges_le _
  let f : H.ConnectedComponent → G.ConnectedComponent := fun C => C.map (Hom.ofLE hle)
  have hf : ∀ z, f (H.connectedComponentMk z) = G.connectedComponentMk z := fun _ => rfl
  have := Fintype.ofFinite H.ConnectedComponent
  have := Fintype.ofFinite G.ConnectedComponent
  have h2 : #{d ∈ (univ : Finset H.ConnectedComponent) | f d = G.connectedComponentMk u} = 2 := by
    have : ({d ∈ (univ : Finset H.ConnectedComponent) | f d = G.connectedComponentMk u}) =
        {H.connectedComponentMk u, H.connectedComponentMk v} := by
      ext d
      induction d using ConnectedComponent.ind with
      | h z =>
      simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton, hf,
        ConnectedComponent.eq]
      constructor
      · rintro ⟨p⟩
        exact GraphClassics.TreeCenter.reach_or huv p
      · rintro (h | h)
        · exact h.mono hle
        · exact (h.mono hle).trans huv.reachable.symm
    rw [this, card_pair]
    rw [Ne, ConnectedComponent.eq]
    exact hbr
  have h1 : ∀ c ∈ univ.erase (G.connectedComponentMk u),
      #{d ∈ (univ : Finset H.ConnectedComponent) | f d = c} = 1 := by
    intro c hc
    induction c using ConnectedComponent.ind with
    | h y =>
    have hyu : ¬ G.Reachable y u := fun h => (mem_erase.1 hc).1 (ConnectedComponent.eq.2 h)
    rw [card_eq_one]
    refine ⟨H.connectedComponentMk y, ?_⟩
    ext d
    induction d using ConnectedComponent.ind with
    | h z =>
    simp only [mem_filter, mem_univ, true_and, mem_singleton, hf, ConnectedComponent.eq]
    constructor
    · rintro ⟨p⟩
      rw [hH, reachable_deleteEdges_iff_exists_walk]
      refine ⟨p, fun he => hyu ?_⟩
      exact ⟨(p.dropUntil u (p.fst_mem_support_of_mem_edges he)).reverse⟩
    · intro h
      exact h.mono hle
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← Finset.card_univ,
    Finset.card_eq_sum_card_fiberwise (f := f) (t := univ) (fun _ _ => mem_univ _),
    ← Finset.add_sum_erase _ _ (mem_univ (G.connectedComponentMk u)), h2, sum_congr rfl h1,
    sum_const, card_erase_of_mem (mem_univ _), card_univ, smul_eq_mul, mul_one]
  have : 0 < Fintype.card G.ConnectedComponent := Fintype.card_pos_iff.2 ⟨G.connectedComponentMk u⟩
  omega

/-- The edgeless graph has one component per vertex. -/
lemma card_connectedComponent_bot [Finite V] :
    Nat.card (⊥ : SimpleGraph V).ConnectedComponent = Nat.card V := by
  refine (Nat.card_eq_of_bijective (⊥ : SimpleGraph V).connectedComponentMk
    ⟨fun x y h => reachable_bot.1 (ConnectedComponent.eq.1 h), fun c => ?_⟩).symm
  induction c using ConnectedComponent.ind with
  | h v => exact ⟨v, rfl⟩

/-- Two graphs `T ≤ G` with the same reachability have the same number of components. -/
lemma card_connectedComponent_eq_of_reachable_eq {T G : SimpleGraph V} (hle : T ≤ G)
    (h : T.Reachable = G.Reachable) :
    Nat.card T.ConnectedComponent = Nat.card G.ConnectedComponent := by
  refine Nat.card_eq_of_bijective (fun C => C.map (Hom.ofLE hle)) ⟨fun C D hCD => ?_, fun c => ?_⟩
  · induction C using ConnectedComponent.ind with
    | h x =>
    induction D using ConnectedComponent.ind with
    | h y =>
    have hxy : G.Reachable x y := ConnectedComponent.eq.1 hCD
    rw [← h] at hxy
    exact ConnectedComponent.eq.2 hxy
  · induction c using ConnectedComponent.ind with
    | h v => exact ⟨T.connectedComponentMk v, rfl⟩

/-- A subgraph has at least as many components as the graph. -/
lemma card_connectedComponent_le_of_le [Finite V] {T G : SimpleGraph V} (hle : T ≤ G) :
    Nat.card G.ConnectedComponent ≤ Nat.card T.ConnectedComponent := by
  refine Nat.card_le_card_of_surjective (fun C => C.map (Hom.ofLE hle)) fun c => ?_
  induction c using ConnectedComponent.ind with
  | h v => exact ⟨T.connectedComponentMk v, rfl⟩

variable [Fintype V] [DecidableEq V]

/-- **A forest has `n - c` edges**, for a finite set of edges. -/
theorem card_add_card_connectedComponent (S : Finset (Sym2 V)) (hd : ∀ e ∈ S, ¬ e.IsDiag)
    (hac : (fromEdgeSet (S : Set (Sym2 V))).IsAcyclic) :
    #S + Nat.card (fromEdgeSet (S : Set (Sym2 V))).ConnectedComponent = Fintype.card V := by
  induction S using Finset.strongInduction with
  | H S ih =>
  rcases S.eq_empty_or_nonempty with rfl | ⟨e, he⟩
  · simp [fromEdgeSet_empty, card_connectedComponent_bot, Nat.card_eq_fintype_card]
  induction e using Sym2.ind with
  | _ a b =>
  have hab : (fromEdgeSet (S : Set (Sym2 V))).Adj a b :=
    (fromEdgeSet_adj _).2 ⟨he, fun h => hd _ he (Sym2.mk_isDiag_iff.2 h)⟩
  have hdel : fromEdgeSet ((S.erase s(a, b) : Finset _) : Set (Sym2 V)) =
      (fromEdgeSet (S : Set (Sym2 V))).deleteEdges {s(a, b)} := by
    ext x y
    simp only [fromEdgeSet_adj, deleteEdges_adj, coe_erase, Set.mem_sdiff, mem_coe,
      Set.mem_singleton_iff]
    tauto
  have hbr : ¬ ((fromEdgeSet (S : Set (Sym2 V))).deleteEdges {s(a, b)}).Reachable a b :=
    isBridge_iff.1 (isAcyclic_iff_forall_adj_isBridge.1 hac hab)
  have hind := ih (S.erase s(a, b)) (erase_ssubset he) (fun e he => hd e (mem_of_mem_erase he))
    (hac.anti (fromEdgeSet_mono (coe_subset.2 (erase_subset _ _))))
  rw [hdel, card_connectedComponent_deleteEdges hab hbr, card_erase_of_mem he] at hind
  have := card_pos.2 ⟨_, he⟩
  omega

/-- The same count for a set of edges. -/
theorem ncard_add_card_connectedComponent (F : Set (Sym2 V)) (hd : ∀ e ∈ F, ¬ e.IsDiag)
    (hac : (fromEdgeSet F).IsAcyclic) :
    F.ncard + Nat.card (fromEdgeSet F).ConnectedComponent = Fintype.card V := by
  have h := card_add_card_connectedComponent F.toFinite.toFinset (by simpa using hd)
    (by simpa using hac)
  simp only [Set.Finite.coe_toFinset] at h
  rwa [Set.ncard_eq_toFinset_card F]

variable {G : SimpleGraph V}

/-- **A finite forest with `n` vertices and `c` components has `n - c` edges.** -/
theorem IsAcyclic.card_edgeSet_add_card_connectedComponent (hG : G.IsAcyclic) :
    Nat.card G.edgeSet + Nat.card G.ConnectedComponent = Fintype.card V := by
  have h := ncard_add_card_connectedComponent G.edgeSet (fun _ he => G.not_isDiag_of_mem_edgeSet he)
    (by rwa [fromEdgeSet_edgeSet])
  rwa [fromEdgeSet_edgeSet, ← Nat.card_coe_set_eq] at h

/-- **Every finite graph has `n ≤ m + c`.** -/
theorem card_le_card_edgeSet_add_card_connectedComponent (G : SimpleGraph V) :
    Fintype.card V ≤ Nat.card G.edgeSet + Nat.card G.ConnectedComponent := by
  obtain ⟨T, hle, hT, hreach⟩ := G.exists_isAcyclic_reachable_eq_le
  have h := IsAcyclic.card_edgeSet_add_card_connectedComponent hT
  rw [card_connectedComponent_eq_of_reachable_eq hle hreach] at h
  have : Nat.card T.edgeSet ≤ Nat.card G.edgeSet :=
    Nat.card_mono (Set.toFinite _) (edgeSet_subset_edgeSet.2 hle)
  omega

/-- **`m + c = n` exactly for forests.** -/
theorem card_edgeSet_add_card_connectedComponent_eq_iff :
    Nat.card G.edgeSet + Nat.card G.ConnectedComponent = Fintype.card V ↔ G.IsAcyclic := by
  refine ⟨fun h => ?_, fun h => IsAcyclic.card_edgeSet_add_card_connectedComponent h⟩
  obtain ⟨T, hle, hT, hreach⟩ := G.exists_isAcyclic_reachable_eq_le
  have hT' := IsAcyclic.card_edgeSet_add_card_connectedComponent hT
  rw [card_connectedComponent_eq_of_reachable_eq hle hreach] at hT'
  have hE : T.edgeSet = G.edgeSet := by
    refine Set.eq_of_subset_of_ncard_le (edgeSet_subset_edgeSet.2 hle) ?_ (Set.toFinite _)
    rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
    omega
  rw [edgeSet_inj] at hE
  exact hE ▸ hT

/-- **Rank of the graphic matroid**: every maximal acyclic set of edges of a finite graph `G` (a
spanning forest) has `n - c(G)` edges. -/
theorem ncard_add_card_connectedComponent_of_maximal {F : Set (Sym2 V)}
    (hF : Maximal (fun S => S ⊆ G.edgeSet ∧ (fromEdgeSet S).IsAcyclic) F) :
    F.ncard + Nat.card G.ConnectedComponent = Fintype.card V := by
  obtain ⟨T, hle, hT, hreach⟩ := G.exists_isAcyclic_reachable_eq_le
  have hTc := IsAcyclic.card_edgeSet_add_card_connectedComponent hT
  rw [card_connectedComponent_eq_of_reachable_eq hle hreach, Nat.card_coe_set_eq] at hTc
  have hTmax : Maximal (fun S => S ⊆ G.edgeSet ∧ (fromEdgeSet S).IsAcyclic) T.edgeSet := by
    refine ⟨⟨edgeSet_subset_edgeSet.2 hle, by rwa [fromEdgeSet_edgeSet]⟩, fun F' hF' hsub => ?_⟩
    have hd : ∀ e ∈ F', ¬ e.IsDiag := fun e he => G.not_isDiag_of_mem_edgeSet (hF'.1 he)
    have h1 := ncard_add_card_connectedComponent F' hd hF'.2
    have h2 : Nat.card G.ConnectedComponent ≤ Nat.card (fromEdgeSet F').ConnectedComponent := by
      refine card_connectedComponent_le_of_le ?_
      intro x y hxy
      rw [fromEdgeSet_adj] at hxy
      exact hF'.1 hxy.1
    have h3 := Set.eq_of_subset_of_ncard_le hsub (by omega) (Set.toFinite _)
    exact h3.symm.le
  rw [GraphicMatroid.ncard_eq_of_maximal_isAcyclic G hF hTmax]
  exact hTc

end GraphClassics.ForestRank
