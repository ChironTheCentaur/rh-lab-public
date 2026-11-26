import GraphClassics.EdgeMenger

/-!
# Robbins' theorem

A finite graph is 2-edge-connected (Mathlib's `IsEdgeConnected 2`: connected, and still connected
after deleting any one edge) if and only if its edges can be oriented so that every vertex can
reach every other along the arcs (Robbins 1939):
`SimpleGraph.isEdgeConnected_two_iff_exists_strong_orientation`.

An orientation is a relation `D` contained in the adjacency relation, choosing at least one and at
most one direction of each edge; it is strongly connected when `Relation.ReflTransGen D a b` for
all `a b`.

## Proof

Grow a strongly connected oriented part `W` by ears. Take an edge `uv` leaving `W`; since `uv` is
not a bridge, `v` reaches `u` without it, and cutting that path at its first vertex `w ∈ W` gives
an ear `u → v → ⋯ → w`. Orienting it along adds `v` and keeps `W` strongly connected. When `W` is
everything, orient the remaining edges arbitrarily. Conversely, an arc `x → y` of a strong
orientation is not a bridge, since a directed path from `y` back to `x` avoids it until it first
reaches `x`.
-/

set_option linter.unusedSectionVars false

open Finset

namespace GraphClassics.Robbins

variable {V : Type*} [DecidableEq V]

/-- `a b` are consecutive in `E`. -/
def Arc (E : List V) (a b : V) : Prop := ∃ l₁ l₂, E = l₁ ++ a :: b :: l₂

lemma arc_mem {E : List V} {a b : V} (h : Arc E a b) : a ∈ E ∧ b ∈ E := by
  obtain ⟨l₁, l₂, rfl⟩ := h
  simp

lemma arc_cons {x : V} {E : List V} {a b : V} (h : Arc E a b) : Arc (x :: E) a b := by
  obtain ⟨l₁, l₂, rfl⟩ := h
  exact ⟨x :: l₁, l₂, rfl⟩

lemma arc_cons_inv {x : V} {T : List V} {a b : V} (h : Arc (x :: T) a b) :
    (a = x ∧ T.head? = some b) ∨ Arc T a b := by
  obtain ⟨l₁, l₂, h⟩ := h
  rcases l₁ with _ | ⟨c, l₁⟩
  · simp only [List.nil_append, List.cons.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact Or.inl ⟨rfl, rfl⟩
  · simp only [List.cons_append, List.cons.injEq] at h
    exact Or.inr ⟨l₁, l₂, h.2⟩

lemma mem_of_arc_concat {P : List V} {w a b : V} (h : Arc (P ++ [w]) a b) : a ∈ P := by
  obtain ⟨l₁, l₂, h⟩ := h
  have := congrArg List.dropLast h
  rw [List.dropLast_concat] at this
  rw [this]
  simp [List.dropLast_append_of_ne_nil]

lemma arc_rel {R : V → V → Prop} {E : List V} (hE : E.IsChain R) {a b : V} (h : Arc E a b) :
    R a b := by
  obtain ⟨l₁, l₂, rfl⟩ := h
  exact (List.isChain_cons_cons.1 (List.isChain_append.1 hE).2.1).1

lemma rtg_mono {r p : V → V → Prop} (h : ∀ a b, r a b → p a b) {a b : V}
    (hr : Relation.ReflTransGen r a b) : Relation.ReflTransGen p a b := by
  induction hr with
  | refl => exact .refl
  | tail _ hbc ih => exact ih.tail (h _ _ hbc)

lemma reach_from_head : ∀ (E : List V) (x z : V), z ∈ x :: E →
    Relation.ReflTransGen (Arc (x :: E)) x z
  | [], x, z, h => by
    rw [List.mem_singleton] at h
    rw [h]
  | y :: E, x, z, h => by
    rcases List.mem_cons.1 h with rfl | h
    · exact .refl
    · exact Relation.ReflTransGen.head ⟨[], E, rfl⟩
        (rtg_mono (fun a b h' => arc_cons h') (reach_from_head E y z h))

lemma reach_last : ∀ (E : List V) (w z : V), z ∈ E ++ [w] →
    Relation.ReflTransGen (Arc (E ++ [w])) z w
  | [], w, z, h => by
    rw [List.nil_append, List.mem_singleton] at h
    rw [h]
  | y :: E, w, z, h => by
    have ih : ∀ z ∈ E ++ [w], Relation.ReflTransGen (Arc (y :: E ++ [w])) z w := fun z hz =>
      rtg_mono (fun a b h' => arc_cons h') (reach_last E w z hz)
    rw [List.cons_append] at h
    rcases List.mem_cons.1 h with rfl | h
    · obtain ⟨h0, t, ht⟩ := List.exists_cons_of_ne_nil (show E ++ [w] ≠ [] by simp)
      exact Relation.ReflTransGen.head ⟨[], t, by simp [ht]⟩ (ih h0 (by rw [ht]; simp))
    · exact ih z h

/-- In a list without repetitions no two vertices are consecutive in both orders. -/
lemma not_arc_both {T : List V} (hT : T.Nodup) {a b : V} (h1 : Arc T a b) (h2 : Arc T b a) :
    False := by
  obtain ⟨l₁, l₂, rfl⟩ := h1
  obtain ⟨m₁, m₂, he⟩ := h2
  have hnd2 := hT
  rw [he] at hnd2
  have hal : a ∉ l₁ := fun h => List.disjoint_of_nodup_append hT h List.mem_cons_self
  have hbl : b ∉ l₁ := fun h =>
    List.disjoint_of_nodup_append hT h (List.mem_cons_of_mem _ List.mem_cons_self)
  have hbm : b ∉ m₁ := fun h => List.disjoint_of_nodup_append hnd2 h List.mem_cons_self
  have ham : a ∉ m₁ := fun h =>
    List.disjoint_of_nodup_append hnd2 h (List.mem_cons_of_mem _ List.mem_cons_self)
  have hab : a ≠ b := by
    rintro rfl
    exact (List.nodup_cons.1 (List.nodup_append.1 hT).2.1).1 List.mem_cons_self
  have i1 := List.idxOf_append_of_notMem (l₂ := a :: b :: l₂) hal
  have i2 := List.idxOf_append_of_notMem (l₂ := a :: b :: l₂) hbl
  have j1 := List.idxOf_append_of_notMem (l₂ := b :: a :: m₂) ham
  have j2 := List.idxOf_append_of_notMem (l₂ := b :: a :: m₂) hbm
  rw [← he] at j1 j2
  rw [List.idxOf_cons_self] at i1 j2
  rw [List.idxOf_cons_ne _ hab, List.idxOf_cons_self] at i2
  rw [List.idxOf_cons_ne _ hab.symm, List.idxOf_cons_self] at j1
  omega

/-- `D` orients the edges inside `W` it uses, and is strongly connected on `W`. -/
def Good (G : SimpleGraph V) (W : Finset V) (D : V → V → Prop) : Prop :=
  (∀ a b, D a b → G.Adj a b) ∧ (∀ a b, D a b → ¬ D b a) ∧ (∀ a b, D a b → a ∈ W ∧ b ∈ W) ∧
    ∀ a ∈ W, ∀ b ∈ W, Relation.ReflTransGen D a b

/-- The first entry of a list lying in `W`. -/
lemma exists_first (W : Finset V) : ∀ L : List V, (∃ y ∈ L, y ∈ W) →
    ∃ M w rest, L = M ++ w :: rest ∧ w ∈ W ∧ ∀ m ∈ M, m ∉ W
  | [], ⟨y, hy, _⟩ => absurd hy List.not_mem_nil
  | x :: L, ⟨y, hy, hyW⟩ => by
    by_cases hx : x ∈ W
    · exact ⟨[], x, L, rfl, hx, by simp⟩
    · have hyL : y ∈ L := by
        rcases List.mem_cons.1 hy with rfl | h
        · exact absurd hyW hx
        · exact h
      obtain ⟨M, w, rest, rfl, hw, hM⟩ := exists_first W L ⟨y, hyL, hyW⟩
      refine ⟨x :: M, w, rest, rfl, hw, fun m hm => ?_⟩
      rcases List.mem_cons.1 hm with rfl | hm
      · exact hx
      · exact hM m hm

variable [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- One ear: a strongly connected oriented part that is not everything can be enlarged. -/
lemma exists_ear (hG : G.IsEdgeConnected 2) {W : Finset V} (hW : W.Nonempty)
    {D : V → V → Prop} (hD : Good G W D) (hWu : W ≠ univ) :
    ∃ W' D', Good G W' D' ∧ #W < #W' := by
  obtain ⟨hDadj, hDanti, hDW, hDreach⟩ := hD
  obtain ⟨x, hx⟩ := hW
  obtain ⟨z, hz⟩ : ∃ z, z ∉ W := by
    by_contra h
    push Not at h
    exact hWu (eq_univ_of_forall h)
  -- an edge `uv` leaving `W`
  have hreach : G.Reachable x z := by
    have := hG x z (s := ∅) (by simp)
    rwa [SimpleGraph.deleteEdges_empty] at this
  obtain ⟨p⟩ := hreach
  obtain ⟨d, -, hdW, hdW'⟩ := p.exists_boundary_dart (W : Set V) (by simpa using hx)
    (by simpa using hz)
  set u := d.toProd.1
  set v := d.toProd.2
  have huv : G.Adj u v := d.adj
  have hu : u ∈ W := by simpa using hdW
  have hv : v ∉ W := by simpa using hdW'
  -- a path from `v` back to `W` avoiding the edge `uv`, cut at its first vertex in `W`
  have hreach' : (G.deleteEdges {s(u, v)}).Reachable v u :=
    hG v u (s := {s(u, v)}) (by simp)
  obtain ⟨q⟩ := hreach'
  set L := q.bypass.support with hL
  have hLnd : L.Nodup := q.bypass_isPath.support_nodup
  have hLch : L.IsChain (G.deleteEdges {s(u, v)}).Adj := q.bypass.isChain_adj_support
  have hLv : L = v :: L.tail := q.bypass.cons_tail_support.symm
  have huL : u ∈ L.tail := by
    have h1 : u ∈ L := q.bypass.end_mem_support
    rw [hLv] at h1
    rcases List.mem_cons.1 h1 with e | h1
    · exact absurd (e ▸ hu) hv
    · exact h1
  obtain ⟨M, w, rest, hsplit, hw, hM⟩ := exists_first W L.tail ⟨u, huL, hu⟩
  have hL' : L = (v :: (M ++ [w])) ++ rest := by rw [hLv, hsplit]; simp
  set T := v :: (M ++ [w]) with hT
  have hTnd : T.Nodup := by
    have := hLnd
    rw [hL'] at this
    exact (List.nodup_append.1 this).1
  have hTch : T.IsChain (G.deleteEdges {s(u, v)}).Adj := by
    have := hLch
    rw [hL'] at this
    exact (List.isChain_append.1 this).1
  set E := u :: T with hE
  have hEch : E.IsChain G.Adj :=
    List.IsChain.cons_cons huv (hTch.imp fun a b h => (SimpleGraph.deleteEdges_adj.1 h).1)
  -- an arc of the ear is `u v` or starts in `v :: M`
  have harc : ∀ a b, Arc E a b → (a = u ∧ b = v) ∨ (Arc T a b ∧ a ∈ v :: M) := by
    intro a b h
    rcases arc_cons_inv h with ⟨rfl, hb⟩ | h
    · exact Or.inl ⟨rfl, by simpa [hT] using hb.symm⟩
    · refine Or.inr ⟨h, mem_of_arc_concat (P := v :: M) (w := w) (b := b) ?_⟩
      simpa [hT] using h
  have hnotW : ∀ a b, Arc E a b → a ∈ W → b ∈ W → False := by
    intro a b h ha hb
    rcases harc a b h with ⟨-, rfl⟩ | ⟨-, ha'⟩
    · exact hv hb
    · rcases List.mem_cons.1 ha' with rfl | ha'
      · exact hv ha
      · exact hM a ha' ha
  -- `v u` is not an arc of `T`
  have hvu : ¬ Arc T v u := by
    intro h
    rcases arc_cons_inv h with ⟨-, h'⟩ | h'
    · rcases M with _ | ⟨m, M⟩
      · simp only [List.nil_append, List.head?_cons, Option.some.injEq] at h'
        have := hTch
        rw [hT, h'] at this
        have hadj := (List.isChain_cons_cons.1 this).1
        rw [SimpleGraph.deleteEdges_adj] at hadj
        exact hadj.2 (by rw [Set.mem_singleton_iff, Sym2.eq_swap])
      · simp only [List.cons_append, List.head?_cons, Option.some.injEq] at h'
        exact hM m List.mem_cons_self (h' ▸ hu)
    · have := mem_of_arc_concat h'
      exact (List.nodup_cons.1 hTnd).1 (List.mem_append_left _ this)
  refine ⟨W ∪ E.toFinset, fun a b => D a b ∨ Arc E a b, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · rintro a b (h | h)
    · exact hDadj a b h
    · exact arc_rel hEch h
  · rintro a b (h | h) (h' | h')
    · exact hDanti a b h h'
    · exact hnotW b a h' (hDW a b h).2 (hDW a b h).1
    · exact hnotW a b h (hDW b a h').2 (hDW b a h').1
    · rcases harc a b h with ⟨ha, hb⟩ | ⟨h1, -⟩ <;> rcases harc b a h' with ⟨hb', ha'⟩ | ⟨h2, -⟩
      · exact hv (by rw [← hb, hb']; exact hu)
      · rw [ha, hb] at h2
        exact hvu h2
      · rw [hb', ha'] at h1
        exact hvu h1
      · exact not_arc_both hTnd h1 h2
  · rintro a b (h | h)
    · exact ⟨mem_union_left _ (hDW a b h).1, mem_union_left _ (hDW a b h).2⟩
    · exact ⟨mem_union_right _ (List.mem_toFinset.2 (arc_mem h).1),
        mem_union_right _ (List.mem_toFinset.2 (arc_mem h).2)⟩
  · -- through `u`
    have hmono : ∀ {r : V → V → Prop}, (∀ a b, r a b → D a b ∨ Arc E a b) → ∀ {a b},
        Relation.ReflTransGen r a b → Relation.ReflTransGen (fun a b => D a b ∨ Arc E a b) a b :=
      fun hr _ _ h => rtg_mono hr h
    have hE' : E = (u :: v :: M) ++ [w] := by simp [hE, hT]
    have hto : ∀ a ∈ W ∪ E.toFinset,
        Relation.ReflTransGen (fun a b => D a b ∨ Arc E a b) a u := by
      intro a ha
      rcases mem_union.1 ha with ha | ha
      · exact hmono (fun _ _ h => Or.inl h) (hDreach a ha u hu)
      · have h1 : Relation.ReflTransGen (Arc E) a w := by
          rw [hE']
          exact reach_last _ w a (by rw [← hE']; exact List.mem_toFinset.1 ha)
        exact (hmono (fun _ _ h => Or.inr h) h1).trans
          (hmono (fun _ _ h => Or.inl h) (hDreach w hw u hu))
    have hfrom : ∀ b ∈ W ∪ E.toFinset,
        Relation.ReflTransGen (fun a b => D a b ∨ Arc E a b) u b := by
      intro b hb
      rcases mem_union.1 hb with hb | hb
      · exact hmono (fun _ _ h => Or.inl h) (hDreach u hu b hb)
      · exact hmono (fun _ _ h => Or.inr h) (reach_from_head T u b (List.mem_toFinset.1 hb))
    intro a ha b hb
    exact (hto a ha).trans (hfrom b hb)
  · refine card_lt_card ((ssubset_iff_of_subset subset_union_left).2 ⟨v, ?_, hv⟩)
    exact mem_union_right _ (List.mem_toFinset.2 (by simp [hE, hT]))

lemma exists_good (hG : G.IsEdgeConnected 2) : ∀ n (W : Finset V), #(univ : Finset V) - #W = n →
    W.Nonempty → ∀ D, Good G W D → ∃ D', Good G univ D' := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro W hn hW D hD
  by_cases hWu : W = univ
  · exact ⟨D, hWu ▸ hD⟩
  obtain ⟨W', D', hD', hlt⟩ := exists_ear hG hW hD hWu
  have := card_le_univ W'
  rw [card_univ] at hn
  exact ih (#(univ : Finset V) - #W') (by rw [card_univ]; omega) W' rfl (card_pos.1 (by omega)) D' hD'

end GraphClassics.Robbins

open GraphClassics.Robbins in
/-- **Robbins' theorem** (1939): a finite graph is 2-edge-connected (Mathlib's
`IsEdgeConnected 2`) if and only if it has a strongly connected orientation: a relation `D` within
the adjacency relation, taking at least one and at most one direction of each edge, along which
every vertex reaches every other. -/
theorem SimpleGraph.isEdgeConnected_two_iff_exists_strong_orientation {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.IsEdgeConnected 2 ↔ ∃ D : V → V → Prop, (∀ a b, D a b → G.Adj a b) ∧
      (∀ a b, G.Adj a b → D a b ∨ D b a) ∧ (∀ a b, D a b → ¬ D b a) ∧
      ∀ a b, Relation.ReflTransGen D a b := by
  constructor
  · intro hG
    rcases isEmpty_or_nonempty V with hV | ⟨⟨x⟩⟩
    · exact ⟨fun _ _ => False, fun _ _ h => h.elim, fun a => (IsEmpty.false a).elim,
        fun _ _ h => h.elim, fun a => (IsEmpty.false a).elim⟩
    obtain ⟨D, hDadj, hDanti, -, hDreach⟩ := exists_good hG _ {x} rfl (singleton_nonempty x)
      (fun _ _ => False) ⟨fun _ _ h => h.elim, fun _ _ h => h.elim, fun _ _ h => h.elim,
        fun a ha b hb => by rw [mem_singleton] at ha hb; rw [ha, hb]⟩
    -- orient the remaining edges by a fixed numbering
    let e := Fintype.equivFin V
    refine ⟨fun a b => D a b ∨ (G.Adj a b ∧ ¬ D a b ∧ ¬ D b a ∧ e a < e b), ?_, ?_, ?_, ?_⟩
    · rintro a b (h | h)
      · exact hDadj a b h
      · exact h.1
    · intro a b hab
      by_cases h1 : D a b
      · exact Or.inl (Or.inl h1)
      by_cases h2 : D b a
      · exact Or.inr (Or.inl h2)
      rcases lt_or_gt_of_ne (e.injective.ne (G.ne_of_adj hab)) with h | h
      · exact Or.inl (Or.inr ⟨hab, h1, h2, h⟩)
      · exact Or.inr (Or.inr ⟨hab.symm, h2, h1, h⟩)
    · rintro a b (h | h) (h' | h')
      · exact hDanti a b h h'
      · exact h'.2.2.1 h
      · exact h.2.2.1 h'
      · exact absurd (h.2.2.2.trans h'.2.2.2) (lt_irrefl _)
    · intro a b
      exact rtg_mono (fun _ _ h => Or.inl h) (hDreach a (mem_univ _) b (mem_univ _))
  · rintro ⟨D, hDadj, -, hDanti, hDreach⟩ u v s hs
    have hs1 : s.encard ≤ 1 := by simpa using hs
    -- every arc stays reachable after deleting `s`
    have key : ∀ x y, D x y → (G.deleteEdges s).Reachable x y := by
      intro x y hxy
      by_cases hxs : s(x, y) ∈ s
      · -- `s` is just this edge; go back from `y` to `x` until first reaching `x`
        rcases Set.encard_le_one_iff_eq.1 hs1 with rfl | ⟨f, rfl⟩
        · exact absurd hxs (Set.notMem_empty _)
        rw [Set.mem_singleton_iff] at hxs
        subst hxs
        have hgen : ∀ z, Relation.ReflTransGen D y z →
            (G.deleteEdges {s(x, y)}).Reachable y z ∨ (G.deleteEdges {s(x, y)}).Reachable y x := by
          intro z hz
          induction hz with
          | refl => exact Or.inl (SimpleGraph.Reachable.refl _)
          | @tail z z' _ hzz' ih =>
            rcases ih with ih | ih
            · by_cases he : s(z, z') = s(x, y)
              · rcases Sym2.eq_iff.1 he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · exact Or.inr ih
                · exact absurd hxy (hDanti _ _ hzz')
              · exact Or.inl (ih.trans (SimpleGraph.deleteEdges_adj.2
                  ⟨hDadj _ _ hzz', by rwa [Set.mem_singleton_iff]⟩).reachable)
            · exact Or.inr ih
        rcases hgen x (hDreach y x) with h | h <;> exact h.symm
      · exact (SimpleGraph.deleteEdges_adj.2 ⟨hDadj x y hxy, hxs⟩).reachable
    have := hDreach u v
    induction this with
    | refl => exact SimpleGraph.Reachable.refl _
    | tail _ hbc ih => exact ih.trans (key _ _ hbc)
