import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Data.Fintype.Prod

/-!
# Menger's theorem

Let `A` and `B` be sets of vertices of a finite graph `G`. If every set of vertices meeting all
`A`–`B` paths has at least `k` vertices, then `G` contains `k` pairwise vertex-disjoint `A`–`B`
paths (Menger 1927): `GraphClassics.Menger.exists_disjoint_paths`. The converse (any separator meets
each of `k` disjoint paths in a different vertex) is immediate, so the minimum size of an `A`–`B`
separator equals the maximum number of disjoint `A`–`B` paths.

Paths are lists of distinct vertices with consecutive entries adjacent (`IsABPath`); a set `X`
separates `A` from `B` (`Separates`) when every such path has a vertex in `X`.

## Proof

Göring's induction on the number of edges (Diestel, *Graph Theory*, first proof of Theorem 3.3.1).
With no edges, `A ∩ B` separates. Otherwise pick an edge `xy` and contract it (here: move the edges
of `y` to `x` and isolate `y`). If the contracted graph has `k` disjoint paths, they lift back.
Otherwise it has a separator `Y` with `|Y| < k`; then `x ∈ Y`, and `X = Y ∪ {y}` is an `A`–`B`
separator of `G` with exactly `k` vertices. In `G - xy` every `A`–`X` separator separates `A` from
`B` in `G`, so by induction there are `k` disjoint `A`–`X` paths and likewise `k` disjoint `B`–`X`
paths; cut at their first vertex in `X`, they meet only in `X` and join into `k` disjoint `A`–`B`
paths.
-/

set_option linter.unusedSectionVars false

open Finset

namespace GraphClassics.Menger

variable {V : Type*} [DecidableEq V]

/-- `p` is a path from `A` to `B` in `G`: distinct vertices, consecutive ones adjacent, first in
`A`, last in `B`. -/
def IsABPath (G : SimpleGraph V) (A B : Finset V) (p : List V) : Prop :=
  p.Nodup ∧ p.IsChain G.Adj ∧ ∃ h : p ≠ [], p.head h ∈ A ∧ p.getLast h ∈ B

/-- `X` separates `A` from `B` in `G`: every `A`–`B` path has a vertex in `X`. -/
def Separates (G : SimpleGraph V) (A B X : Finset V) : Prop :=
  ∀ p, IsABPath G A B p → ∃ v ∈ p, v ∈ X

/-- An `A`–`B` walk: like a path, but vertices may repeat. -/
def IsABWalk (G : SimpleGraph V) (A B : Finset V) (p : List V) : Prop :=
  p.IsChain G.Adj ∧ ∃ h : p ≠ [], p.head h ∈ A ∧ p.getLast h ∈ B

lemma exists_path_of_walk {G : SimpleGraph V} {A B : Finset V} {p : List V}
    (hp : IsABWalk G A B p) : ∃ q, IsABPath G A B q ∧ ∀ v ∈ q, v ∈ p := by
  obtain ⟨hch, hne, hA, hB⟩ := hp
  let w := SimpleGraph.Walk.ofSupport p hne hch
  refine ⟨w.bypass.support, ⟨w.bypass_isPath.support_nodup, w.bypass.isChain_adj_support,
    w.bypass.support_ne_nil, ?_, ?_⟩, fun v hv => ?_⟩
  · rw [SimpleGraph.Walk.head_support]; exact hA
  · rw [SimpleGraph.Walk.getLast_support]; exact hB
  · have := w.support_bypass_subset_support hv
    rwa [SimpleGraph.Walk.support_ofSupport] at this

lemma Separates.meets_walk {G : SimpleGraph V} {A B X : Finset V} (hX : Separates G A B X)
    {p : List V} (hp : IsABWalk G A B p) : ∃ v ∈ p, v ∈ X := by
  obtain ⟨q, hq, hsub⟩ := exists_path_of_walk hp
  obtain ⟨v, hv, hvX⟩ := hX q hq
  exact ⟨v, hsub v hv, hvX⟩

lemma IsABPath.walk {G : SimpleGraph V} {A B : Finset V} {p : List V} (hp : IsABPath G A B p) :
    IsABWalk G A B p := hp.2

lemma IsABWalk.mono {G H : SimpleGraph V} (hGH : ∀ a b, G.Adj a b → H.Adj a b)
    {A B : Finset V} {p : List V} (hp : IsABWalk G A B p) : IsABWalk H A B p :=
  ⟨hp.1.imp fun a b h => hGH a b h, hp.2⟩

lemma IsABPath.mono {G H : SimpleGraph V} (hGH : ∀ a b, G.Adj a b → H.Adj a b)
    {A B : Finset V} {p : List V} (hp : IsABPath G A B p) : IsABPath H A B p :=
  ⟨hp.1, (hp.walk.mono hGH).1, hp.2.2⟩

/-! ### Cutting a list at its first vertex in a set -/

/-- The initial segment of `p` up to and including its first vertex in `X`. -/
def trunc (X : Finset V) : List V → List V
  | [] => []
  | a :: l => if a ∈ X then [a] else a :: trunc X l

lemma trunc_sublist (X : Finset V) : ∀ p : List V, (trunc X p).Sublist p
  | [] => List.Sublist.slnil
  | a :: l => by
    unfold trunc
    split_ifs
    · exact (List.nil_sublist l).cons_cons a
    · exact (trunc_sublist X l).cons_cons a

lemma mem_trunc {X : Finset V} {p : List V} {v : V} (h : v ∈ trunc X p) : v ∈ p :=
  (trunc_sublist X p).subset h

lemma trunc_ne_nil {X : Finset V} : ∀ {p : List V}, p ≠ [] → trunc X p ≠ []
  | [], h => absurd rfl h
  | a :: l, _ => by unfold trunc; split_ifs <;> simp

lemma head_trunc {X : Finset V} : ∀ {p : List V} (hp : p ≠ []),
    (trunc X p).head (trunc_ne_nil hp) = p.head hp
  | [], h => absurd rfl h
  | a :: l, _ => by
    simp only [trunc]
    split_ifs <;> rfl

/-- If `p` meets `X`, its truncation ends in `X` and has no other vertex in `X`. -/
lemma trunc_spec {X : Finset V} :
    ∀ {p : List V}, (∃ v ∈ p, v ∈ X) → ∃ h : trunc X p ≠ [],
      (trunc X p).getLast h ∈ X ∧ ∀ v ∈ trunc X p, v ∈ X → v = (trunc X p).getLast h
  | [], ⟨v, hv, _⟩ => absurd hv List.not_mem_nil
  | a :: l, ⟨v, hv, hvX⟩ => by
    by_cases ha : a ∈ X
    · have : trunc X (a :: l) = [a] := by simp [trunc, ha]
      rw [this]
      exact ⟨List.cons_ne_nil _ _, ha, fun w hw _ => by simpa using hw⟩
    · have : trunc X (a :: l) = a :: trunc X l := by simp [trunc, ha]
      have hvl : v ∈ l := by
        rcases List.mem_cons.1 hv with rfl | h
        · exact absurd hvX ha
        · exact h
      obtain ⟨hne, hlast, honly⟩ := trunc_spec ⟨v, hvl, hvX⟩
      rw [this]
      refine ⟨List.cons_ne_nil _ _, ?_, fun w hw hwX => ?_⟩
      · rw [List.getLast_cons hne]; exact hlast
      · rw [List.getLast_cons hne]
        rcases List.mem_cons.1 hw with rfl | h
        · exact absurd hwX ha
        · exact honly w h hwX

lemma trunc_isChain {X : Finset V} {R : V → V → Prop} :
    ∀ {p : List V}, p.IsChain R → (trunc X p).IsChain R
  | [], _ => List.isChain_nil
  | [a], _ => by unfold trunc; split_ifs <;> simp [trunc]
  | a :: b :: l, h => by
    have hab := (List.isChain_cons_cons.1 h).1
    have ih := trunc_isChain (X := X) (List.isChain_cons_cons.1 h).2
    unfold trunc
    split_ifs with ha
    · exact List.isChain_singleton a
    · unfold trunc at ih ⊢
      split_ifs at ih ⊢ with hb
      · exact List.isChain_pair.2 hab
      · exact List.IsChain.cons_cons hab ih

lemma trunc_nodup {X : Finset V} {p : List V} (h : p.Nodup) : (trunc X p).Nodup :=
  h.sublist (trunc_sublist X p)

/-- In a path, cutting at `v` drops the last vertex unless it is `v`. -/
lemma getLast_notMem_trunc {v : V} : ∀ {p : List V} (hp : p ≠ []), p.Nodup → v ∈ p →
    v ≠ p.getLast hp → p.getLast hp ∉ trunc {v} p
  | [], hp, _, _, _ => absurd rfl hp
  | a :: l, hp, hnd, hv, hlast => by
    by_cases ha : a = v
    · subst ha
      have : trunc {a} (a :: l) = [a] := by simp [trunc]
      rw [this, List.mem_singleton]
      exact fun h => hlast h.symm
    · have : trunc {v} (a :: l) = a :: trunc {v} l := by simp [trunc, ha]
      have hvl : v ∈ l := (List.mem_cons.1 hv).resolve_left (Ne.symm ha)
      have hl : l ≠ [] := List.ne_nil_of_mem hvl
      rw [this, List.getLast_cons hl]
      rw [List.getLast_cons hl] at hlast
      intro hm
      rcases List.mem_cons.1 hm with h | h
      · exact (List.nodup_cons.1 hnd).1 (h ▸ List.getLast_mem hl)
      · exact getLast_notMem_trunc hl (List.nodup_cons.1 hnd).2 hvl hlast h

/-! ### Joining two lists that share an end -/

/-- `l₁` followed by `l₂` without its first vertex. -/
def join (l₁ l₂ : List V) : List V := l₁ ++ l₂.tail

lemma join_isChain {R : V → V → Prop} {l₁ l₂ : List V} (h₁ : l₁ ≠ []) (h₂ : l₂ ≠ [])
    (heq : l₁.getLast h₁ = l₂.head h₂) (c₁ : l₁.IsChain R) (c₂ : l₂.IsChain R) :
    (join l₁ l₂).IsChain R := by
  obtain ⟨b, t, rfl⟩ := List.exists_cons_of_ne_nil h₂
  simp only [join, List.tail_cons]
  rw [List.isChain_append]
  refine ⟨c₁, c₂.tail, fun x hx y hy => ?_⟩
  rw [List.getLast?_eq_some_getLast h₁, Option.mem_def, Option.some.injEq] at hx
  simp only [List.head_cons] at heq
  obtain ⟨c, t', rfl⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_mem (List.mem_of_mem_head? hy))
  simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
  rw [← hx, heq, ← hy]
  exact (List.isChain_cons_cons.1 c₂).1

lemma join_ne_nil {l₁ l₂ : List V} (h₁ : l₁ ≠ []) : join l₁ l₂ ≠ [] := by
  simp [join, h₁]

lemma head_join {l₁ l₂ : List V} (h₁ : l₁ ≠ []) :
    (join l₁ l₂).head (join_ne_nil h₁) = l₁.head h₁ := by
  simp only [join]
  exact List.head_append_of_ne_nil h₁

lemma getLast_join {l₁ l₂ : List V} (h₁ : l₁ ≠ []) (h₂ : l₂ ≠ [])
    (heq : l₁.getLast h₁ = l₂.head h₂) :
    (join l₁ l₂).getLast (join_ne_nil h₁) = l₂.getLast h₂ := by
  obtain ⟨b, t, rfl⟩ := List.exists_cons_of_ne_nil h₂
  simp only [join, List.tail_cons]
  rcases eq_or_ne t [] with rfl | ht
  · simpa using heq
  · rw [List.getLast_append_of_ne_nil _ ht, List.getLast_cons ht]

lemma mem_join {l₁ l₂ : List V} {v : V} (h : v ∈ join l₁ l₂) : v ∈ l₁ ∨ v ∈ l₂ := by
  rcases List.mem_append.1 h with h | h
  · exact Or.inl h
  · exact Or.inr (List.mem_of_mem_tail h)

/-! ### Joining `A`–`X` and `B`–`X` paths at a separator `X` -/

/-- `p` has no vertex in `X` except possibly its last one. -/
def OnlyLast (X : Finset V) (p : List V) : Prop := ∀ v ∈ p, v ∈ X → p.getLast? = some v

lemma OnlyLast.eq_getLast {X : Finset V} {p : List V} (h : OnlyLast X p) {v : V} (hv : v ∈ p)
    (hvX : v ∈ X) : v = p.getLast (List.ne_nil_of_mem hv) := by
  have := h v hv hvX
  rw [List.getLast?_eq_some_getLast (List.ne_nil_of_mem hv)] at this
  exact (Option.some.inj this).symm

lemma reverse_isChain_adj {G : SimpleGraph V} {l : List V} (h : l.IsChain G.Adj) :
    l.reverse.IsChain G.Adj :=
  List.isChain_reverse.2 (h.imp fun _ _ h => h.symm)

/-- An `A`–`X` path and a `B`–`X` path that meet `X` only at their ends meet only in `X`, if `X`
separates `A` from `B`. -/
lemma mem_of_mem_of_mem {G : SimpleGraph V} {A B X : Finset V} (hX : Separates G A B X)
    {P Q : List V} (hP : IsABPath G A X P) (hPo : OnlyLast X P) (hQ : IsABPath G B X Q)
    (hQo : OnlyLast X Q) {v : V} (hvP : v ∈ P) (hvQ : v ∈ Q) : v ∈ X := by
  by_contra hvX
  obtain ⟨hPnd, hPch, hPne, hPA, hPX⟩ := hP
  obtain ⟨hQnd, hQch, hQne, hQB, hQX⟩ := hQ
  obtain ⟨hP'ne, hP'last, -⟩ := trunc_spec (X := {v}) ⟨v, hvP, mem_singleton_self v⟩
  obtain ⟨hQ'ne, hQ'last, -⟩ := trunc_spec (X := {v}) ⟨v, hvQ, mem_singleton_self v⟩
  rw [mem_singleton] at hP'last hQ'last
  set P' := trunc {v} P
  set Q' := trunc {v} Q
  have hRne : Q'.reverse ≠ [] := by simpa using hQ'ne
  have hheq : P'.getLast hP'ne = Q'.reverse.head hRne := by
    rw [List.head_reverse, hP'last, hQ'last]
  have hW : IsABWalk G A B (join P' Q'.reverse) := by
    refine ⟨join_isChain hP'ne hRne hheq (trunc_isChain hPch) (reverse_isChain_adj
      (trunc_isChain hQch)), join_ne_nil hP'ne, ?_, ?_⟩
    · rw [head_join hP'ne, head_trunc hPne]; exact hPA
    · rw [getLast_join hP'ne hRne hheq, List.getLast_reverse, head_trunc hQne]; exact hQB
  obtain ⟨w, hw, hwX⟩ := hX.meets_walk hW
  rcases mem_join hw with hw | hw
  · have hwP := mem_trunc hw
    have hwl : w = P.getLast hPne := hPo.eq_getLast hwP hwX
    exact getLast_notMem_trunc hPne hPnd hvP (fun h => hvX (h ▸ hPX)) (hwl ▸ hw)
  · rw [List.mem_reverse] at hw
    have hwQ := mem_trunc hw
    have hwl : w = Q.getLast hQne := hQo.eq_getLast hwQ hwX
    exact getLast_notMem_trunc hQne hQnd hvQ (fun h => hvX (h ▸ hQX)) (hwl ▸ hw)

/-- `k = |X|` disjoint `A`–`X` paths and `k` disjoint `B`–`X` paths, each meeting `X` only at its
end, join into `k` disjoint `A`–`B` paths when `X` separates `A` from `B`. -/
lemma exists_of_join {G : SimpleGraph V} {A B X : Finset V} (hX : Separates G A B X)
    (PP QQ : Finset (List V)) (hPP : ∀ p ∈ PP, IsABPath G A X p ∧ OnlyLast X p)
    (hQQ : ∀ q ∈ QQ, IsABPath G B X q ∧ OnlyLast X q)
    (hdPP : ∀ p ∈ PP, ∀ p' ∈ PP, p ≠ p' → p.Disjoint p')
    (hdQQ : ∀ q ∈ QQ, ∀ q' ∈ QQ, q ≠ q' → q.Disjoint q')
    (hcPP : #PP = #X) (hcQQ : #QQ = #X) :
    ∃ RR : Finset (List V), #RR = #X ∧ (∀ r ∈ RR, IsABPath G A B r) ∧
      ∀ r ∈ RR, ∀ r' ∈ RR, r ≠ r' → r.Disjoint r' := by
  -- every `x ∈ X` ends a path of each family
  have hsurj : ∀ (SS : Finset (List V)) (C : Finset V), (∀ p ∈ SS, IsABPath G C X p) →
      (∀ p ∈ SS, ∀ p' ∈ SS, p ≠ p' → p.Disjoint p') → #SS = #X →
      ∀ x ∈ X, ∃ p ∈ SS, p.getLast? = some x := by
    intro SS C hpath hdisj hcard x hx
    have hinj : Set.InjOn (fun p : List V => p.getLast?) SS := by
      intro p hp p' hp' heq
      by_contra hne
      obtain ⟨-, -, hpne, -, -⟩ := hpath p hp
      obtain ⟨-, -, hp'ne, -, -⟩ := hpath p' hp'
      simp only [List.getLast?_eq_some_getLast hpne, List.getLast?_eq_some_getLast hp'ne,
        Option.some.injEq] at heq
      exact hdisj p hp p' hp' hne (List.getLast_mem hpne) (heq ▸ List.getLast_mem hp'ne)
    have hsub : SS.image (fun p : List V => p.getLast?) ⊆ X.image some := by
      intro o ho
      obtain ⟨p, hp, rfl⟩ := mem_image.1 ho
      obtain ⟨-, -, hpne, -, hpX⟩ := hpath p hp
      rw [List.getLast?_eq_some_getLast hpne]
      exact mem_image_of_mem _ hpX
    have heq := eq_of_subset_of_card_le hsub (by
      rw [card_image_of_injOn hinj, card_image_of_injective _ (Option.some_injective _), hcard])
    obtain ⟨p, hp, hpx⟩ := mem_image.1 (heq ▸ mem_image_of_mem some hx)
    exact ⟨p, hp, hpx⟩
  choose P hPmem hPlast using hsurj PP A (fun p hp => (hPP p hp).1) hdPP hcPP
  choose Q hQmem hQlast using hsurj QQ B (fun q hq => (hQQ q hq).1) hdQQ hcQQ
  -- facts about `P x` and `Q x`
  have hPx : ∀ x (hx : x ∈ X), IsABPath G A X (P x hx) ∧ OnlyLast X (P x hx) :=
    fun x hx => hPP _ (hPmem x hx)
  have hQx : ∀ x (hx : x ∈ X), IsABPath G B X (Q x hx) ∧ OnlyLast X (Q x hx) :=
    fun x hx => hQQ _ (hQmem x hx)
  have hPne : ∀ x (hx : x ∈ X), P x hx ≠ [] := fun x hx => (hPx x hx).1.2.2.1
  have hQne : ∀ x (hx : x ∈ X), Q x hx ≠ [] := fun x hx => (hQx x hx).1.2.2.1
  have hPl : ∀ x (hx : x ∈ X), (P x hx).getLast (hPne x hx) = x := fun x hx => by
    have := hPlast x hx
    rw [List.getLast?_eq_some_getLast (hPne x hx)] at this
    exact Option.some.inj this
  have hQl : ∀ x (hx : x ∈ X), (Q x hx).getLast (hQne x hx) = x := fun x hx => by
    have := hQlast x hx
    rw [List.getLast?_eq_some_getLast (hQne x hx)] at this
    exact Option.some.inj this
  have hRne : ∀ x (hx : x ∈ X), (Q x hx).reverse ≠ [] := fun x hx => by simpa using hQne x hx
  have hheq : ∀ x (hx : x ∈ X),
      (P x hx).getLast (hPne x hx) = (Q x hx).reverse.head (hRne x hx) := fun x hx => by
    rw [List.head_reverse, hPl, hQl]
  -- a vertex of `P x` in `X` is `x`; likewise for `Q x`
  have hPX : ∀ x (hx : x ∈ X), ∀ w ∈ P x hx, w ∈ X → w = x := fun x hx w hw hwX => by
    have := (hPx x hx).2.eq_getLast hw hwX
    rw [this, hPl]
  have hQX : ∀ x (hx : x ∈ X), ∀ w ∈ Q x hx, w ∈ X → w = x := fun x hx w hw hwX => by
    have := (hQx x hx).2.eq_getLast hw hwX
    rw [this, hQl]
  -- `x` is not in the tail of `(Q x).reverse`
  have hxtail : ∀ x (hx : x ∈ X), x ∉ (Q x hx).reverse.tail := fun x hx h => by
    have hnd : (Q x hx).reverse.Nodup := List.nodup_reverse.2 (hQx x hx).1.1
    obtain ⟨a, t, ht⟩ := List.exists_cons_of_ne_nil (hRne x hx)
    have ha : a = x := by
      have := hheq x hx
      rw [hPl] at this
      simp only [ht, List.head_cons] at this
      exact this.symm
    rw [ht] at hnd h
    exact (List.nodup_cons.1 hnd).1 (ha ▸ h)
  let R : X → List V := fun x => join (P x.1 x.2) (Q x.1 x.2).reverse
  have hRpath : ∀ x : X, IsABPath G A B (R x) := by
    rintro ⟨x, hx⟩
    obtain ⟨⟨hPnd, hPch, hPne', hPA, -⟩, -⟩ := hPx x hx
    obtain ⟨⟨hQnd, hQch, hQne', hQB, -⟩, -⟩ := hQx x hx
    refine ⟨?_, join_isChain (hPne x hx) (hRne x hx) (hheq x hx) hPch (reverse_isChain_adj hQch),
      join_ne_nil (hPne x hx), ?_, ?_⟩
    · refine List.nodup_append.2 ⟨hPnd, (List.nodup_reverse.2 hQnd).sublist (List.tail_sublist _),
        fun a ha b hb hab => ?_⟩
      subst hab
      have haQ : a ∈ Q x hx := List.mem_reverse.1 (List.mem_of_mem_tail hb)
      have haX := mem_of_mem_of_mem hX (hPx x hx).1 (hPx x hx).2 (hQx x hx).1 (hQx x hx).2 ha haQ
      exact hxtail x hx (hPX x hx a ha haX ▸ hb)
    · rw [head_join (hPne x hx)]; exact hPA
    · rw [getLast_join (hPne x hx) (hRne x hx) (hheq x hx), List.getLast_reverse]; exact hQB
  have hRdisj : ∀ x y : X, x ≠ y → (R x).Disjoint (R y) := by
    rintro ⟨x, hx⟩ ⟨y, hy⟩ hxy w hwx hwy
    have hxy' : x ≠ y := fun h => hxy (Subtype.ext h)
    have hPP : P x hx ≠ P y hy := fun h => hxy' (by rw [← hPl x hx, ← hPl y hy]; congr 1)
    have hQQ : Q x hx ≠ Q y hy := fun h => hxy' (by rw [← hQl x hx, ← hQl y hy]; congr 1)
    rcases mem_join hwx with h1 | h1 <;> rcases mem_join hwy with h2 | h2
    · exact hdPP _ (hPmem x hx) _ (hPmem y hy) hPP h1 h2
    · have h2' := List.mem_reverse.1 h2
      have hwX := mem_of_mem_of_mem hX (hPx x hx).1 (hPx x hx).2 (hQx y hy).1 (hQx y hy).2 h1 h2'
      exact hxy' ((hPX x hx w h1 hwX).symm.trans (hQX y hy w h2' hwX))
    · have h1' := List.mem_reverse.1 h1
      have hwX := mem_of_mem_of_mem hX (hPx y hy).1 (hPx y hy).2 (hQx x hx).1 (hQx x hx).2 h2 h1'
      exact hxy' ((hQX x hx w h1' hwX).symm.trans (hPX y hy w h2 hwX))
    · exact hdQQ _ (hQmem x hx) _ (hQmem y hy) hQQ (List.mem_reverse.1 h1) (List.mem_reverse.1 h2)
  have hRinj : Function.Injective R := by
    intro x y hxy
    by_contra hne
    obtain ⟨-, -, hne', -, -⟩ := hRpath x
    exact hRdisj x y hne (List.head_mem hne') (hxy ▸ List.head_mem hne')
  refine ⟨univ.image R, ?_, fun r hr => ?_, fun r hr r' hr' hrr' => ?_⟩
  · rw [card_image_of_injective _ hRinj, card_univ, Fintype.card_coe]
  · obtain ⟨x, -, rfl⟩ := mem_image.1 hr
    exact hRpath x
  · obtain ⟨x, -, rfl⟩ := mem_image.1 hr
    obtain ⟨y, -, rfl⟩ := mem_image.1 hr'
    exact hRdisj x y fun h => hrr' (h ▸ rfl)

/-- Cutting each path of a disjoint family at its first vertex in `X`. -/
lemma exists_onlyLast {G : SimpleGraph V} {A X : Finset V} (PP : Finset (List V))
    (hPP : ∀ p ∈ PP, IsABPath G A X p) (hd : ∀ p ∈ PP, ∀ p' ∈ PP, p ≠ p' → p.Disjoint p') :
    ∃ PP' : Finset (List V), #PP' = #PP ∧ (∀ p ∈ PP', IsABPath G A X p ∧ OnlyLast X p) ∧
      ∀ p ∈ PP', ∀ p' ∈ PP', p ≠ p' → p.Disjoint p' := by
  have hmeet : ∀ p ∈ PP, ∃ v ∈ p, v ∈ X := fun p hp => by
    obtain ⟨-, -, hne, -, hX⟩ := hPP p hp
    exact ⟨_, List.getLast_mem hne, hX⟩
  have hinj : Set.InjOn (trunc X) PP := by
    intro p hp p' hp' heq
    by_contra hne
    obtain ⟨-, -, hpne, -, -⟩ := hPP p hp
    obtain ⟨-, -, hp'ne, -, -⟩ := hPP p' hp'
    have h1 := head_trunc (X := X) hpne
    have h2 := head_trunc (X := X) hp'ne
    have : p.head hpne = p'.head hp'ne := by
      rw [← h1, ← h2]
      congr 1
    exact hd p hp p' hp' hne (List.head_mem hpne) (this ▸ List.head_mem hp'ne)
  refine ⟨PP.image (trunc X), card_image_of_injOn hinj, fun q hq => ?_, fun q hq q' hq' hqq' => ?_⟩
  · obtain ⟨p, hp, rfl⟩ := mem_image.1 hq
    obtain ⟨hnd, hch, hne, hA, -⟩ := hPP p hp
    obtain ⟨hne', hlast, honly⟩ := trunc_spec (hmeet p hp)
    refine ⟨⟨trunc_nodup hnd, trunc_isChain hch, hne', ?_, hlast⟩, fun v hv hvX => ?_⟩
    · rw [head_trunc hne]; exact hA
    · rw [List.getLast?_eq_some_getLast hne', honly v hv hvX]
  · obtain ⟨p, hp, rfl⟩ := mem_image.1 hq
    obtain ⟨p', hp', rfl⟩ := mem_image.1 hq'
    have hpp' : p ≠ p' := fun h => hqq' (h ▸ rfl)
    exact fun v hv hv' => hd p hp p' hp' hpp' (mem_trunc hv) (mem_trunc hv')

lemma IsABPath.reverse {G : SimpleGraph V} {A B : Finset V} {p : List V}
    (hp : IsABPath G A B p) : IsABPath G B A p.reverse := by
  obtain ⟨hnd, hch, hne, hA, hB⟩ := hp
  refine ⟨List.nodup_reverse.2 hnd, reverse_isChain_adj hch, by simpa using hne, ?_, ?_⟩
  · rw [List.head_reverse]; exact hB
  · rw [List.getLast_reverse]; exact hA

lemma Separates.symm {G : SimpleGraph V} {A B X : Finset V} (h : Separates G A B X) :
    Separates G B A X := fun p hp => by
  obtain ⟨v, hv, hvX⟩ := h p.reverse hp.reverse
  exact ⟨v, List.mem_reverse.1 hv, hvX⟩

/-- `G` without the edge `xy`. -/
def delEdge (G : SimpleGraph V) (x y : V) : SimpleGraph V where
  Adj a b := G.Adj a b ∧ ¬ (a = x ∧ b = y) ∧ ¬ (a = y ∧ b = x)
  symm := ⟨fun _ _ h => ⟨h.1.symm, fun h' => h.2.2 ⟨h'.2, h'.1⟩, fun h' => h.2.1 ⟨h'.2, h'.1⟩⟩⟩
  loopless := ⟨fun a h => G.loopless.irrefl a h.1⟩

lemma trunc_isChain_notMem {X : Finset V} {R : V → V → Prop} :
    ∀ {p : List V}, p.IsChain R → (trunc X p).IsChain (fun a b => R a b ∧ a ∉ X)
  | [], _ => List.isChain_nil
  | [a], _ => by unfold trunc; split_ifs <;> simp [trunc]
  | a :: b :: l, h => by
    have hab := (List.isChain_cons_cons.1 h).1
    have ih := trunc_isChain_notMem (X := X) (List.isChain_cons_cons.1 h).2
    unfold trunc
    split_ifs with ha
    · exact List.isChain_singleton a
    · unfold trunc at ih ⊢
      split_ifs at ih ⊢ with hb
      · exact List.isChain_pair.2 ⟨hab, ha⟩
      · exact List.IsChain.cons_cons ⟨hab, ha⟩ ih

/-- If `X ∋ x, y` separates `A` from `B` in `G`, then every `A`–`X` separator of `G - xy` separates
`A` from `B` in `G`. -/
lemma separates_of_delEdge {G : SimpleGraph V} {A B X T : Finset V} {x y : V} (hx : x ∈ X)
    (hy : y ∈ X) (hX : Separates G A B X) (hT : Separates (delEdge G x y) A X T) :
    Separates G A B T := by
  intro p hp
  obtain ⟨hne', hlast, -⟩ := trunc_spec (X := X) (hX p hp)
  obtain ⟨hnd, hch, hne, hA, -⟩ := hp
  have hpath : IsABPath (delEdge G x y) A X (trunc X p) := by
    refine ⟨trunc_nodup hnd, (trunc_isChain_notMem hch).imp fun _ _ h => ⟨h.1, ?_, ?_⟩, hne', ?_,
      hlast⟩
    · exact fun h' => h.2 (h'.1 ▸ hx)
    · exact fun h' => h.2 (h'.1 ▸ hy)
    · rw [head_trunc hne]; exact hA
  obtain ⟨v, hv, hvT⟩ := hT _ hpath
  exact ⟨v, mem_trunc hv, hvT⟩

/-! ### Contracting an edge -/

/-- `G` with the edge `xy` contracted onto `x`: `y`'s edges move to `x` and `y` becomes isolated. -/
def contract (G : SimpleGraph V) (x y : V) : SimpleGraph V where
  Adj a b := a ≠ b ∧ a ≠ y ∧ b ≠ y ∧ (G.Adj a b ∨ (a = x ∧ G.Adj y b) ∨ (b = x ∧ G.Adj a y))
  symm := ⟨fun a b h => ⟨h.1.symm, h.2.2.1, h.2.1, by
    rcases h.2.2.2 with h' | h' | h'
    · exact Or.inl h'.symm
    · exact Or.inr (Or.inr ⟨h'.1, h'.2.symm⟩)
    · exact Or.inr (Or.inl ⟨h'.1, h'.2.symm⟩)⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- The image of a vertex set under the contraction. -/
def cset (x y : V) (A : Finset V) : Finset V := if y ∈ A then insert x (A.erase y) else A

lemma notMem_cset {x y : V} (hxy : x ≠ y) (A : Finset V) : y ∉ cset x y A := by
  unfold cset
  split_ifs
  · simp [hxy.symm]
  · assumption

lemma mem_of_mem_cset {x y v : V} {A : Finset V} (h : v ∈ cset x y A) (hvx : v ≠ x) : v ∈ A := by
  unfold cset at h
  split_ifs at h
  · exact mem_of_mem_erase ((mem_insert.1 h).resolve_left hvx)
  · exact h

lemma mem_or_of_x_mem_cset {x y : V} {A : Finset V} (h : x ∈ cset x y A) : x ∈ A ∨ y ∈ A := by
  unfold cset at h
  split_ifs at h with hy
  · exact Or.inr hy
  · exact Or.inl h

lemma chain_imp_mem {R S : V → V → Prop} :
    ∀ {l : List V}, l.IsChain R → (∀ a ∈ l, ∀ b ∈ l, R a b → S a b) → l.IsChain S
  | [], _, _ => List.isChain_nil
  | [a], _, _ => List.isChain_singleton a
  | a :: b :: l, h, hRS => by
    rw [List.isChain_cons_cons] at h ⊢
    exact ⟨hRS a (by simp) b (by simp) h.1, chain_imp_mem h.2 fun c hc d hd =>
      hRS c (List.mem_cons_of_mem _ hc) d (List.mem_cons_of_mem _ hd)⟩

lemma ne_of_mem_tail {G : SimpleGraph V} {x y : V} :
    ∀ {l : List V}, l.IsChain (contract G x y).Adj → ∀ v ∈ l.tail, v ≠ y
  | [], _, v, hv => absurd hv List.not_mem_nil
  | [_], _, v, hv => absurd hv List.not_mem_nil
  | a :: b :: l, h, v, hv => by
    rw [List.isChain_cons_cons] at h
    rcases List.mem_cons.1 hv with rfl | hv
    · exact h.1.2.2.1
    · exact ne_of_mem_tail h.2 v hv

lemma ne_y_of_isABPath {G : SimpleGraph V} {x y : V} (hxy : x ≠ y) {A B : Finset V} {p : List V}
    (hp : IsABPath (contract G x y) (cset x y A) (cset x y B) p) : ∀ v ∈ p, v ≠ y := by
  obtain ⟨-, hch, hne, hA, -⟩ := hp
  obtain ⟨a, l, rfl⟩ := List.exists_cons_of_ne_nil hne
  intro v hv
  rcases List.mem_cons.1 hv with rfl | hv
  · exact fun h => notMem_cset hxy A (h ▸ hA)
  · exact ne_of_mem_tail hch v hv

lemma isABPath_of {G : SimpleGraph V} {A B : Finset V} {p : List V} (hnd : p.Nodup)
    (hch : p.IsChain G.Adj) (hA : ∃ a ∈ A, p.head? = some a) (hB : ∃ b ∈ B, p.getLast? = some b) :
    IsABPath G A B p := by
  obtain ⟨a, ha, hpa⟩ := hA
  obtain ⟨b, hb, hpb⟩ := hB
  have hne : p ≠ [] := by rintro rfl; simp at hpa
  refine ⟨hnd, hch, hne, ?_, ?_⟩
  · rw [List.head?_eq_some_head hne, Option.some.injEq] at hpa; rwa [hpa]
  · rw [List.getLast?_eq_some_getLast hne, Option.some.injEq] at hpb; rwa [hpb]

lemma IsABPath.head? {G : SimpleGraph V} {A B : Finset V} {p : List V} (hp : IsABPath G A B p) :
    ∃ a ∈ A, p.head? = some a := by
  obtain ⟨-, -, hne, hA, -⟩ := hp
  exact ⟨_, hA, List.head?_eq_some_head hne⟩

lemma IsABPath.getLast? {G : SimpleGraph V} {A B : Finset V} {p : List V}
    (hp : IsABPath G A B p) : ∃ b ∈ B, p.getLast? = some b := by
  obtain ⟨-, -, hne, -, hB⟩ := hp
  exact ⟨_, hB, List.getLast?_eq_some_getLast hne⟩

/-- A path of the contracted graph lifts to a path of `G`, adding at most `y`, and only when the
path passes through `x`. -/
lemma lift {G : SimpleGraph V} {x y : V} (hxy : G.Adj x y) {A B : Finset V} {p : List V}
    (hp : IsABPath (contract G x y) (cset x y A) (cset x y B) p) :
    ∃ q, IsABPath G A B q ∧ ∀ v ∈ q, v ∈ p ∨ (v = y ∧ x ∈ p) := by
  have hxy' : x ≠ y := G.ne_of_adj hxy
  have hny := ne_y_of_isABPath hxy' hp
  obtain ⟨hnd, hch, hne, hA, hB⟩ := hp
  -- contracted adjacency between vertices other than `x` is adjacency in `G`
  have hG : ∀ a b, a ≠ x → b ≠ x → (contract G x y).Adj a b → G.Adj a b := by
    intro a b hax hbx h
    rcases h.2.2.2 with h' | h' | h'
    · exact h'
    · exact absurd h'.1 hax
    · exact absurd h'.1 hbx
  by_cases hxp : x ∉ p
  · refine ⟨p, ⟨hnd, chain_imp_mem hch fun a ha b hb h =>
      hG a b (fun e => hxp (e ▸ ha)) (fun e => hxp (e ▸ hb)) h, hne, ?_, ?_⟩,
      fun v hv => Or.inl hv⟩
    · exact mem_of_mem_cset hA fun e => hxp (e ▸ List.head_mem hne)
    · exact mem_of_mem_cset hB fun e => hxp (e ▸ List.getLast_mem hne)
  push Not at hxp
  obtain ⟨s, t, rfl⟩ := List.append_of_mem hxp
  have hnd' := hnd
  rw [List.nodup_append] at hnd'
  obtain ⟨hsnd, hxtnd, hst⟩ := hnd'
  have hxs : x ∉ s := fun h => hst x h x List.mem_cons_self rfl
  have hxt : x ∉ t := (List.nodup_cons.1 hxtnd).1
  have htnd : t.Nodup := (List.nodup_cons.1 hxtnd).2
  have hys : y ∉ s := fun h => hny y (List.mem_append_left _ h) rfl
  have hyt : y ∉ t := fun h => hny y (List.mem_append_right _ (List.mem_cons_of_mem _ h)) rfl
  rw [List.isChain_append] at hch
  obtain ⟨hsch, hxtch, hjoin⟩ := hch
  have hsG : s.IsChain G.Adj := chain_imp_mem hsch fun a ha b hb h =>
    hG a b (fun e => hxs (e ▸ ha)) (fun e => hxs (e ▸ hb)) h
  have htch : t.IsChain (contract G x y).Adj := hxtch.tail
  have htG : t.IsChain G.Adj := chain_imp_mem htch fun a ha b hb h =>
    hG a b (fun e => hxt (e ▸ ha)) (fun e => hxt (e ▸ hb)) h
  -- which of `x`, `y` can follow `s` and precede `t`
  let L : V → Prop := fun z => (∀ a ∈ s.getLast?, G.Adj a z) ∧ (s = [] → z ∈ A)
  let R : V → Prop := fun z => (∀ b ∈ t.head?, G.Adj z b) ∧ (t = [] → z ∈ B)
  have hL : L x ∨ L y := by
    rcases eq_or_ne s [] with hs | hs
    · subst hs
      simp only [List.nil_append, List.head_cons] at hA
      rcases mem_or_of_x_mem_cset hA with h | h
      · exact Or.inl ⟨by simp, fun _ => h⟩
      · exact Or.inr ⟨by simp, fun _ => h⟩
    · have hadj := hjoin (s.getLast hs) (List.getLast?_eq_some_getLast hs) x (by simp)
      have hax : s.getLast hs ≠ x := fun e => hxs (e ▸ List.getLast_mem hs)
      rcases hadj.2.2.2 with h | h | h
      · refine Or.inl ⟨fun a ha => ?_, fun h' => absurd h' hs⟩
        rw [List.getLast?_eq_some_getLast hs, Option.mem_def, Option.some.injEq] at ha
        exact ha ▸ h
      · exact absurd h.1 hax
      · refine Or.inr ⟨fun a ha => ?_, fun h' => absurd h' hs⟩
        rw [List.getLast?_eq_some_getLast hs, Option.mem_def, Option.some.injEq] at ha
        exact ha ▸ h.2
  have hR : R x ∨ R y := by
    rcases eq_or_ne t [] with ht | ht
    · subst ht
      simp only [List.getLast_append, List.getLast_singleton] at hB
      rcases mem_or_of_x_mem_cset hB with h | h
      · exact Or.inl ⟨by simp, fun _ => h⟩
      · exact Or.inr ⟨by simp, fun _ => h⟩
    · obtain ⟨b, t', rfl⟩ := List.exists_cons_of_ne_nil ht
      have hadj := (List.isChain_cons_cons.1 hxtch).1
      have hbx : b ≠ x := fun e => hxt (e ▸ List.mem_cons_self)
      rcases hadj.2.2.2 with h | h | h
      · refine Or.inl ⟨fun c hc => ?_, fun h' => absurd h' ht⟩
        rw [List.head?_cons, Option.mem_def, Option.some.injEq] at hc
        exact hc ▸ h
      · refine Or.inr ⟨fun c hc => ?_, fun h' => absurd h' ht⟩
        rw [List.head?_cons, Option.mem_def, Option.some.injEq] at hc
        exact hc ▸ h.2
      · exact absurd h.1 hbx
  -- the middle piece
  obtain ⟨m, hmne, hmnd, hmch, hmxy, hmL, hmR⟩ : ∃ m : List V, m ≠ [] ∧ m.Nodup ∧
      m.IsChain G.Adj ∧ (∀ v ∈ m, v = x ∨ v = y) ∧ (∃ z, m.head? = some z ∧ L z) ∧
      (∃ z, m.getLast? = some z ∧ R z) := by
    by_cases hLx : L x <;> by_cases hRx : R x
    · exact ⟨[x], by simp, by simp, by simp, by simp, ⟨x, rfl, hLx⟩, ⟨x, rfl, hRx⟩⟩
    · have hRy := hR.resolve_left hRx
      exact ⟨[x, y], by simp, by simp [hxy'], List.isChain_pair.2 hxy, by simp,
        ⟨x, rfl, hLx⟩, ⟨y, rfl, hRy⟩⟩
    · have hLy := hL.resolve_left hLx
      exact ⟨[y, x], by simp, by simp [hxy'.symm], List.isChain_pair.2 hxy.symm, by simp,
        ⟨y, rfl, hLy⟩, ⟨x, rfl, hRx⟩⟩
    · have hLy := hL.resolve_left hLx
      have hRy := hR.resolve_left hRx
      exact ⟨[y], by simp, by simp, by simp, by simp, ⟨y, rfl, hLy⟩, ⟨y, rfl, hRy⟩⟩
  obtain ⟨zl, hzl, hLzl⟩ := hmL
  obtain ⟨zr, hzr, hRzr⟩ := hmR
  have hms : ∀ v ∈ m, v ∉ s := fun v hv hvs => by
    rcases hmxy v hv with rfl | rfl
    · exact hxs hvs
    · exact hys hvs
  have hmt : ∀ v ∈ m, v ∉ t := fun v hv hvt => by
    rcases hmxy v hv with rfl | rfl
    · exact hxt hvt
    · exact hyt hvt
  refine ⟨s ++ m ++ t, isABPath_of ?_ ?_ ?_ ?_, fun v hv => ?_⟩
  · rw [List.nodup_append, List.nodup_append]
    refine ⟨⟨hsnd, hmnd, fun a ha b hb hab => hms b hb (hab ▸ ha)⟩, htnd, fun a ha b hb hab => ?_⟩
    subst hab
    rcases List.mem_append.1 ha with ha | ha
    · exact hst a ha a (List.mem_cons_of_mem _ hb) rfl
    · exact hmt a ha hb
  · rw [List.isChain_append, List.isChain_append]
    refine ⟨⟨hsG, hmch, fun a ha b hb => ?_⟩, htG, fun a ha b hb => ?_⟩
    · rw [hzl, Option.mem_def, Option.some.injEq] at hb
      exact hb ▸ hLzl.1 a ha
    · rw [List.getLast?_append_of_ne_nil _ hmne, hzr, Option.mem_def, Option.some.injEq] at ha
      exact ha ▸ hRzr.1 b hb
  · rcases eq_or_ne s [] with hs | hs
    · subst hs
      exact ⟨zl, hLzl.2 rfl, by simp [List.head?_append, hzl]⟩
    · obtain ⟨a, s', rfl⟩ := List.exists_cons_of_ne_nil hs
      refine ⟨a, ?_, by simp⟩
      simp only [List.cons_append, List.head_cons] at hA
      exact mem_of_mem_cset hA fun e => hxs (e ▸ List.mem_cons_self)
  · rcases eq_or_ne t [] with ht | ht
    · subst ht
      refine ⟨zr, hRzr.2 rfl, ?_⟩
      rw [List.append_nil, List.getLast?_append_of_ne_nil _ hmne, hzr]
    · refine ⟨t.getLast ht, ?_, ?_⟩
      · have : (s ++ x :: t).getLast hne = t.getLast ht := by
          rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast_cons ht]
        rw [this] at hB
        exact mem_of_mem_cset hB fun e => hxt (e ▸ List.getLast_mem ht)
      · rw [List.getLast?_append_of_ne_nil _ ht, List.getLast?_eq_some_getLast ht]
  · rcases List.mem_append.1 hv with hv | hv
    · rcases List.mem_append.1 hv with hv | hv
      · exact Or.inl (List.mem_append_left _ hv)
      · rcases hmxy v hv with rfl | rfl
        · exact Or.inl hxp
        · exact Or.inr ⟨rfl, hxp⟩
    · exact Or.inl (List.mem_append_right _ (List.mem_cons_of_mem _ hv))

/-! ### Projecting a path of `G` onto the contracted graph -/

/-- Remove consecutive repetitions. -/
def squash : List V → List V
  | [] => []
  | [a] => [a]
  | a :: b :: l => if a = b then squash (b :: l) else a :: squash (b :: l)

lemma squash_cons : ∀ (a : V) (l : List V), ∃ r, squash (a :: l) = a :: r
  | a, [] => ⟨[], rfl⟩
  | a, b :: l => by
    obtain ⟨r, hr⟩ := squash_cons b l
    unfold squash
    split_ifs with hab
    · subst hab; exact ⟨r, hr⟩
    · exact ⟨_, rfl⟩

lemma mem_squash : ∀ {l : List V} {v : V}, v ∈ squash l → v ∈ l
  | [], _, h => by simp [squash] at h
  | [a], _, h => h
  | a :: b :: l, v, h => by
    unfold squash at h
    split_ifs at h
    · exact List.mem_cons_of_mem _ (mem_squash h)
    · rcases List.mem_cons.1 h with rfl | h
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (mem_squash h)

lemma getLast?_squash : ∀ l : List V, (squash l).getLast? = l.getLast?
  | [] => rfl
  | [_] => rfl
  | a :: b :: l => by
    have ih := getLast?_squash (b :: l)
    obtain ⟨r, hr⟩ := squash_cons b l
    unfold squash
    split_ifs
    · rw [ih, List.getLast?_cons_cons]
    · rw [List.getLast?_cons_cons, ← ih, hr, List.getLast?_cons_cons]

lemma squash_isChain {R : V → V → Prop} :
    ∀ {l : List V}, l.IsChain (fun a b => a = b ∨ R a b) → (squash l).IsChain R
  | [], _ => List.isChain_nil
  | [a], _ => List.isChain_singleton a
  | a :: b :: l, h => by
    rw [List.isChain_cons_cons] at h
    have ih := squash_isChain h.2
    obtain ⟨r, hr⟩ := squash_cons b l
    unfold squash
    split_ifs with hab
    · exact ih
    · rw [hr] at ih ⊢
      exact List.IsChain.cons_cons (h.1.resolve_left hab) ih

/-- The vertex map of the contraction. -/
def proj (x y : V) (v : V) : V := if v = y then x else v

lemma proj_mem_cset {x y v : V} {A : Finset V} (hv : v ∈ A) : proj x y v ∈ cset x y A := by
  unfold proj cset
  split_ifs with h1 h2 <;> simp_all

lemma proj_adj {G : SimpleGraph V} {x y a b : V} (hxy : G.Adj x y) (h : G.Adj a b) :
    proj x y a = proj x y b ∨ (contract G x y).Adj (proj x y a) (proj x y b) := by
  have hxy' : x ≠ y := G.ne_of_adj hxy
  have hab : a ≠ b := G.ne_of_adj h
  unfold proj
  by_cases ha : a = y <;> by_cases hb : b = y
  · exact absurd (ha.trans hb.symm) hab
  · subst ha
    simp only [ite_true, hb, ite_false]
    by_cases hbx : b = x
    · exact Or.inl hbx.symm
    · exact Or.inr ⟨Ne.symm hbx, hxy', hb, Or.inr (Or.inl ⟨rfl, h⟩)⟩
  · subst hb
    simp only [ite_true, ha, ite_false]
    by_cases hax : a = x
    · exact Or.inl hax
    · exact Or.inr ⟨hax, ha, hxy', Or.inr (Or.inr ⟨rfl, h⟩)⟩
  · simp only [ha, hb, ite_false]
    exact Or.inr ⟨hab, ha, hb, Or.inl h⟩

/-- Every `A`–`B` path of `G` meets the preimage of any separator of the contraction. -/
lemma exists_proj_mem {G : SimpleGraph V} {x y : V} (hxy : G.Adj x y) {A B Y : Finset V}
    (hY : Separates (contract G x y) (cset x y A) (cset x y B) Y) {p : List V}
    (hp : IsABPath G A B p) : ∃ v ∈ p, proj x y v ∈ Y := by
  obtain ⟨-, hch, hne, hA, hB⟩ := hp
  obtain ⟨a, l, rfl⟩ := List.exists_cons_of_ne_nil hne
  obtain ⟨r, hr⟩ := squash_cons (proj x y a) (l.map (proj x y))
  have hch' : (squash ((a :: l).map (proj x y))).IsChain (contract G x y).Adj := by
    refine squash_isChain ?_
    rw [List.isChain_map]
    exact hch.imp fun a b h => proj_adj hxy h
  have hwalk : IsABWalk (contract G x y) (cset x y A) (cset x y B)
      (squash ((a :: l).map (proj x y))) := by
    rw [List.map_cons, hr] at hch' ⊢
    refine ⟨hch', List.cons_ne_nil _ _, proj_mem_cset hA, ?_⟩
    have h1 := getLast?_squash ((a :: l).map (proj x y))
    rw [List.map_cons, hr, List.getLast?_eq_some_getLast (List.cons_ne_nil _ _), ← List.map_cons,
      List.getLast?_map, List.getLast?_eq_some_getLast hne, Option.map_some,
      Option.some.injEq] at h1
    rw [h1]
    exact proj_mem_cset hB
  obtain ⟨w, hw, hwY⟩ := hY.meets_walk hwalk
  obtain ⟨v, hv, rfl⟩ := List.mem_map.1 (mem_squash hw)
  exact ⟨v, hv, hwY⟩

/-! ### The induction -/

section Fintype

variable [Fintype V]

/-- The number of ordered adjacent pairs, the induction measure. -/
noncomputable def ec (G : SimpleGraph V) : ℕ := by
  classical exact #(univ.filter fun q : V × V => G.Adj q.1 q.2)

lemma ec_delEdge_lt {G : SimpleGraph V} {x y : V} (hxy : G.Adj x y) :
    ec (delEdge G x y) < ec G := by
  classical
  unfold ec
  convert card_lt_card (s := univ.filter fun q : V × V => (delEdge G x y).Adj q.1 q.2)
    (t := univ.filter fun q : V × V => G.Adj q.1 q.2) ?_
  rw [Finset.ssubset_iff_of_subset (fun q hq => mem_filter.2 ⟨mem_univ _, (mem_filter.1 hq).2.1⟩)]
  exact ⟨(x, y), mem_filter.2 ⟨mem_univ _, hxy⟩, fun h => (mem_filter.1 h).2.2.1 ⟨rfl, rfl⟩⟩

lemma ec_contract_lt {G : SimpleGraph V} {x y : V} (hxy : G.Adj x y) :
    ec (contract G x y) < ec G := by
  classical
  have hxy' : x ≠ y := G.ne_of_adj hxy
  unfold ec
  let S := univ.filter fun q : V × V => (contract G x y).Adj q.1 q.2
  let T := univ.filter fun q : V × V => G.Adj q.1 q.2
  have hT : ∀ a b, G.Adj a b → (a, b) ∈ T := fun a b h => mem_filter.2 ⟨mem_univ _, h⟩
  let f : V × V → V × V := fun q =>
    if G.Adj q.1 q.2 then q else if q.1 = x then (y, q.2) else (q.1, y)
  have hmaps : ∀ q ∈ S, f q ∈ T.erase (x, y) := by
    rintro ⟨a, b⟩ hq
    obtain ⟨hab, hay, hby, h⟩ := (mem_filter.1 hq).2
    refine mem_erase.2 ?_
    change (if G.Adj a b then (a, b) else if a = x then (y, b) else (a, y)) ≠ (x, y) ∧
      (if G.Adj a b then (a, b) else if a = x then (y, b) else (a, y)) ∈ T
    split_ifs with h1 h2
    · exact ⟨fun e => hby (Prod.ext_iff.1 e).2, hT a b h1⟩
    · rcases h with h | h | h
      · exact absurd h h1
      · exact ⟨fun e => hxy' (Prod.ext_iff.1 e).1.symm, hT y b h.2⟩
      · exact absurd (h.1 ▸ h2) hab
    · rcases h with h | h | h
      · exact absurd h h1
      · exact absurd h.1 h2
      · exact ⟨fun e => h2 (Prod.ext_iff.1 e).1, hT a y h.2⟩
  have hinj : Set.InjOn f S := by
    rintro ⟨a, b⟩ hq ⟨a', b'⟩ hq' he
    obtain ⟨-, hay, hby, h⟩ := (mem_filter.1 hq).2
    obtain ⟨-, hay', hby', h'⟩ := (mem_filter.1 hq').2
    simp only [f] at he
    split_ifs at he <;> simp_all [Prod.ext_iff]
  have hle := card_le_card (s := S.image f) (t := T.erase (x, y)) fun q hq => by
    obtain ⟨q', hq', rfl⟩ := mem_image.1 hq
    exact hmaps q' hq'
  rw [card_image_of_injOn hinj, card_erase_of_mem (hT x y hxy)] at hle
  have : 0 < #T := card_pos.2 ⟨(x, y), hT x y hxy⟩
  change #S < #T
  omega

lemma isABPath_singleton {G : SimpleGraph V} {A B : Finset V} {v : V} (hA : v ∈ A) (hB : v ∈ B) :
    IsABPath G A B [v] :=
  ⟨List.nodup_singleton v, List.isChain_singleton v, List.cons_ne_nil _ _, hA, hB⟩

/-- With no edges, `A ∩ B` separates and singletons give the paths. -/
lemma exists_disjoint_paths_of_forall_not_adj {G : SimpleGraph V} {A B : Finset V} {k : ℕ}
    (hG : ∀ a b, ¬ G.Adj a b) (h : ∀ X, Separates G A B X → k ≤ #X) :
    ∃ PP : Finset (List V), #PP = k ∧ (∀ p ∈ PP, IsABPath G A B p) ∧
      ∀ p ∈ PP, ∀ p' ∈ PP, p ≠ p' → p.Disjoint p' := by
  have hsep : Separates G A B (A ∩ B) := by
    rintro p ⟨-, hch, hne, hA, hB⟩
    obtain ⟨a, l, rfl⟩ := List.exists_cons_of_ne_nil hne
    rcases l with _ | ⟨b, l⟩
    · exact ⟨a, List.mem_cons_self, mem_inter.2 ⟨hA, hB⟩⟩
    · exact absurd (List.isChain_cons_cons.1 hch).1 (hG a b)
  obtain ⟨S, hS, hcard⟩ := exists_subset_card_eq (h _ hsep)
  have hinj : Set.InjOn (fun v : V => [v]) S := fun v _ w _ e => List.singleton_injective e
  refine ⟨S.image fun v => [v], by rw [card_image_of_injOn hinj, hcard], fun p hp => ?_,
    fun p hp p' hp' hpp' => ?_⟩
  · obtain ⟨v, hv, rfl⟩ := mem_image.1 hp
    obtain ⟨hA, hB⟩ := mem_inter.1 (hS hv)
    exact isABPath_singleton hA hB
  · obtain ⟨v, -, rfl⟩ := mem_image.1 hp
    obtain ⟨w, -, rfl⟩ := mem_image.1 hp'
    intro u hu hu'
    rw [List.mem_singleton] at hu hu'
    exact hpp' (by rw [← hu, ← hu'])

lemma exists_disjoint_paths_aux (n : ℕ) : ∀ (G : SimpleGraph V) (A B : Finset V) (k : ℕ),
    ec G = n → (∀ X, Separates G A B X → k ≤ #X) →
    ∃ PP : Finset (List V), #PP = k ∧ (∀ p ∈ PP, IsABPath G A B p) ∧
      ∀ p ∈ PP, ∀ p' ∈ PP, p ≠ p' → p.Disjoint p' := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro G A B k hn h
  by_cases hG : ∀ a b, ¬ G.Adj a b
  · exact exists_disjoint_paths_of_forall_not_adj hG h
  push Not at hG
  obtain ⟨x, y, hxy⟩ := hG
  have hxy' : x ≠ y := G.ne_of_adj hxy
  by_cases hbig : ∀ Y, Separates (contract G x y) (cset x y A) (cset x y B) Y → k ≤ #Y
  · -- the contraction has `k` disjoint paths; lift them
    obtain ⟨PP, hcard, hPP, hd⟩ := ih _ (hn ▸ ec_contract_lt hxy) _ _ _ _ rfl hbig
    have hl : ∀ p ∈ PP, ∃ q, IsABPath G A B q ∧ ∀ v ∈ q, v ∈ p ∨ (v = y ∧ x ∈ p) :=
      fun p hp => lift hxy (hPP p hp)
    choose! f hf hfmem using hl
    have hdisj : ∀ p ∈ PP, ∀ p' ∈ PP, p ≠ p' → (f p).Disjoint (f p') := by
      intro p hp p' hp' hpp' v hv hv'
      have hny := ne_y_of_isABPath hxy' (hPP p hp)
      have hny' := ne_y_of_isABPath hxy' (hPP p' hp')
      rcases hfmem p hp v hv with h1 | ⟨h1e, h1⟩ <;>
        rcases hfmem p' hp' v hv' with h2 | ⟨h2e, h2⟩
      · exact hd p hp p' hp' hpp' h1 h2
      · exact hny v h1 h2e
      · exact hny' v h2 h1e
      · exact hd p hp p' hp' hpp' h1 h2
    have hinj : Set.InjOn f PP := by
      intro p hp p' hp' he
      by_contra hne
      obtain ⟨-, -, hqne, -, -⟩ := hf p hp
      have hm : (f p).head hqne ∈ f p' := by rw [← he]; exact List.head_mem hqne
      exact hdisj p hp p' hp' hne (List.head_mem hqne) hm
    refine ⟨PP.image f, by rw [card_image_of_injOn hinj, hcard], fun q hq => ?_,
      fun q hq q' hq' hqq' => ?_⟩
    · obtain ⟨p, hp, rfl⟩ := mem_image.1 hq
      exact hf p hp
    · obtain ⟨p, hp, rfl⟩ := mem_image.1 hq
      obtain ⟨p', hp', rfl⟩ := mem_image.1 hq'
      exact hdisj p hp p' hp' fun e => hqq' (e ▸ rfl)
  -- a small separator `Y` of the contraction
  push Not at hbig
  obtain ⟨Y, hY, hYk⟩ := hbig
  have hY₀ : Separates (contract G x y) (cset x y A) (cset x y B) (Y.erase y) := fun p hp => by
    obtain ⟨v, hv, hvY⟩ := hY p hp
    exact ⟨v, hv, mem_erase.2 ⟨ne_y_of_isABPath hxy' hp v hv, hvY⟩⟩
  have hY₀card := card_le_card (erase_subset y Y)
  have hproj : ∀ v, v ≠ y → proj x y v = v := fun v hv => by simp [proj, hv]
  have hxY₀ : x ∈ Y.erase y := by
    by_contra hx
    have hsep : Separates G A B (Y.erase y) := fun p hp => by
      obtain ⟨v, hv, hvY⟩ := exists_proj_mem hxy hY₀ hp
      by_cases hvy : v = y
      · simp only [hvy, proj, ite_true] at hvY
        exact absurd hvY hx
      · exact ⟨v, hv, hproj v hvy ▸ hvY⟩
    have := h _ hsep
    omega
  -- `X = Y ∪ {y}` is a separator of `G` with exactly `k` vertices, containing `x` and `y`
  have hX : Separates G A B (insert y (Y.erase y)) := fun p hp => by
    obtain ⟨v, hv, hvY⟩ := exists_proj_mem hxy hY₀ hp
    by_cases hvy : v = y
    · exact ⟨v, hv, hvy ▸ mem_insert_self _ _⟩
    · exact ⟨v, hv, mem_insert_of_mem (hproj v hvy ▸ hvY)⟩
  have hXk : #(insert y (Y.erase y)) = k := by
    have h1 := h _ hX
    have h2 : #(insert y (Y.erase y)) = #(Y.erase y) + 1 := card_insert_of_notMem (notMem_erase y Y)
    omega
  have hxX : x ∈ insert y (Y.erase y) := mem_insert_of_mem hxY₀
  have hyX : y ∈ insert y (Y.erase y) := mem_insert_self _ _
  -- `k` disjoint `A`–`X` and `B`–`X` paths in `G - xy`
  have hlt : ec (delEdge G x y) < n := hn ▸ ec_delEdge_lt hxy
  obtain ⟨PP, hcP, hPP, hdP⟩ := ih _ hlt (delEdge G x y) A _ k rfl fun T hT =>
    h T (separates_of_delEdge hxX hyX hX hT)
  obtain ⟨QQ, hcQ, hQQ, hdQ⟩ := ih _ hlt (delEdge G x y) B _ k rfl fun T hT =>
    h T (separates_of_delEdge hxX hyX hX.symm hT).symm
  have hmono : ∀ a b, (delEdge G x y).Adj a b → G.Adj a b := fun a b h => h.1
  obtain ⟨PP', hcP', hPP', hdP'⟩ := exists_onlyLast PP (fun p hp => (hPP p hp).mono hmono) hdP
  obtain ⟨QQ', hcQ', hQQ', hdQ'⟩ := exists_onlyLast QQ (fun p hp => (hQQ p hp).mono hmono) hdQ
  obtain ⟨RR, hcR, hRR, hdR⟩ := exists_of_join hX PP' QQ' hPP' hQQ' hdP' hdQ'
    (by rw [hcP', hcP, hXk]) (by rw [hcQ', hcQ, hXk])
  exact ⟨RR, hcR.trans hXk, hRR, hdR⟩

end Fintype

end GraphClassics.Menger

open GraphClassics.Menger in
/-- **Menger's theorem** (1927), vertex form for `A`–`B` paths: if every set of vertices meeting all
`A`–`B` paths has at least `k` vertices, there are `k` pairwise vertex-disjoint `A`–`B` paths. -/
theorem GraphClassics.Menger.exists_disjoint_paths {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (A B : Finset V) (k : ℕ) (h : ∀ X, Separates G A B X → k ≤ #X) :
    ∃ PP : Finset (List V), #PP = k ∧ (∀ p ∈ PP, IsABPath G A B p) ∧
      ∀ p ∈ PP, ∀ p' ∈ PP, p ≠ p' → p.Disjoint p' :=
  exists_disjoint_paths_aux _ G A B k rfl h

open GraphClassics.Menger in
/-- The easy direction: a family of disjoint `A`–`B` paths is no larger than any separator. -/
theorem GraphClassics.Menger.card_le_of_separates {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {A B X : Finset V} (hX : Separates G A B X) (PP : Finset (List V))
    (hPP : ∀ p ∈ PP, IsABPath G A B p) (hd : ∀ p ∈ PP, ∀ p' ∈ PP, p ≠ p' → p.Disjoint p') :
    #PP ≤ #X := by
  rcases PP.eq_empty_or_nonempty with rfl | ⟨p₀, hp₀⟩
  · simp
  have : Nonempty V := ⟨p₀.head (hPP p₀ hp₀).2.2.1⟩
  have hm : ∀ p ∈ PP, ∃ v ∈ X, v ∈ p := fun p hp => by
    obtain ⟨v, hv, hvX⟩ := hX p (hPP p hp)
    exact ⟨v, hvX, hv⟩
  choose! g hgX hgp using hm
  refine card_le_card_of_injOn g (fun p hp => hgX p hp) fun p hp p' hp' he => ?_
  by_contra hne
  exact hd p hp p' hp' hne (hgp p hp) (he ▸ hgp p' hp')
