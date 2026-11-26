import GraphClassics.Fan
import Mathlib.Data.List.Rotate

/-!
# Dirac's theorem on cycles through `k` vertices

In a `k`-connected graph with `k ≥ 2` (more than `k` vertices, and no set of fewer than `k`
vertices separates two vertices outside it), any `k` vertices lie on a common cycle (Dirac 1960):
`GraphClassics.Menger.exists_isCycle_superset`.

## Proof

Induction on the set `S`. Two vertices lie on a cycle formed by two internally disjoint paths
(Whitney's form of Menger's theorem). For larger `S`, take `x ∈ S` and a cycle `C` through
`S \ {x}` missing `x`. A fan from `x` to `C` (`exists_fan`) with `r = min(k, |C|)` paths has `r`
distinct ends on `C`; they cut `C` into `r` stretches, and since `S \ {x}` has fewer than `r`
vertices off the ends (or all of `C` is ends), the interior of some stretch between consecutive
ends `y`, `y'` avoids `S`. Replacing that stretch by the detour `y → x → y'` along the fan gives a
cycle through `S`.

Cycles are lists `c` of distinct vertices with consecutive entries adjacent and the last adjacent
to the first (`Closed`); the final statement converts to a Mathlib `Walk.IsCycle`.
-/

set_option linter.unusedSectionVars false

open Finset

namespace GraphClassics.Menger

variable {V : Type*} [DecidableEq V]

/-- `c` is closed under `R`: consecutive entries, and the last and first, are related. -/
def Closed (R : V → V → Prop) : List V → Prop
  | [] => True
  | a :: l => (a :: l ++ [a]).IsChain R

lemma closed_append_comm {R : V → V → Prop} {A D : List V} (h : Closed R (A ++ D)) :
    Closed R (D ++ A) := by
  rcases A with _ | ⟨a, A'⟩
  · simpa using h
  rcases D with _ | ⟨d, D'⟩
  · simpa using h
  -- `a :: A' ++ d :: D' ++ [a]` is a chain; so are its two arcs, which join at `a`
  have hc : (a :: A' ++ d :: D' ++ [a]).IsChain R := by simpa [Closed] using h
  have h1 : ((a :: A') ++ [d]).IsChain R := by
    have : a :: A' ++ d :: D' ++ [a] = ((a :: A') ++ [d]) ++ (D' ++ [a]) := by simp
    rw [this, List.isChain_append] at hc
    exact hc.1
  have h2 : (d :: D' ++ [a]).IsChain R := by
    have : a :: A' ++ d :: D' ++ [a] = (a :: A') ++ (d :: D' ++ [a]) := by simp
    rw [this, List.isChain_append] at hc
    exact hc.2.1
  have hj := join_isChain (List.cons_ne_nil _ _) (List.cons_ne_nil _ _)
    (by simp : (d :: D' ++ [a]).getLast (by simp) = ((a :: A') ++ [d]).head (by simp)) h2 h1
  show (d :: D' ++ a :: A' ++ [d]).IsChain R
  convert hj using 1
  simp [join]

lemma closed_rotate {R : V → V → Prop} {c : List V} (h : Closed R c) (n : ℕ) :
    Closed R (c.rotate n) := by
  rw [List.rotate_eq_drop_append_take_mod]
  refine closed_append_comm ?_
  rwa [List.take_append_drop]

/-- Walking along `e :: L` from an element `e ∈ E`: either some stretch between two elements of `E`
has no element of `T` strictly inside, or the final stretch after the last element of `E` has none,
or every stretch has an element of `T \ E`, so there are at least as many of those as elements of
`E`. -/
lemma exists_gap (E T : Finset V) (n : ℕ) : ∀ (e : V) (L : List V), L.length = n → e ∈ E →
    (e :: L).Nodup →
    (∃ A y g y' B, e :: L = A ++ y :: g ++ y' :: B ∧ y ∈ E ∧ y' ∈ E ∧ ∀ z ∈ g, z ∉ T) ∨
    (∃ A y g, e :: L = A ++ y :: g ∧ y ∈ E ∧ ∀ z ∈ g, z ∉ E ∧ z ∉ T) ∨
    #((e :: L).toFinset.filter (· ∈ E)) ≤ #((e :: L).toFinset.filter fun z => z ∈ T ∧ z ∉ E) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro e L hn he hnd
  set g := L.takeWhile fun z => decide (z ∉ E) with hg
  set rest := L.dropWhile fun z => decide (z ∉ E) with hrest
  have hL : L = g ++ rest := (List.takeWhile_append_dropWhile).symm
  have hgE : ∀ z ∈ g, z ∉ E := fun z hz => by
    have := List.all_eq_true.1 (List.all_takeWhile (p := fun z => decide (z ∉ E)) (l := L)) z hz
    simpa using this
  by_cases hgT : ∀ z ∈ g, z ∉ T
  · rcases hrest' : rest with _ | ⟨y', B⟩
    · refine Or.inr (Or.inl ⟨[], e, g, ?_, he, fun z hz => ⟨hgE z hz, hgT z hz⟩⟩)
      rw [hL, hrest']; simp
    · have hy' : y' ∈ E := by
        have := List.head_dropWhile_not (fun z => decide (z ∉ E)) (l := L)
          (by rw [← hrest, hrest']; simp)
        simp only [← hrest, hrest', List.head_cons, decide_eq_false_iff_not, not_not] at this
        exact this
      refine Or.inl ⟨[], e, g, y', B, ?_, he, hy', hgT⟩
      rw [hL, hrest']; simp
  push Not at hgT
  obtain ⟨t, htg, htT⟩ := hgT
  have htE := hgE t htg
  rcases hrest' : rest with _ | ⟨y', B⟩
  · refine Or.inr (Or.inr ?_)
    have h1 : (e :: L).toFinset.filter (· ∈ E) = {e} := by
      ext z
      simp only [mem_filter, List.mem_toFinset, mem_singleton]
      constructor
      · rintro ⟨hz, hzE⟩
        rw [hL, hrest', List.append_nil] at hz
        rcases List.mem_cons.1 hz with rfl | hz
        · rfl
        · exact absurd hzE (hgE z hz)
      · rintro rfl; exact ⟨List.mem_cons_self, he⟩
    rw [h1, card_singleton]
    refine card_pos.2 ⟨t, mem_filter.2 ⟨List.mem_toFinset.2 ?_, htT, htE⟩⟩
    rw [hL]
    exact List.mem_cons_of_mem _ (List.mem_append_left _ htg)
  · have hy' : y' ∈ E := by
      have := List.head_dropWhile_not (fun z => decide (z ∉ E)) (l := L)
          (by rw [← hrest, hrest']; simp)
      simp only [← hrest, hrest', List.head_cons, decide_eq_false_iff_not, not_not] at this
      exact this
    have hLsplit : e :: L = (e :: g) ++ y' :: B := by rw [hL, hrest']; simp
    have hlen : B.length < n := by
      rw [← hn, hL, hrest']; simp; omega
    have hnd' : (y' :: B).Nodup := by
      rw [hLsplit] at hnd
      exact (List.nodup_append.1 hnd).2.1
    rcases ih _ hlen y' B rfl hy' hnd' with ⟨A, y, g', y'', B', hsplit, hy, hy'', hg'⟩ |
        ⟨A, y, g', hsplit, hy, hg'⟩ | hcount
    · refine Or.inl ⟨(e :: g) ++ A, y, g', y'', B', ?_, hy, hy'', hg'⟩
      rw [hLsplit, hsplit]; simp
    · refine Or.inr (Or.inl ⟨(e :: g) ++ A, y, g', ?_, hy, hg'⟩)
      rw [hLsplit, hsplit]; simp
    · refine Or.inr (Or.inr ?_)
      have hdisj := (List.nodup_append.1 (hLsplit ▸ hnd)).2.2
      have he' : e ∉ y' :: B := fun hm => hdisj e List.mem_cons_self e hm rfl
      have ht' : t ∉ y' :: B := fun hm =>
        hdisj t (List.mem_cons_of_mem _ htg) t hm rfl
      have h1 : (e :: L).toFinset.filter (· ∈ E) =
          insert e ((y' :: B).toFinset.filter (· ∈ E)) := by
        ext z
        simp only [mem_filter, List.mem_toFinset, mem_insert, hLsplit, List.mem_append,
          List.mem_cons]
        constructor
        · rintro ⟨(rfl | hz) | hz, hzE⟩
          · exact Or.inl rfl
          · exact absurd hzE (hgE z hz)
          · exact Or.inr ⟨by simpa using hz, hzE⟩
        · rintro (rfl | ⟨hz, hzE⟩)
          · exact ⟨Or.inl (Or.inl rfl), he⟩
          · exact ⟨Or.inr (by simpa using hz), hzE⟩
      have h2 : insert t ((y' :: B).toFinset.filter fun z => z ∈ T ∧ z ∉ E) ⊆
          (e :: L).toFinset.filter fun z => z ∈ T ∧ z ∉ E := by
        intro z hz
        simp only [mem_insert, mem_filter, List.mem_toFinset] at hz ⊢
        rw [hLsplit]
        rcases hz with rfl | ⟨hz, hzT⟩
        · exact ⟨List.mem_append_left _ (List.mem_cons_of_mem _ htg), htT, htE⟩
        · exact ⟨List.mem_append_right _ hz, hzT⟩
      rw [h1, card_insert_of_notMem (fun hm => he' (List.mem_toFinset.1 (mem_filter.1 hm).1))]
      have := card_le_card h2
      rw [card_insert_of_notMem (fun hm => ht' (List.mem_toFinset.1 (mem_filter.1 hm).1))] at this
      omega

/-- On a cyclic list carrying a set `E` of at least two marked vertices, if fewer vertices of `T`
than of `E` are unmarked, some stretch between two cyclically consecutive marked vertices has no
vertex of `T` strictly inside. -/
lemma exists_rotate_gap {c : List V} (hnd : c.Nodup) (E T : Finset V) (hEc : ∀ e ∈ E, e ∈ c)
    (hE2 : 2 ≤ #E) (hcount : #(T.filter (· ∉ E)) < #E) :
    ∃ n y g y' B, c.rotate n = y :: g ++ y' :: B ∧ y ∈ E ∧ y' ∈ E ∧ ∀ z ∈ g, z ∉ T := by
  obtain ⟨e, he⟩ : E.Nonempty := card_pos.1 (by omega)
  obtain ⟨P, Q, rfl⟩ := List.append_of_mem (hEc e he)
  have hrot : (P ++ e :: Q).rotate P.length = e :: (Q ++ P) := by
    rw [List.rotate_append_length_eq]; simp
  have hnd' : (e :: (Q ++ P)).Nodup := hrot ▸ List.nodup_rotate.2 hnd
  have hmem : ∀ z, z ∈ e :: (Q ++ P) ↔ z ∈ P ++ e :: Q := fun z => by
    rw [← hrot, List.mem_rotate]
  rcases exists_gap E T _ e (Q ++ P) rfl he hnd' with ⟨A, y, g, y', B, hs, hy, hy', hg⟩ |
      ⟨A, y, g, hs, hy, hg⟩ | hc
  · refine ⟨P.length + A.length, y, g, y', B ++ A, ?_, hy, hy', hg⟩
    rw [← List.rotate_rotate, hrot, hs, List.append_assoc, List.rotate_append_length_eq]
    simp
  · rcases A with _ | ⟨a, A'⟩
    · -- then `E` has only `e` on the list
      exfalso
      simp only [List.nil_append, List.cons.injEq] at hs
      obtain ⟨rfl, hsg⟩ := hs
      obtain ⟨e', he', hne⟩ := Finset.exists_mem_ne (by omega : 1 < #E) e
      have := (hmem e').2 (hEc e' he')
      rw [hsg] at this
      rcases List.mem_cons.1 this with h | h
      · exact hne h
      · exact (hg e' h).1 he'
    · have ha : a = e := by simp only [List.cons_append, List.cons.injEq] at hs; exact hs.1.symm
      subst ha
      refine ⟨P.length + (a :: A').length, y, g, a, A', ?_, hy, he, fun z hz => (hg z hz).2⟩
      rw [← List.rotate_rotate, hrot, hs, List.rotate_append_length_eq]
  · exfalso
    have h1 : (e :: (Q ++ P)).toFinset.filter (· ∈ E) = E := by
      ext z
      simp only [mem_filter, List.mem_toFinset]
      exact ⟨fun h => h.2, fun h => ⟨(hmem z).2 (hEc z h), h⟩⟩
    have h2 : (e :: (Q ++ P)).toFinset.filter (fun z => z ∈ T ∧ z ∉ E) ⊆ T.filter (· ∉ E) :=
      fun z hz => by
        simp only [mem_filter] at hz ⊢
        exact hz.2
    rw [h1] at hc
    have := card_le_card h2
    omega

/-- `c` lists the vertices of a cycle of `G`. -/
def IsCyc (G : SimpleGraph V) (c : List V) : Prop := c.Nodup ∧ 3 ≤ c.length ∧ Closed G.Adj c

/-- An `s`–`t` path with `s ≠ t` is `s`, its interior, then `t`. -/
lemma exists_interior {G : SimpleGraph V} {s t : V} (hst : s ≠ t) {p : List V}
    (hp : IsABPath G {s} {t} p) : ∃ P, p = s :: (P ++ [t]) := by
  obtain ⟨-, -, hne, hps, hpt⟩ := hp
  obtain ⟨a, l, rfl⟩ := List.exists_cons_of_ne_nil hne
  rw [List.head_cons, mem_singleton] at hps
  subst a
  have hl : l ≠ [] := by
    rintro rfl
    exact hst (by simpa using hpt)
  rw [List.getLast_cons hl, mem_singleton] at hpt
  exact ⟨l.dropLast, by rw [← hpt, List.dropLast_append_getLast]⟩

/-- Two distinct `s`–`t` paths sharing only `s` and `t` form a cycle. -/
lemma exists_isCyc_of_paths {G : SimpleGraph V} {s t : V} (hst : s ≠ t) {p q : List V}
    (hp : IsABPath G {s} {t} p) (hq : IsABPath G {s} {t} q) (hpq : p ≠ q)
    (hint : ∀ v ∈ p, v ∈ q → v = s ∨ v = t) : ∃ c, IsCyc G c ∧ s ∈ c ∧ t ∈ c := by
  obtain ⟨P, rfl⟩ := exists_interior hst hp
  obtain ⟨Q, rfl⟩ := exists_interior hst hq
  obtain ⟨hpnd, hpch, -⟩ := hp
  obtain ⟨hqnd, hqch, -⟩ := hq
  refine ⟨s :: (P ++ t :: Q.reverse), ⟨?_, ?_, ?_⟩, List.mem_cons_self, by simp⟩
  · -- distinct vertices
    have hsP : s ∉ P := fun h => (List.nodup_cons.1 hpnd).1 (List.mem_append_left _ h)
    have hst' : s ∉ [t] := by simpa using hst
    have hsQ : s ∉ Q := fun h => (List.nodup_cons.1 hqnd).1 (List.mem_append_left _ h)
    have hPt : t ∉ P := fun h =>
      List.disjoint_of_nodup_append (List.nodup_cons.1 hpnd).2 h (List.mem_singleton_self _)
    have hQt : t ∉ Q := fun h =>
      List.disjoint_of_nodup_append (List.nodup_cons.1 hqnd).2 h (List.mem_singleton_self _)
    have hPnd : P.Nodup := (List.nodup_append.1 (List.nodup_cons.1 hpnd).2).1
    have hQnd : Q.Nodup := (List.nodup_append.1 (List.nodup_cons.1 hqnd).2).1
    refine List.nodup_cons.2 ⟨by simp [hsP, hst, hsQ], List.nodup_append.2 ⟨hPnd,
      List.nodup_cons.2 ⟨by simpa using hQt, List.nodup_reverse.2 hQnd⟩, fun a ha b hb hab => ?_⟩⟩
    subst hab
    rcases List.mem_cons.1 hb with rfl | hb
    · exact hPt ha
    · rcases hint a (by simp [ha]) (by simp [List.mem_reverse.1 hb]) with rfl | rfl
      · exact hsP ha
      · exact hPt ha
  · -- at least three vertices
    simp only [List.length_cons, List.length_append, List.length_reverse]
    by_contra hlt
    have hP : P = [] := List.eq_nil_of_length_eq_zero (by omega)
    have hQ : Q = [] := List.eq_nil_of_length_eq_zero (by omega)
    exact hpq (by rw [hP, hQ])
  · -- closed
    have hj := join_isChain (l₁ := s :: (P ++ [t])) (l₂ := (s :: (Q ++ [t])).reverse)
      (List.cons_ne_nil _ _) (by simp) (by simp) hpch (reverse_isChain_adj hqch)
    show (s :: (P ++ t :: Q.reverse) ++ [s]).IsChain G.Adj
    convert hj using 1
    simp [join]

/-- Replacing the stretch `y, g, y'` of a cycle by a detour `y ← qy ← x → qy' → y'` through a new
vertex `x` gives a cycle through `x` and every vertex of the old cycle outside `g`. -/
lemma exists_detour {G : SimpleGraph V} {c : List V} (hc : IsCyc G c) {x : V} (hx : x ∉ c)
    {n : ℕ} {y y' : V} {g B : List V} (hrot : c.rotate n = y :: g ++ y' :: B)
    {Qy Qy' : List V} (hy : (x :: (Qy ++ [y])).Nodup ∧ (x :: (Qy ++ [y])).IsChain G.Adj)
    (hy' : (x :: (Qy' ++ [y'])).Nodup ∧ (x :: (Qy' ++ [y'])).IsChain G.Adj)
    (hQyc : ∀ v ∈ Qy, v ∉ c) (hQy'c : ∀ v ∈ Qy', v ∉ c) (hdisj : Qy.Disjoint Qy') :
    ∃ c', IsCyc G c' ∧ x ∈ c' ∧ ∀ v ∈ c, v ∉ g → v ∈ c' := by
  obtain ⟨hnd, -, hcl⟩ := hc
  have hrnd : (y :: g ++ y' :: B).Nodup := hrot ▸ List.nodup_rotate.2 hnd
  have hrcl : Closed G.Adj (y :: g ++ y' :: B) := hrot ▸ closed_rotate hcl n
  have hmemc : ∀ v, v ∈ y :: g ++ y' :: B ↔ v ∈ c := fun v => by rw [← hrot, List.mem_rotate]
  -- the kept arc `y' :: B ++ [y]`
  have hA1 : (y' :: B ++ [y]).IsChain G.Adj := by
    have h : (y :: g ++ y' :: B ++ [y]).IsChain G.Adj := hrcl
    have : y :: g ++ y' :: B ++ [y] = (y :: g) ++ (y' :: B ++ [y]) := by simp
    rw [this, List.isChain_append] at h
    exact h.2.1
  have hA1nd : (y' :: B ++ [y]).Nodup := by
    have : (y' :: B ++ [y]).Perm (y :: (y' :: B)) := List.perm_append_singleton _ _
    refine this.nodup_iff.2 (List.nodup_cons.2 ⟨fun h => ?_, ?_⟩)
    · exact (List.nodup_cons.1 hrnd).1 (List.mem_append_right _ h)
    · exact (List.nodup_append.1 (List.nodup_cons.1 hrnd).2).2.1
  have hA1c : ∀ v ∈ y' :: B ++ [y], v ∈ c := fun v hv => (hmemc v).1 (by
    simp only [List.mem_append, List.mem_cons, List.cons_append] at hv ⊢
    tauto)
  -- the detour
  have hA2 : (y :: (Qy.reverse ++ [x])).IsChain G.Adj := by
    have := reverse_isChain_adj hy.2
    simpa using this
  have hj1 := join_isChain (l₁ := y' :: B ++ [y]) (l₂ := y :: (Qy.reverse ++ [x]))
    (by simp) (List.cons_ne_nil _ _) (by simp) hA1 hA2
  have hj2 := join_isChain (l₁ := join (y' :: B ++ [y]) (y :: (Qy.reverse ++ [x])))
    (l₂ := x :: (Qy' ++ [y'])) (join_ne_nil (by simp)) (List.cons_ne_nil _ _)
    (by simp [join]) hj1 hy'.2
  refine ⟨(y' :: B ++ [y]) ++ (Qy.reverse ++ x :: Qy'), ⟨?_, ?_, ?_⟩, by simp, fun v hv hvg => ?_⟩
  · refine List.nodup_append.2 ⟨hA1nd, List.nodup_append.2 ⟨List.nodup_reverse.2 ?_, ?_, ?_⟩, ?_⟩
    · exact ((List.nodup_append.1 (List.nodup_cons.1 hy.1).2).1)
    · refine List.nodup_cons.2 ⟨fun h => ?_, (List.nodup_append.1 (List.nodup_cons.1 hy'.1).2).1⟩
      exact (List.nodup_cons.1 hy'.1).1 (List.mem_append_left _ h)
    · intro a ha b hb hab
      subst hab
      rcases List.mem_cons.1 hb with rfl | hb
      · exact (List.nodup_cons.1 hy.1).1 (List.mem_append_left _ (List.mem_reverse.1 ha))
      · exact hdisj (List.mem_reverse.1 ha) hb
    · intro a ha b hb hab
      subst hab
      have hac := hA1c a ha
      simp only [List.mem_append, List.mem_reverse, List.mem_cons] at hb
      rcases hb with hb | rfl | hb
      · exact hQyc a hb hac
      · exact hx hac
      · exact hQy'c a hb hac
  · simp only [List.length_append, List.length_cons, List.length_reverse]
    omega
  · show ((y' :: B ++ [y]) ++ (Qy.reverse ++ x :: Qy') ++ [y']).IsChain G.Adj
    convert hj2 using 1
    simp [join]
  · rw [← hmemc] at hv
    simp only [List.cons_append, List.mem_cons, List.mem_append] at hv
    simp only [List.cons_append, List.mem_cons, List.mem_append,
      List.mem_reverse]
    tauto

/-- A cycle as a list gives a Mathlib cycle walk through the same vertices. -/
lemma exists_isCycle_of_isCyc {G : SimpleGraph V} {c : List V} (hc : IsCyc G c) :
    ∃ (u : V) (w : G.Walk u u), w.IsCycle ∧ ∀ v ∈ c, v ∈ w.support := by
  obtain ⟨hnd, h3, hcl⟩ := hc
  obtain ⟨a, l, rfl⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_length_pos (by omega) :
    c ≠ [])
  have hch : (a :: l ++ [a]).IsChain G.Adj := hcl
  let w₀ := SimpleGraph.Walk.ofSupport (a :: l ++ [a]) (by simp) hch
  let w : G.Walk a a := w₀.copy (by simp) (by simp)
  have hsupp : w.support = a :: l ++ [a] := by
    exact (SimpleGraph.Walk.support_copy _ _ _).trans (SimpleGraph.Walk.support_ofSupport _ _)
  have hlen : w.length = l.length + 1 := by
    have := w.length_support
    rw [hsupp] at this
    simp at this
    omega
  have hnil : ¬ w.Nil := by
    rw [← SimpleGraph.Walk.length_eq_zero_iff]
    omega
  refine ⟨a, w, SimpleGraph.Walk.isCycle_iff_isPath_tail_and_le_length.2 ⟨?_, ?_⟩, fun v hv => ?_⟩
  · rw [SimpleGraph.Walk.isPath_def]
    have := SimpleGraph.Walk.cons_support_tail hnil
    rw [hsupp] at this
    simp only [List.cons_append, List.cons.injEq, true_and] at this
    rw [this]
    exact (List.perm_append_singleton a l).nodup_iff.2 hnd
  · simp at h3
    omega
  · rw [hsupp]
    exact List.mem_append_left _ hv

end GraphClassics.Menger

open GraphClassics.Menger in
/-- **Dirac (1960)**: in a `k`-connected graph with `k ≥ 2`, any `k` vertices lie on a common
cycle. Here `k`-connected means more than `k` vertices and no set of fewer than `k` vertices
separating two vertices outside it. -/
theorem GraphClassics.Menger.exists_isCycle_superset {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ} (hk : 2 ≤ k) (hn : k < Fintype.card V)
    (h : ∀ (s t : V) (S : Finset V), s ≠ t → s ∉ S → t ∉ S → Separates G {s} {t} S → k ≤ #S)
    (S : Finset V) (hS : #S ≤ k) :
    ∃ (u : V) (w : G.Walk u u), w.IsCycle ∧ ∀ v ∈ S, v ∈ w.support := by
  suffices key : ∀ m (S : Finset V), #S = m → #S ≤ k → ∃ c, IsCyc G c ∧ ∀ v ∈ S, v ∈ c by
    obtain ⟨c, hc, hSc⟩ := key _ S rfl hS
    obtain ⟨u, w, hw, hwc⟩ := exists_isCycle_of_isCyc hc
    exact ⟨u, w, hw, fun v hv => hwc v (hSc v hv)⟩
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro S hSm hSk
  rcases Nat.lt_or_ge m 3 with hm | hm
  · -- at most two vertices: two internally disjoint paths
    obtain ⟨U, hSU, hU⟩ := Finset.exists_superset_card_eq (n := 2) (s := S) (by omega) (by omega)
    obtain ⟨s, t, hst, rfl⟩ := Finset.card_eq_two.1 hU
    obtain ⟨PP, hPP, hpaths, hint⟩ := exists_internally_disjoint_of_connectivity G hn h hst
    obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.1 (by omega : 1 < #PP)
    obtain ⟨c, hc, hsc, htc⟩ := exists_isCyc_of_paths hst (hpaths p hp) (hpaths q hq) hpq
      (hint p hp q hq hpq)
    refine ⟨c, hc, fun v hv => ?_⟩
    rcases mem_insert.1 (hSU hv) with rfl | hv
    · exact hsc
    · rw [mem_singleton] at hv; exact hv ▸ htc
  -- a cycle through `S \ {x}`
  obtain ⟨x, hxS⟩ : S.Nonempty := card_pos.1 (by omega)
  have hS'card : #(S.erase x) = m - 1 := by rw [card_erase_of_mem hxS, hSm]
  obtain ⟨c, hc, hS'c⟩ := ih (m - 1) (by omega) (S.erase x) hS'card (by omega)
  by_cases hxc : x ∈ c
  · refine ⟨c, hc, fun v hv => ?_⟩
    by_cases hvx : v = x
    · exact hvx ▸ hxc
    · exact hS'c v (mem_erase.2 ⟨hvx, hv⟩)
  -- a fan from `x` to the cycle
  set Y := c.toFinset
  have hxY : x ∉ Y := fun h' => hxc (List.mem_toFinset.1 h')
  have hYcard : #Y = c.length := List.toFinset_card_of_nodup hc.1
  set r := min k #Y
  have hr : ∀ (s t : V) (S : Finset V), s ≠ t → s ∉ S → t ∉ S → Separates G {s} {t} S →
      r ≤ #S := fun s t S h1 h2 h3 h4 => (min_le_left _ _).trans (h s t S h1 h2 h3 h4)
  obtain ⟨PP, hPPcard, hPP, hPPint⟩ := exists_fan G hr hxY (min_le_right _ _)
  let last : List V → V := fun p => p.getLastD x
  have hlast : ∀ p ∈ PP, ∃ P, p = x :: (P ++ [last p]) ∧ last p ∈ c ∧ last p ∈ p := by
    intro p hp
    obtain ⟨⟨hnd, hch, hne, hpx, hpY⟩, -⟩ := hPP p hp
    have hl : last p = p.getLast hne := by
      simp [last, List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast hne]
    have hlY : last p ∈ Y := hl ▸ hpY
    have hxl : x ≠ last p := fun e => hxY (e ▸ hlY)
    obtain ⟨P, hP⟩ := exists_interior hxl
      ⟨hnd, hch, hne, hpx, by rw [← hl]; exact mem_singleton_self _⟩
    exact ⟨P, hP, List.mem_toFinset.1 hlY, hl ▸ List.getLast_mem hne⟩
  have hinj : Set.InjOn last PP := by
    intro p hp p' hp' e
    by_contra hne
    obtain ⟨-, -, hPc, hPm⟩ := hlast p hp
    obtain ⟨-, -, -, hP'm⟩ := hlast p' hp'
    have := hPPint p hp p' hp' hne (last p) hPm (e ▸ hP'm)
    exact hxc (this ▸ hPc)
  set E := PP.image last
  have hEcard : #E = r := by rw [card_image_of_injOn hinj, hPPcard]
  have hEc : ∀ e ∈ E, e ∈ c := fun e he => by
    obtain ⟨p, hp, rfl⟩ := mem_image.1 he
    obtain ⟨-, -, h, -⟩ := hlast p hp
    exact h
  have hE2 : 2 ≤ #E := by
    rw [hEcard]
    have := hc.2.1
    omega
  have hcount : #((S.erase x).filter (· ∉ E)) < #E := by
    rcases le_or_gt k #Y with hkY | hkY
    · have h1 : r = k := min_eq_left hkY
      have := card_le_card (filter_subset (· ∉ E) (S.erase x))
      omega
    · have h1 : r = #Y := min_eq_right hkY.le
      have hEY : E = Y := eq_of_subset_of_card_le (fun e he => List.mem_toFinset.2 (hEc e he))
        (by omega)
      have : (S.erase x).filter (· ∉ E) = ∅ := by
        refine filter_eq_empty_iff.2 fun v hv => ?_
        rw [hEY, not_not]
        exact List.mem_toFinset.2 (hS'c v hv)
      rw [this, card_empty]
      omega
  obtain ⟨n, y, g, y', B, hrot, hyE, hy'E, hgS⟩ :=
    exists_rotate_gap hc.1 E (S.erase x) hEc hE2 hcount
  obtain ⟨p, hp, rfl⟩ := mem_image.1 hyE
  obtain ⟨p', hp', hpy'⟩ := mem_image.1 hy'E
  obtain ⟨Q, hQ, -⟩ := hlast p hp
  obtain ⟨Q', hQ', -⟩ := hlast p' hp'
  rw [hpy'] at hQ'
  have hyy' : last p ≠ y' := by
    intro e
    have hrnd : (c.rotate n).Nodup := List.nodup_rotate.2 hc.1
    rw [hrot, e] at hrnd
    simp at hrnd
  have hpp' : p ≠ p' := fun e => hyy' (by rw [e, hpy'])
  -- the detour avoids the cycle except at its ends
  have hoff : ∀ (q : List V) (hq : q ∈ PP) (Q : List V) (z : V), q = x :: (Q ++ [z]) →
      ∀ v ∈ Q, v ∉ c := by
    intro q hq Q z hqQ v hv hvc
    obtain ⟨⟨hnd, -⟩, honly⟩ := hPP q hq
    have := honly v (by rw [hqQ]; simp [hv]) (List.mem_toFinset.2 hvc)
    rw [hqQ] at this hnd
    simp only [List.getLast?_cons, List.getLast?_append, Option.some_or, Option.getD_some,
      Option.some.injEq] at this
    rw [← this] at hv
    exact List.disjoint_of_nodup_append (List.nodup_cons.1 hnd).2 hv (List.mem_singleton_self _)
  have hpQ := hPP p hp
  have hp'Q := hPP p' hp'
  rw [hQ] at hpQ
  rw [hQ'] at hp'Q
  obtain ⟨c', hc', hxc', hcc'⟩ := exists_detour hc hxc hrot
    ⟨hpQ.1.1, hpQ.1.2.1⟩ ⟨hp'Q.1.1, hp'Q.1.2.1⟩ (hoff p hp Q _ hQ) (hoff p' hp' Q' _ hQ')
    (fun v hv hv' => by
      have := hPPint p hp p' hp' hpp' v (by rw [hQ]; simp [hv]) (by rw [hQ']; simp [hv'])
      rw [this] at hv
      exact (List.nodup_cons.1 hpQ.1.1).1 (List.mem_append_left _ hv))
  refine ⟨c', hc', fun v hv => ?_⟩
  by_cases hvx : v = x
  · exact hvx ▸ hxc'
  · have hvS' : v ∈ S.erase x := mem_erase.2 ⟨hvx, hv⟩
    exact hcc' v (hS'c v hvS') fun hvg => hgS v hvg hvS'

