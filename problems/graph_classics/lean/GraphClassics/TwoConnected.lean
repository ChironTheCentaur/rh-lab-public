import GraphClassics.KCycle

/-!
# Whitney's characterization of 2-connected graphs

A graph on at least 3 vertices is 2-connected (no vertex separates two others) if and only if any
two distinct vertices lie on a common cycle (Whitney 1932):
`SimpleGraph.twoConnected_iff_forall_exists_isCycle`. Connectivity is stated with `Separates` as
in `GraphClassics.Menger.exists_internally_disjoint_of_connectivity`.

## Proof

One direction is Dirac's theorem for `k = 2` (`GraphClassics.Menger.exists_isCycle_superset`).
Conversely, a cycle through `s` and `t` splits into two `s`–`t` paths with disjoint interiors, and
a single vertex can lie on only one of them.
-/

set_option linter.unusedSectionVars false

open Finset

namespace GraphClassics.Menger

variable {V : Type*} [DecidableEq V]

/-- A Mathlib cycle walk gives a cycle list with the same vertices. -/
lemma exists_closed_of_isCycle {G : SimpleGraph V} {a : V} {w : G.Walk a a} (hw : w.IsCycle) :
    ∃ c : List V, c.Nodup ∧ Closed G.Adj c ∧ ∀ v ∈ w.support, v ∈ c := by
  set L := w.support.tail with hL
  have hsupp0 : w.support = a :: L := w.cons_tail_support.symm
  have hlen := w.length_support
  have h3 := hw.three_le_length
  have hLne : L ≠ [] := by
    intro h'
    rw [hsupp0, h'] at hlen
    simp only [List.length_cons, List.length_nil] at hlen
    omega
  have hlast? : (a :: L).getLast? = some a := by
    rw [← hsupp0, List.getLast?_eq_some_getLast (by simp), SimpleGraph.Walk.getLast_support]
  have hlast : L.getLast hLne = a := by
    rw [List.getLast?_cons, List.getLast?_eq_some_getLast hLne] at hlast?
    simpa using hlast?
  set l := L.dropLast with hl
  have htail : L = l ++ [a] := by
    rw [hl, ← hlast, List.dropLast_append_getLast]
  have hsupp : w.support = a :: (l ++ [a]) := by rw [hsupp0, ← htail]
  refine ⟨a :: l, ?_, ?_, fun v hv => ?_⟩
  · have := hw.support_nodup
    rw [hsupp, List.tail_cons] at this
    exact (List.perm_append_singleton a l).nodup_iff.1 this
  · show (a :: l ++ [a]).IsChain G.Adj
    have := w.isChain_adj_support
    rw [hsupp] at this
    simpa using this
  · rw [hsupp] at hv
    simp only [List.mem_cons, List.mem_append] at hv ⊢
    tauto

/-- Two vertices of a cycle list are joined by two paths whose interiors are disjoint. -/
lemma exists_two_paths {G : SimpleGraph V} {c : List V} (hnd : c.Nodup) (hcl : Closed G.Adj c)
    {s t : V} (hst : s ≠ t) (hs : s ∈ c) (ht : t ∈ c) :
    ∃ P Q : List V, IsABPath G {s} {t} (s :: (P ++ [t])) ∧
      IsABPath G {s} {t} (s :: (Q.reverse ++ [t])) ∧ P.Disjoint Q := by
  obtain ⟨A, B, rfl⟩ := List.append_of_mem hs
  have hrot : (A ++ s :: B).rotate A.length = s :: (B ++ A) := by
    rw [List.rotate_append_length_eq]; simp
  have hrnd : (s :: (B ++ A)).Nodup := hrot ▸ List.nodup_rotate.2 hnd
  have hrcl : Closed G.Adj (s :: (B ++ A)) := hrot ▸ closed_rotate hcl _
  have htR : t ∈ B ++ A := by
    have : t ∈ s :: (B ++ A) := by rw [← hrot, List.mem_rotate]; exact ht
    rcases List.mem_cons.1 this with e | h'
    · exact absurd e.symm hst
    · exact h'
  obtain ⟨P, Q, hPQ⟩ := List.append_of_mem htR
  rw [hPQ] at hrnd hrcl
  have hch : (s :: P ++ t :: Q ++ [s]).IsChain G.Adj := by simpa [Closed] using hrcl
  have hsplit : s :: P ++ t :: Q ++ [s] = (s :: P ++ [t]) ++ (Q ++ [s]) := by simp
  rw [hsplit, List.isChain_append] at hch
  obtain ⟨h1, h2, h3⟩ := hch
  have hlt : t ∈ (s :: P ++ [t]).getLast? := by rw [List.getLast?_concat]; rfl
  have h2' : (t :: (Q ++ [s])).IsChain G.Adj := by
    rcases Q with _ | ⟨q, Q⟩
    · refine List.IsChain.cons_cons (h3 t hlt s (by simp)) (List.isChain_singleton _)
    · exact List.IsChain.cons_cons (h3 t hlt q (by simp)) h2
  have hsP : s ∉ P ++ t :: Q := (List.nodup_cons.1 hrnd).1
  have hPQnd : (P ++ t :: Q).Nodup := (List.nodup_cons.1 hrnd).2
  have hPnd : P.Nodup := (List.nodup_append.1 hPQnd).1
  have hQnd : Q.Nodup := (List.nodup_cons.1 (List.nodup_append.1 hPQnd).2.1).2
  have htP : t ∉ P := fun h' => List.disjoint_of_nodup_append hPQnd h' List.mem_cons_self
  have htQ : t ∉ Q := (List.nodup_cons.1 (List.nodup_append.1 hPQnd).2.1).1
  have hdisj : P.Disjoint Q := fun v hv hv' =>
    List.disjoint_of_nodup_append hPQnd hv (List.mem_cons_of_mem _ hv')
  refine ⟨P, Q, ⟨?_, ?_, List.cons_ne_nil _ _, by simp, by simp⟩,
    ⟨?_, ?_, List.cons_ne_nil _ _, by simp, by simp⟩, hdisj⟩
  · refine List.nodup_cons.2 ⟨fun h' => ?_, List.nodup_append.2 ⟨hPnd, List.nodup_singleton _,
      fun a ha b hb e => htP (by rw [List.mem_singleton] at hb; rw [e, hb] at ha; exact ha)⟩⟩
    rcases List.mem_append.1 h' with h' | h'
    · exact hsP (List.mem_append_left _ h')
    · rw [List.mem_singleton] at h'; exact hst h'
  · simpa using h1
  · refine List.nodup_cons.2 ⟨fun h' => ?_, List.nodup_append.2 ⟨List.nodup_reverse.2 hQnd,
      List.nodup_singleton _, fun a ha b hb e => htQ (by
        rw [List.mem_singleton] at hb; rw [e, hb, List.mem_reverse] at ha; exact ha)⟩⟩
    rcases List.mem_append.1 h' with h' | h'
    · exact hsP (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_reverse.1 h')))
    · rw [List.mem_singleton] at h'; exact hst h'
  · have := reverse_isChain_adj h2'
    simpa using this

end GraphClassics.Menger

open GraphClassics.Menger in
/-- **Whitney (1932)**: a graph on at least 3 vertices is 2-connected (no single vertex separates
two others) if and only if any two distinct vertices lie on a common cycle. -/
theorem SimpleGraph.twoConnected_iff_forall_exists_isCycle {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hn : 2 < Fintype.card V) :
    (∀ (s t : V) (S : Finset V), s ≠ t → s ∉ S → t ∉ S → Separates G {s} {t} S → 2 ≤ #S) ↔
      ∀ u v, u ≠ v → ∃ (a : V) (w : G.Walk a a), w.IsCycle ∧ u ∈ w.support ∧ v ∈ w.support := by
  constructor
  · intro h u v _
    obtain ⟨a, w, hw, hS⟩ := exists_isCycle_superset G le_rfl hn h {u, v} (card_le_two)
    exact ⟨a, w, hw, hS u (by simp), hS v (by simp)⟩
  · intro h s t S hst hs ht hS
    by_contra hlt
    push Not at hlt
    obtain ⟨a, w, hw, hsw, htw⟩ := h s t hst
    obtain ⟨c, hnd, hcl, hc⟩ := exists_closed_of_isCycle hw
    obtain ⟨P, Q, hP, hQ, hdisj⟩ := exists_two_paths hnd hcl hst (hc s hsw) (hc t htw)
    obtain ⟨x, hxP, hxS⟩ := hS _ hP
    obtain ⟨y, hyQ, hyS⟩ := hS _ hQ
    have hxy : x = y := card_le_one.1 (by omega) x hxS y hyS
    subst hxy
    have hx : ∀ L : List V, x ∈ s :: (L ++ [t]) → x ∈ L := fun L hL => by
      simp only [List.mem_cons, List.mem_append] at hL
      rcases hL with rfl | hL | rfl | hL
      · exact absurd hxS hs
      · exact hL
      · exact absurd hxS ht
      · exact absurd hL List.not_mem_nil
    exact hdisj (hx P hxP) (List.mem_reverse.1 (hx _ hyQ))
