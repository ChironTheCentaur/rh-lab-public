import GraphClassics.MengerST
import GraphClassics.EdgeMenger
import GraphClassics.KCycle

/-!
# Whitney's inequality κ ≤ λ

A `k`-connected graph (more than `k` vertices, and no set of fewer than `k` vertices separates two
vertices outside it) is `k`-edge-connected in Mathlib's sense (Whitney 1932):
`SimpleGraph.isEdgeConnected_of_connectivity`.

## Proof

Any two distinct vertices `u, v` are joined by `k` paths sharing only `u` and `v`
(`GraphClassics.Menger.exists_internally_disjoint_of_connectivity`). Two of them cannot share an
edge: its ends would both be `u` or `v`, and an `u`–`v` path through the edge `uv` is just that
edge. So a set of fewer than `k` edges misses one of the paths entirely.
-/

set_option linter.unusedSectionVars false

open Finset

namespace GraphClassics.Menger

variable {V : Type*} [DecidableEq V]

/-- A list that is not an `R`-chain has two consecutive entries not related by `R`. -/
lemma exists_consec_of_not_isChain {R : V → V → Prop} :
    ∀ {l : List V}, ¬ l.IsChain R → ∃ l₁ a b l₂, l = l₁ ++ a :: b :: l₂ ∧ ¬ R a b
  | [], h => absurd List.isChain_nil h
  | [a], h => absurd (List.isChain_singleton a) h
  | a :: b :: l, h => by
    rw [List.isChain_cons_cons] at h
    by_cases hab : R a b
    · obtain ⟨l₁, c, d, l₂, he, hcd⟩ := exists_consec_of_not_isChain (l := b :: l)
        (fun h' => h ⟨hab, h'⟩)
      exact ⟨a :: l₁, c, d, l₂, by simp [he], hcd⟩
    · exact ⟨[], a, b, l, rfl, hab⟩

/-- An `s`–`t` path in which `s` and `t` are consecutive is the edge `s t`. -/
lemma eq_pair_of_consec {G : SimpleGraph V} {s t : V} (hst : s ≠ t) {p : List V}
    (hp : IsABPath G {s} {t} p) {l₁ l₂ : List V} {a b : V} (he : p = l₁ ++ a :: b :: l₂)
    (hab : (a = s ∧ b = t) ∨ (a = t ∧ b = s)) : p = [s, t] := by
  obtain ⟨P, rfl⟩ := exists_interior hst hp
  have hnd := hp.1
  have hsP : s ∉ P ++ [t] := (List.nodup_cons.1 hnd).1
  rcases l₁ with _ | ⟨c, l₁⟩
  · simp only [List.nil_append, List.cons.injEq] at he
    obtain ⟨hsa, he⟩ := he
    rcases hab with ⟨-, hbt⟩ | ⟨hat, -⟩
    · rcases P with _ | ⟨x, P⟩
      · rfl
      · simp only [List.cons_append, List.cons.injEq] at he
        have htP : t ∈ x :: P := by rw [he.1, hbt]; exact List.mem_cons_self
        exact absurd (List.disjoint_of_nodup_append (List.nodup_cons.1 hnd).2 htP
          (List.mem_singleton_self _)) not_false
    · exact absurd (hsa.trans hat) hst
  · simp only [List.cons_append, List.cons.injEq] at he
    have ha : a ∈ P ++ [t] := by rw [he.2]; simp
    have hb : b ∈ P ++ [t] := by rw [he.2]; simp
    rcases hab with ⟨rfl, -⟩ | ⟨-, rfl⟩
    · exact absurd ha hsP
    · exact absurd hb hsP

end GraphClassics.Menger

open GraphClassics.Menger in
/-- **Whitney's inequality κ ≤ λ** (1932): a graph with more than `k` vertices in which no set of
fewer than `k` vertices separates two vertices outside it is `k`-edge-connected
(Mathlib's `IsEdgeConnected`). -/
theorem SimpleGraph.isEdgeConnected_of_connectivity {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ} (hn : k < Fintype.card V)
    (h : ∀ (s t : V) (S : Finset V), s ≠ t → s ∉ S → t ∉ S → Separates G {s} {t} S → k ≤ #S) :
    G.IsEdgeConnected k := by
  intro u v F hF
  by_cases huv : u = v
  · exact huv ▸ SimpleGraph.Reachable.refl _
  obtain ⟨PP, hPP, hpaths, hint⟩ := exists_internally_disjoint_of_connectivity G hn h huv
  -- some path has no edge in `F`
  suffices ∃ p ∈ PP, p.IsChain fun a b => s(a, b) ∉ F by
    obtain ⟨p, hp, hpF⟩ := this
    obtain ⟨-, hch, hne, hpu, hpv⟩ := hpaths p hp
    have hch' : p.IsChain (G.deleteEdges F).Adj :=
      (GraphClassics.EdgeMenger.isChain_and hch hpF).imp fun a b h' =>
        SimpleGraph.deleteEdges_adj.2 h'
    rw [mem_singleton] at hpu hpv
    rw [← hpu, ← hpv]
    exact (SimpleGraph.Walk.ofSupport p hne hch').reachable
  by_contra hno
  push Not at hno
  have : Nonempty V := ⟨u⟩
  choose! l₁ a b l₂ he hab using fun p (hp : p ∈ PP) => exists_consec_of_not_isChain (hno p hp)
  -- the two ends of the chosen edge of a path
  have key : ∀ (q m₁ m₂ : List V) (x y : V), q = m₁ ++ x :: y :: m₂ → x ∈ q ∧ y ∈ q := by
    rintro q m₁ m₂ x y rfl
    simp
  have hmem : ∀ p ∈ PP, a p ∈ p ∧ b p ∈ p := fun p hp => key _ _ _ _ _ (he p hp)
  have hne : ∀ p ∈ PP, a p ≠ b p := fun p hp e => by
    have hnd := (hpaths p hp).1
    rw [he p hp] at hnd
    have := (List.nodup_cons.1 (List.nodup_append.1 hnd).2.1).1
    exact this (e ▸ List.mem_cons_self)
  have huvp : ∀ p ∈ PP, ∀ p', a p ∈ p' → b p ∈ p' → p' ∈ PP → p ≠ p' →
      (a p = u ∧ b p = v) ∨ (a p = v ∧ b p = u) := by
    intro p hp p' hap hbp hp' hpp'
    rcases hint p hp _ hp' hpp' (a p) (hmem p hp).1 hap with ha | ha <;>
      rcases hint p hp _ hp' hpp' (b p) (hmem p hp).2 hbp with hb | hb
    · exact absurd (ha.trans hb.symm) (hne p hp)
    · exact Or.inl ⟨ha, hb⟩
    · exact Or.inr ⟨ha, hb⟩
    · exact absurd (ha.trans hb.symm) (hne p hp)
  have hinj : Set.InjOn (fun p => s(a p, b p)) PP := by
    intro p hp p' hp' e
    by_contra hpp'
    simp only [Sym2.eq_iff] at e
    have hin : a p ∈ p' ∧ b p ∈ p' := by
      rcases e with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · exact ⟨e1 ▸ (hmem p' hp').1, e2 ▸ (hmem p' hp').2⟩
      · exact ⟨e1 ▸ (hmem p' hp').2, e2 ▸ (hmem p' hp').1⟩
    have h1 := huvp p hp p' hin.1 hin.2 hp' hpp'
    have h1' : (a p' = u ∧ b p' = v) ∨ (a p' = v ∧ b p' = u) := by
      rcases e with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [← e1, ← e2] <;> tauto
    exact hpp' ((eq_pair_of_consec huv (hpaths p hp) (he p hp) h1).trans
      (eq_pair_of_consec huv (hpaths p' hp') (he p' hp') h1').symm)
  have hfin : F.Finite := Set.toFinite F
  have hcard := card_le_card_of_injOn (fun p => s(a p, b p)) (t := hfin.toFinset)
    (fun p hp => by
      have := hab p hp
      simpa using this) hinj
  rw [hfin.encard_eq_coe_toFinset_card] at hF
  have : #hfin.toFinset < k := by exact_mod_cast hF
  omega
