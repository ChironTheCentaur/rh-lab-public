import GraphClassics.Menger

/-!
# Menger's theorem for two vertices

If `s ≠ t` are non-adjacent vertices of a finite graph and every set of vertices other than `s`
and `t` meeting all `s`–`t` paths has at least `k` vertices, then there are `k` `s`–`t` paths any
two of which share only `s` and `t` (Menger 1927): `GraphClassics.Menger.exists_internally_disjoint`.

## Proof

Isolate `s` and `t` and apply the `A`–`B` form (`GraphClassics.Menger.exists_disjoint_paths`) with
`A = N(s)`, `B = N(t)`: the inner part of an `s`–`t` path is an `A`–`B` path avoiding `s` and `t`,
so every `A`–`B` separator, less `s` and `t`, separates `s` from `t`. Each of the resulting `k`
disjoint `A`–`B` paths `p` gives the `s`–`t` path `s :: p ++ [t]`.
-/

set_option linter.unusedSectionVars false

open Finset

namespace GraphClassics.Menger

variable {V : Type*} [DecidableEq V]

/-- `G` with the vertices `s` and `t` isolated. -/
def isolate (G : SimpleGraph V) (s t : V) : SimpleGraph V where
  Adj a b := G.Adj a b ∧ a ≠ s ∧ a ≠ t ∧ b ≠ s ∧ b ≠ t
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2.2.1, h.2.2.2.2, h.2.1, h.2.2.1⟩⟩
  loopless := ⟨fun _ h => G.irrefl h.1⟩

/-- Every vertex of an `A`–`B` path of `isolate G s t` with `A ⊆ N(s)`, `B ⊆ N(t)` is neither `s`
nor `t`. -/
lemma ne_of_isABPath_isolate {G : SimpleGraph V} {s t : V} {A B : Finset V}
    (hA : ∀ a ∈ A, G.Adj s a) (hB : ∀ b ∈ B, G.Adj t b) {p : List V}
    (hp : IsABPath (isolate G s t) A B p) : ∀ v ∈ p, v ≠ s ∧ v ≠ t := by
  obtain ⟨-, hch, hne, hpA, hpB⟩ := hp
  obtain ⟨a, l, rfl⟩ := List.exists_cons_of_ne_nil hne
  intro v hv
  rcases l with _ | ⟨b, l⟩
  · rw [List.mem_singleton] at hv
    subst v
    have h1 : G.Adj s a := hA _ hpA
    have h2 : G.Adj t a := hB _ hpB
    exact ⟨fun e => G.irrefl (by rwa [e] at h1), fun e => G.irrefl (by rwa [e] at h2)⟩
  · rcases List.mem_cons.1 hv with rfl | hv
    · have := (List.isChain_cons_cons.1 hch).1
      exact ⟨this.2.1, this.2.2.1⟩
    · have key : ∀ (a : V) (l : List V), (a :: l).IsChain (isolate G s t).Adj → l ≠ [] →
          ∀ v ∈ l, v ≠ s ∧ v ≠ t := by
        intro a l hl hlne v hv
        induction l generalizing a with
        | nil => exact absurd rfl hlne
        | cons b l ih =>
          rw [List.isChain_cons_cons] at hl
          rcases List.mem_cons.1 hv with rfl | hv
          · exact ⟨hl.1.2.2.2.1, hl.1.2.2.2.2⟩
          · exact ih b hl.2 (List.ne_nil_of_mem hv) hv
      exact key a _ hch (List.cons_ne_nil _ _) v hv

end GraphClassics.Menger

open GraphClassics.Menger in
/-- **Menger's theorem** (1927), two-vertex form: if `s ≠ t` are non-adjacent and every vertex set
avoiding `s` and `t` that meets all `s`–`t` paths has at least `k` vertices, there are `k` `s`–`t`
paths, any two sharing only `s` and `t`. -/
theorem GraphClassics.Menger.exists_internally_disjoint {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {s t : V} (hst : s ≠ t) (hadj : ¬ G.Adj s t) (k : ℕ)
    (h : ∀ S : Finset V, s ∉ S → t ∉ S → Separates G {s} {t} S → k ≤ #S) :
    ∃ PP : Finset (List V), #PP = k ∧ (∀ p ∈ PP, IsABPath G {s} {t} p) ∧
      ∀ p ∈ PP, ∀ p' ∈ PP, p ≠ p' → ∀ v ∈ p, v ∈ p' → v = s ∨ v = t := by
  set A := G.neighborFinset s
  set B := G.neighborFinset t
  have hA : ∀ a ∈ A, G.Adj s a := fun a ha => (G.mem_neighborFinset _ _).1 ha
  have hB : ∀ b ∈ B, G.Adj t b := fun b hb => (G.mem_neighborFinset _ _).1 hb
  -- every `A`–`B` separator of the isolated graph is large
  have hsep : ∀ X, Separates (isolate G s t) A B X → k ≤ #X := by
    intro X hX
    refine (h ((X.erase s).erase t) (fun h' => (mem_erase.1 (mem_erase.1 h').2).1 rfl)
      (fun h' => (mem_erase.1 h').1 rfl) ?_).trans
      ((card_le_card (erase_subset _ _)).trans (card_le_card (erase_subset _ _)))
    -- an `s`–`t` path has an inner part that is an `A`–`B` path
    rintro p ⟨hnd, hch, hne, hps, hpt⟩
    obtain ⟨a, l, rfl⟩ := List.exists_cons_of_ne_nil hne
    rw [List.head_cons, mem_singleton] at hps
    subst a
    -- `l = inner ++ [t]` with `inner` nonempty
    have hlne : l ≠ [] := by
      rintro rfl
      simp only [List.getLast_singleton, mem_singleton] at hpt
      exact hst hpt
    obtain ⟨inner, hl⟩ : ∃ inner, l = inner ++ [t] := by
      refine ⟨l.dropLast, ?_⟩
      have := List.dropLast_append_getLast hlne
      rw [List.getLast_cons hlne, mem_singleton] at hpt
      rw [← hpt]
      exact this.symm
    subst hl
    have hinne : inner ≠ [] := by
      rintro rfl
      exact hadj (List.isChain_pair.1 (by simpa using hch))
    have hnd' : (s :: inner ++ [t]).Nodup := by simpa using hnd
    have hs_in : s ∉ inner := fun hm => (List.nodup_cons.1 hnd').1 (List.mem_append_left _ hm)
    have ht_in : t ∉ inner := fun hm =>
      List.disjoint_of_nodup_append (List.nodup_cons.1 hnd').2 hm (List.mem_singleton_self _)
    have hch' : (s :: inner ++ [t]).IsChain G.Adj := by simpa using hch
    have hinch : inner.IsChain G.Adj := by
      have := (List.isChain_append.1 hch').1
      exact this.tail
    have hpath : IsABPath (isolate G s t) A B inner := by
      refine ⟨(List.nodup_append.1 (List.nodup_cons.1 hnd').2).1,
        chain_imp_mem hinch fun a ha b hb hab =>
          ⟨hab, fun e => hs_in (e ▸ ha), fun e => ht_in (e ▸ ha), fun e => hs_in (e ▸ hb),
            fun e => ht_in (e ▸ hb)⟩, hinne, ?_, ?_⟩
      · obtain ⟨b, l', rfl⟩ := List.exists_cons_of_ne_nil hinne
        exact (G.mem_neighborFinset _ _).2 (List.isChain_cons_cons.1 hch').1
      · have := (List.isChain_append.1 hch').2.2 (inner.getLast hinne)
          (by rw [List.getLast?_cons, List.getLast?_eq_some_getLast hinne]; simp) t (by simp)
        exact (G.mem_neighborFinset _ _).2 this.symm
    obtain ⟨v, hv, hvX⟩ := hX inner hpath
    exact ⟨v, by simp [hv], mem_erase.2 ⟨fun e => ht_in (e ▸ hv),
      mem_erase.2 ⟨fun e => hs_in (e ▸ hv), hvX⟩⟩⟩
  obtain ⟨PP, hcard, hPP, hd⟩ := exists_disjoint_paths (isolate G s t) A B k hsep
  have hst' : ∀ p ∈ PP, ∀ v ∈ p, v ≠ s ∧ v ≠ t := fun p hp =>
    ne_of_isABPath_isolate hA hB (hPP p hp)
  let f : List V → List V := fun p => s :: p ++ [t]
  have hinj : Set.InjOn f PP := fun p _ p' _ e => by
    simp only [f, List.cons_append, List.cons.injEq, List.append_cancel_right_eq, true_and] at e
    exact e
  refine ⟨PP.image f, by rw [card_image_of_injOn hinj, hcard], fun q hq => ?_,
    fun q hq q' hq' hqq' v hv hv' => ?_⟩
  · obtain ⟨p, hp, rfl⟩ := mem_image.1 hq
    obtain ⟨hnd, hch, hne, hpA, hpB⟩ := hPP p hp
    obtain ⟨a, l, rfl⟩ := List.exists_cons_of_ne_nil hne
    refine isABPath_of ?_ ?_ ⟨s, mem_singleton_self _, rfl⟩ ⟨t, mem_singleton_self _, by
      show ((s :: a :: l) ++ [t]).getLast? = some t
      exact List.getLast?_concat⟩
    · show (s :: (a :: l ++ [t])).Nodup
      refine List.nodup_cons.2 ⟨fun hm => ?_, List.nodup_append.2 ⟨hnd, List.nodup_singleton t,
        fun x hx y hy hxy => ?_⟩⟩
      · rcases List.mem_append.1 hm with hm | hm
        · exact (hst' _ hp s hm).1 rfl
        · exact hst (List.mem_singleton.1 hm)
      · rw [List.mem_singleton] at hy
        exact (hst' _ hp x hx).2 (hxy.trans hy)
    · show (s :: a :: (l ++ [t])).IsChain G.Adj
      rw [List.isChain_cons_cons]
      refine ⟨(G.mem_neighborFinset _ _).1 hpA, ?_⟩
      show ((a :: l) ++ [t]).IsChain G.Adj
      rw [List.isChain_append]
      refine ⟨hch.imp fun _ _ h => h.1, List.isChain_singleton t, fun x hx y hy => ?_⟩
      rw [List.getLast?_eq_some_getLast hne, Option.mem_def, Option.some.injEq] at hx
      simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
      rw [← hx, ← hy]
      exact ((G.mem_neighborFinset _ _).1 hpB).symm
  · obtain ⟨p, hp, rfl⟩ := mem_image.1 hq
    obtain ⟨p', hp', rfl⟩ := mem_image.1 hq'
    have hpp' : p ≠ p' := fun e => hqq' (e ▸ rfl)
    simp only [f, List.cons_append, List.mem_cons, List.mem_append, List.mem_nil_iff, or_false]
      at hv hv'
    rcases hv with rfl | hv | rfl
    · exact Or.inl rfl
    · rcases hv' with rfl | hv' | rfl
      · exact Or.inl rfl
      · exact absurd hv' (hd p hp p' hp' hpp' hv)
      · exact Or.inr rfl
    · exact Or.inr rfl

open GraphClassics.Menger in
/-- **Whitney (1932)**, the global form of Menger's theorem: if `G` has more than `k` vertices and
no set of fewer than `k` vertices separates two vertices outside it, then any two distinct vertices
are joined by `k` paths, any two sharing only their ends. -/
theorem GraphClassics.Menger.exists_internally_disjoint_of_connectivity {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ} (hn : k < Fintype.card V)
    (h : ∀ (s t : V) (S : Finset V), s ≠ t → s ∉ S → t ∉ S → Separates G {s} {t} S → k ≤ #S)
    {s t : V} (hst : s ≠ t) :
    ∃ PP : Finset (List V), #PP = k ∧ (∀ p ∈ PP, IsABPath G {s} {t} p) ∧
      ∀ p ∈ PP, ∀ p' ∈ PP, p ≠ p' → ∀ v ∈ p, v ∈ p' → v = s ∨ v = t := by
  classical
  by_cases hadj : ¬ G.Adj s t
  · exact exists_internally_disjoint G hst hadj k fun S hs ht hS => h s t S hst hs ht hS
  push Not at hadj
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact ⟨∅, rfl, by simp, by simp⟩
  -- in `G - st`, separating `s` from `t` takes at least `k - 1` vertices
  let G' := delEdge G s t
  have hG'G : ∀ a b, G'.Adj a b → G.Adj a b := fun a b h => h.1
  have hst' : ¬ G'.Adj s t := fun h' => h'.2.1 ⟨rfl, rfl⟩
  have hsep : ∀ S : Finset V, s ∉ S → t ∉ S → Separates G' {s} {t} S → k - 1 ≤ #S := by
    intro S hs ht hS
    by_contra hlt
    push Not at hlt
    -- a vertex `w` outside `S ∪ {s, t}`
    have hcard : #(insert s (insert t S)) < #(univ : Finset V) := by
      rw [card_univ]
      have := card_insert_le s (insert t S)
      have := card_insert_le t S
      omega
    obtain ⟨w, -, hw⟩ := exists_mem_notMem_of_card_lt_card hcard
    simp only [mem_insert, not_or] at hw
    obtain ⟨hws, hwt, hwS⟩ := hw
    -- `w` reaches `s` avoiding `S ∪ {t}`, and `t` avoiding `S ∪ {s}`
    have hfree : ∀ (a b : V), a ≠ w → a ∉ S → b ≠ w → b ∉ S → b ≠ a →
        ∃ p, IsABPath G {w} {a} p ∧ ∀ v ∈ p, v ∉ insert b S := by
      intro a b haw haS hbw hbS hba
      by_contra hno
      push Not at hno
      have := h w a (insert b S) (Ne.symm haw) (by simp [hwS, Ne.symm hbw])
        (by simp [haS, Ne.symm hba]) hno
      have := card_insert_le b S
      omega
    obtain ⟨p₁, hp₁, hp₁S⟩ := hfree s t (Ne.symm hws) hs (Ne.symm hwt) ht (Ne.symm hst)
    obtain ⟨p₂, hp₂, hp₂S⟩ := hfree t s (Ne.symm hwt) ht (Ne.symm hws) hs hst
    -- both avoid the edge `st`, so they join into an `s`–`t` walk of `G - st` avoiding `S`
    have hc : ∀ (p : List V) (b : V), p.IsChain G.Adj → (∀ v ∈ p, v ∉ insert b S) →
        (b = s ∨ b = t) → p.IsChain G'.Adj := fun p b hp hpS hb =>
      chain_imp_mem hp fun x hx y hy hxy => ⟨hxy, fun e => ?_, fun e => ?_⟩
    rotate_left
    · rcases hb with rfl | rfl
      · exact hpS x hx (e.1 ▸ mem_insert_self _ _)
      · exact hpS y hy (e.2 ▸ mem_insert_self _ _)
    · rcases hb with rfl | rfl
      · exact hpS y hy (e.2 ▸ mem_insert_self _ _)
      · exact hpS x hx (e.1 ▸ mem_insert_self _ _)
    obtain ⟨-, hch₁, hne₁, hw₁, hs₁⟩ := hp₁
    obtain ⟨-, hch₂, hne₂, hw₂, ht₂⟩ := hp₂
    rw [mem_singleton] at hw₁ hs₁ hw₂ ht₂
    have hne₁' : p₁.reverse ≠ [] := by simpa using hne₁
    have heq : p₁.reverse.getLast hne₁' = p₂.head hne₂ := by
      rw [List.getLast_reverse, hw₁, hw₂]
    have hwalk : IsABWalk G' {s} {t} (join p₁.reverse p₂) := by
      refine ⟨join_isChain hne₁' hne₂ heq (reverse_isChain_adj (hc p₁ t hch₁ hp₁S (Or.inr rfl)))
        (hc p₂ s hch₂ hp₂S (Or.inl rfl)), join_ne_nil hne₁', ?_, ?_⟩
      · rw [head_join hne₁', List.head_reverse, hs₁]; exact mem_singleton_self _
      · rw [getLast_join hne₁' hne₂ heq, ht₂]; exact mem_singleton_self _
    obtain ⟨v, hv, hvS⟩ := hS.meets_walk hwalk
    rcases mem_join hv with hv | hv
    · exact hp₁S v (List.mem_reverse.1 hv) (mem_insert_of_mem hvS)
    · exact hp₂S v hv (mem_insert_of_mem hvS)
  obtain ⟨PP, hcard, hPP, hd⟩ := exists_internally_disjoint G' hst hst' (k - 1) hsep
  -- add the edge `st` itself
  have hedge : IsABPath G {s} {t} [s, t] :=
    ⟨by simp [hst], List.isChain_pair.2 hadj, List.cons_ne_nil _ _, mem_singleton_self _,
      mem_singleton_self _⟩
  have hnotin : [s, t] ∉ PP := fun hm => hst' (List.isChain_pair.1 (hPP _ hm).2.1)
  refine ⟨insert [s, t] PP, by rw [card_insert_of_notMem hnotin, hcard]; omega,
    fun p hp => ?_, fun p hp p' hp' hpp' v hv hv' => ?_⟩
  · rcases mem_insert.1 hp with rfl | hp
    · exact hedge
    · exact (hPP p hp).mono hG'G
  · rcases mem_insert.1 hp with rfl | hp <;> rcases mem_insert.1 hp' with rfl | hp'
    · exact absurd rfl hpp'
    · simpa using hv
    · simpa using hv'
    · exact hd p hp p' hp' hpp' v hv hv'
