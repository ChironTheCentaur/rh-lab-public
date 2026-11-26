import GraphClassics.Menger

/-!
# The expansion lemma

Adding to a `k`-connected graph a new vertex adjacent to at least `k` of its vertices gives a
`k`-connected graph: `GraphClassics.Menger.expand_connectivity`. Connectivity is stated as in
`GraphClassics.Menger`: no set of fewer than `k` vertices separates two vertices outside it.

## Proof

Let `S` separate `s` from `t` in the new graph with `|S| < k`, and let `S'` be its old vertices.
If `s` and `t` are old, a path between them in `G` avoiding `S'` avoids `S`. If `s` is the new
vertex, one of its at least `k` neighbours `n` is outside `S`, and a path from `n` to `t` in `G`
avoiding `S'` extends to `s`.
-/

set_option linter.unusedSectionVars false

open Finset

namespace GraphClassics.Menger

variable {V : Type*} [DecidableEq V]

/-- `G` with one extra vertex `none` adjacent to the vertices of `N`. -/
def expand (G : SimpleGraph V) (N : Finset V) : SimpleGraph (Option V) where
  Adj x y := match x, y with
    | some a, some b => G.Adj a b
    | none, some b => b ∈ N
    | some a, none => a ∈ N
    | none, none => False
  symm := ⟨fun x y h => by
    match x, y with
    | some a, some b => exact SimpleGraph.Adj.symm (G := G) h
    | none, some _ => exact h
    | some _, none => exact h
    | none, none => exact h.elim⟩
  loopless := ⟨fun x h => by
    match x with
    | some a => exact G.loopless.irrefl a h
    | none => exact h⟩

lemma isChain_map_some {G : SimpleGraph V} {N : Finset V} {p : List V} (h : p.IsChain G.Adj) :
    (p.map some).IsChain (expand G N).Adj :=
  (List.isChain_map _).2 (h.imp fun _ _ h => h)

lemma head_map_some {p : List V} (hne : p ≠ []) :
    (p.map some).head (by simpa using hne) = some (p.head hne) := by
  obtain ⟨a, l, rfl⟩ := List.exists_cons_of_ne_nil hne; rfl

lemma getLast_map_some {p : List V} (hne : p ≠ []) :
    (p.map some).getLast (by simpa using hne) = some (p.getLast hne) := by
  rw [List.getLast_map]

end GraphClassics.Menger

open GraphClassics.Menger in
/-- **The expansion lemma**: if `G` is `k`-connected (no set of fewer than `k` vertices separates
two vertices outside it) and a new vertex is joined to a set `N` of at least `k` vertices, the new
graph `expand G N` on `Option V` is `k`-connected. -/
theorem GraphClassics.Menger.expand_connectivity {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {k : ℕ}
    (h : ∀ (s t : V) (S : Finset V), s ≠ t → s ∉ S → t ∉ S → Separates G {s} {t} S → k ≤ #S)
    (N : Finset V) (hN : k ≤ #N) :
    ∀ (s t : Option V) (S : Finset (Option V)), s ≠ t → s ∉ S → t ∉ S →
      Separates (expand G N) {s} {t} S → k ≤ #S := by
  intro s t S hst hs ht hsep
  by_contra hlt
  push Not at hlt
  set S' := (univ : Finset V).filter (fun v => some v ∈ S)
  have hS' : #S' < k := by
    have : S'.map Function.Embedding.some ⊆ S := fun x hx => by
      obtain ⟨v, hv, rfl⟩ := mem_map.1 hx
      exact (mem_filter.1 hv).2
    have := card_le_card this
    rw [card_map] at this
    omega
  -- a path in `G` between two old vertices outside `S`, avoiding `S`
  have key : ∀ a b : V, some a ∉ S → some b ∉ S →
      ∃ p : List V, IsABPath G {a} {b} p ∧ ∀ v ∈ p, some v ∉ S := by
    intro a b ha hb
    by_cases hab : a = b
    · subst hab
      exact ⟨[a], ⟨List.nodup_singleton a, List.isChain_singleton a, List.cons_ne_nil _ _,
        by simp, by simp⟩, by simpa using ha⟩
    have hnot : ¬ Separates G {a} {b} S' := fun hs' =>
      absurd (h a b S' hab (by simpa [S'] using ha) (by simpa [S'] using hb) hs') (by omega)
    simp only [Separates, not_forall, not_exists, not_and] at hnot
    obtain ⟨p, hp, hpS⟩ := hnot
    exact ⟨p, hp, fun v hv hvS => hpS v hv (mem_filter.2 ⟨mem_univ _, hvS⟩)⟩
  -- the new vertex is joined to every old vertex outside `S` by a walk avoiding `S`
  have hnew : none ∉ S → ∀ b : V, some b ∉ S → ¬ Separates (expand G N) {none} {some b} S := by
    intro h0 b hb hX
    have hlt' : #S < #(N.map Function.Embedding.some) := by rw [card_map]; omega
    obtain ⟨x, hxN, hxS⟩ := exists_mem_notMem_of_card_lt_card hlt'
    obtain ⟨n, hn, rfl⟩ := mem_map.1 hxN
    obtain ⟨p, ⟨-, hch, hne, hpa, hpb⟩, hpS⟩ := key n b hxS hb
    rw [mem_singleton] at hpa hpb
    obtain ⟨c, l, rfl⟩ := List.exists_cons_of_ne_nil hne
    rw [List.head_cons] at hpa
    subst hpa
    obtain ⟨v, hv, hvS⟩ := hX.meets_walk (p := none :: (c :: l).map some)
      ⟨List.IsChain.cons_cons (show (expand G N).Adj none (some c) from hn)
        (isChain_map_some hch), List.cons_ne_nil _ _, by simp, by
          rw [mem_singleton, List.getLast_cons (by simp), getLast_map_some (List.cons_ne_nil _ _),
            hpb]⟩
    rcases List.mem_cons.1 hv with rfl | hv
    · exact h0 hvS
    · obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hv
      exact hpS u hu hvS
  rcases s with _ | a <;> rcases t with _ | b
  · exact hst rfl
  · exact hnew hs b ht hsep
  · exact hnew ht a hs hsep.symm
  · obtain ⟨p, ⟨-, hch, hne, hpa, hpb⟩, hpS⟩ := key a b hs ht
    obtain ⟨v, hv, hvS⟩ := hsep.meets_walk (p := p.map some)
      ⟨isChain_map_some hch, by simpa using hne, by
        rw [head_map_some hne, mem_singleton, (mem_singleton.1 hpa)], by
        rw [getLast_map_some hne, mem_singleton, (mem_singleton.1 hpb)]⟩
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hv
    exact hpS u hu hvS
