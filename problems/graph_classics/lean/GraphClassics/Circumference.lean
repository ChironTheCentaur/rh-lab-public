import GraphClassics.ChvatalErdos

/-!
# Long cycles in k-connected graphs

In a `k`-connected graph with `k ≥ 2` (more than `k` vertices, and no set of fewer than `k`
vertices separates two vertices outside it) there is a cycle of length at least `min(n, 2k)`
(Dirac 1952): `SimpleGraph.exists_isCycle_length_ge_of_connectivity`.

## Proof

Take a longest cycle `C`. If it misses a vertex `x`, a fan from `x` to `C` has `min(k, |C|)` paths,
and no end is followed on `C` by another end (`exists_detour` would give a longer cycle). So the
ends and their successors are two disjoint sets of `min(k, |C|)` vertices of `C`, which forces
`|C| ≥ 2k`.
-/

set_option linter.unusedSectionVars false

open Finset

namespace GraphClassics.Menger

variable {V : Type*} [DecidableEq V] [Fintype V]

/-- A longest cycle missing a vertex has at least `2k` vertices. -/
lemma two_mul_le_length (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ}
    (h : ∀ (s t : V) (S : Finset V), s ≠ t → s ∉ S → t ∉ S → Separates G {s} {t} S → k ≤ #S)
    {c : List V} (hc : IsCyc G c) (hmax : ∀ c', IsCyc G c' → c'.length ≤ c.length)
    {x : V} (hxc : x ∉ c) : 2 * k ≤ c.length := by
  have hbig : ∀ c', IsCyc G c' → x ∈ c' → (∀ v ∈ c, v ∈ c') → False := fun c' hc' hx' hsub =>
    absurd (hmax c' hc') (not_le.2 (length_lt_of_subset hc.1 hxc hx' hsub))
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
  have hEnd : ∀ p ∈ PP, last p ∈ c := fun p hp => by
    obtain ⟨-, -, h', -⟩ := hlast p hp
    exact h'
  have hinj : Set.InjOn last PP := by
    intro p hp p' hp' e
    by_contra hne
    obtain ⟨-, -, hPc, hPm⟩ := hlast p hp
    obtain ⟨-, -, -, hP'm⟩ := hlast p' hp'
    have := hPPint p hp p' hp' hne (last p) hPm (e ▸ hP'm)
    exact hxc (this ▸ hPc)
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
  have hone : ∀ p ∈ PP, ∃ Q, ((x :: (Q ++ [last p])).Nodup ∧
      (x :: (Q ++ [last p])).IsChain G.Adj) ∧ (∀ v ∈ Q, v ∉ c) ∧ ∀ v ∈ Q, v ∈ p := by
    intro p hp
    obtain ⟨Q, hQ, -⟩ := hlast p hp
    have hpQ := (hPP p hp).1
    rw [hQ] at hpQ
    exact ⟨Q, ⟨hpQ.1, hpQ.2.1⟩, hoff p hp Q _ hQ, fun v hv => by rw [hQ]; simp [hv]⟩
  have hdisjQ : ∀ p ∈ PP, ∀ p' ∈ PP, p ≠ p' → ∀ Q Q' : List V, (x :: (Q ++ [last p])).Nodup →
      (∀ v ∈ Q, v ∈ p) → (∀ v ∈ Q', v ∈ p') → Q.Disjoint Q' := by
    intro p hp p' hp' hpp' Q Q' hnd hQ hQ' v hv hv'
    have := hPPint p hp p' hp' hpp' v (hQ v hv) (hQ' v hv')
    rw [this] at hv
    exact (List.nodup_cons.1 hnd).1 (List.mem_append_left _ hv)
  -- successors on the cycle
  have hc2 : 2 ≤ c.length := by have := hc.2.1; omega
  have : Nonempty V := ⟨x⟩
  choose! nxt hnxt using fun a (ha : a ∈ c) => next_exists hc2 ha
  -- no end follows another end
  have hA : ∀ p ∈ PP, ∀ p' ∈ PP, nxt (last p) ≠ last p' := by
    intro p hp p' hp' e
    have hN := hnxt _ (hEnd p hp)
    rw [e] at hN
    have hpp' : p ≠ p' := fun e' => next_ne hc.1 hN (by rw [e'])
    obtain ⟨n, rest, hrot⟩ := hN
    have hrot' : c.rotate n = last p :: [] ++ last p' :: rest := hrot.trans (by simp)
    obtain ⟨Q, hQ, hQc, hQp⟩ := hone p hp
    obtain ⟨Q', hQ', hQ'c, hQ'p⟩ := hone p' hp'
    obtain ⟨c', hc', hxc', hsub⟩ := exists_detour hc hxc hrot' hQ hQ' hQc hQ'c
      (hdisjQ p hp p' hp' hpp' Q Q' hQ.1 hQp hQ'p)
    exact hbig c' hc' hxc' fun v hv => hsub v hv List.not_mem_nil
  -- the ends and their successors are disjoint, so `2r ≤ |C|`
  set E := PP.image last
  have hEcard : #E = r := by rw [card_image_of_injOn hinj, hPPcard]
  have hnxtinj : Set.InjOn nxt E := by
    intro a ha b hb e
    obtain ⟨p, hp, rfl⟩ := mem_image.1 ha
    obtain ⟨p', hp', rfl⟩ := mem_image.1 hb
    exact next_unique_left hc.1 (hnxt _ (hEnd p hp))
      (by rw [e]; exact hnxt _ (hEnd p' hp'))
  have hdisj : Disjoint E (E.image nxt) := by
    rw [disjoint_left]
    intro a ha ha'
    obtain ⟨p', hp', rfl⟩ := mem_image.1 ha
    obtain ⟨y, hy, e⟩ := mem_image.1 ha'
    obtain ⟨p, hp, rfl⟩ := mem_image.1 hy
    exact hA p hp p' hp' e
  have hsub : E ∪ E.image nxt ⊆ Y := by
    intro a ha
    rcases mem_union.1 ha with ha | ha
    · obtain ⟨p, hp, rfl⟩ := mem_image.1 ha
      exact List.mem_toFinset.2 (hEnd p hp)
    · obtain ⟨y, hy, rfl⟩ := mem_image.1 ha
      obtain ⟨p, hp, rfl⟩ := mem_image.1 hy
      exact List.mem_toFinset.2 (next_mem (hnxt _ (hEnd p hp))).2
  have hcard := card_le_card hsub
  rw [card_union_of_disjoint hdisj, card_image_of_injOn hnxtinj, hEcard, hYcard] at hcard
  have h3 := hc.2.1
  rcases le_total k #Y with h1 | h1
  · have : r = k := min_eq_left h1
    omega
  · have : r = #Y := min_eq_right h1
    omega

end GraphClassics.Menger

open GraphClassics.Menger in
/-- **Dirac (1952)**: a `k`-connected graph with `k ≥ 2` has a cycle of length at least
`min(n, 2k)`. Here `k`-connected means more than `k` vertices and no set of fewer than `k`
vertices separating two vertices outside it. -/
theorem SimpleGraph.exists_isCycle_length_ge_of_connectivity {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ} (hk : 2 ≤ k)
    (hn : k < Fintype.card V)
    (h : ∀ (s t : V) (S : Finset V), s ≠ t → s ∉ S → t ∉ S → Separates G {s} {t} S → k ≤ #S) :
    ∃ (u : V) (w : G.Walk u u), w.IsCycle ∧ min (Fintype.card V) (2 * k) ≤ w.length := by
  -- a first cycle, from two internally disjoint paths
  obtain ⟨s, t, hst⟩ : ∃ s t : V, s ≠ t := Fintype.exists_pair_of_one_lt_card (by omega)
  obtain ⟨PP, hPP, hpaths, hint⟩ := exists_internally_disjoint_of_connectivity G hn h hst
  obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.1 (by omega : 1 < #PP)
  obtain ⟨c₀, hc₀, -⟩ := exists_isCyc_of_paths hst (hpaths p hp) (hpaths q hq) hpq
    (hint p hp q hq hpq)
  -- a longest cycle
  have key : ∀ m (c : List V), Fintype.card V - c.length = m → IsCyc G c →
      ∃ c', IsCyc G c' ∧ ∀ c'', IsCyc G c'' → c''.length ≤ c'.length := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
    intro c hm hc
    by_cases hmax : ∀ c'', IsCyc G c'' → c''.length ≤ c.length
    · exact ⟨c, hc, hmax⟩
    push Not at hmax
    obtain ⟨c', hc', hlt⟩ := hmax
    have := hc'.1.length_le_card
    exact ih _ (by omega) c' rfl hc'
  obtain ⟨c, hc, hmax⟩ := key _ c₀ rfl hc₀
  have hlen : min (Fintype.card V) (2 * k) ≤ c.length := by
    by_cases hall : ∀ v, v ∈ c
    · have : c.toFinset = univ := eq_univ_of_forall fun v => List.mem_toFinset.2 (hall v)
      have h1 := List.toFinset_card_of_nodup hc.1
      rw [this, card_univ] at h1
      omega
    · push Not at hall
      obtain ⟨x, hx⟩ := hall
      have := two_mul_le_length G h hc hmax hx
      omega
  obtain ⟨u, w, hw, hwc⟩ := exists_isCycle_of_isCyc hc
  refine ⟨u, w, hw, hlen.trans ?_⟩
  -- every vertex of `c` is in the support after its first vertex
  have hsub : ∀ v ∈ c, v ∈ w.support.tail := by
    intro v hv
    have := hwc v hv
    rw [← SimpleGraph.Walk.cons_tail_support] at this
    rcases List.mem_cons.1 this with rfl | h'
    · exact SimpleGraph.Walk.end_mem_tail_support hw.not_nil
    · exact h'
  have hle := (List.subperm_of_subset hc.1 hsub).length_le
  have := w.length_support
  rw [← SimpleGraph.Walk.cons_tail_support, List.length_cons] at this
  omega
