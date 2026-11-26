import GraphClassics.MengerST

/-!
# The fan lemma

In a `k`-connected graph (more than `k` vertices, and no set of fewer than `k` vertices separates
two vertices outside it), a vertex `x` and a set `Y` of at least `k` other vertices are joined by a
`k`-fan: `k` paths from `x` to `Y`, any two sharing only `x`, each meeting `Y` only at its end
(Dirac 1960): `GraphClassics.Menger.exists_fan`.

## Proof

Isolate `x` and apply the `A`–`B` form of Menger's theorem with `A = N(x)`, `B = Y`. A separator
`X` with `|X| < k` would miss some `y ∈ Y`, and then `X` would separate `x` from `y` in `G`. Cut
each of the `k` disjoint paths at its first vertex in `Y` and put `x` in front.
-/

set_option linter.unusedSectionVars false

open Finset

namespace GraphClassics.Menger

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- An `x`–`Y` path with `x ∉ Y` is `x` followed by an `N(x)`–`Y` path avoiding `x`. -/
lemma exists_inner {G : SimpleGraph V} [DecidableRel G.Adj] {x : V} {Y : Finset V} (hxY : x ∉ Y)
    {p : List V} (hp : IsABPath G {x} Y p) :
    ∃ inner, p = x :: inner ∧ IsABPath (isolate G x x) (G.neighborFinset x) Y inner := by
  obtain ⟨hnd, hch, hne, hpx, hpY⟩ := hp
  obtain ⟨a, l, rfl⟩ := List.exists_cons_of_ne_nil hne
  rw [List.head_cons, mem_singleton] at hpx
  subst a
  have hl : l ≠ [] := by
    rintro rfl
    exact hxY (by simpa using hpY)
  have hxl : x ∉ l := (List.nodup_cons.1 hnd).1
  refine ⟨l, rfl, (List.nodup_cons.1 hnd).2, chain_imp_mem hch.tail fun a ha b hb hab =>
    ⟨hab, fun e => hxl (e ▸ ha), fun e => hxl (e ▸ ha), fun e => hxl (e ▸ hb),
      fun e => hxl (e ▸ hb)⟩, hl, ?_, ?_⟩
  · obtain ⟨b, l', rfl⟩ := List.exists_cons_of_ne_nil hl
    exact (G.mem_neighborFinset _ _).2 (List.isChain_cons_cons.1 hch).1
  · rwa [List.getLast_cons hl] at hpY

omit [Fintype V] in
/-- The vertices of an `N(x)`–`B` path of `isolate G x x` differ from `x`. -/
lemma ne_of_isABPath_isolate_left {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {x : V}
    {B : Finset V} {p : List V} (hp : IsABPath (isolate G x x) (G.neighborFinset x) B p) :
    ∀ v ∈ p, v ≠ x := by
  obtain ⟨-, hch, hne, hA, -⟩ := hp
  obtain ⟨a, l, rfl⟩ := List.exists_cons_of_ne_nil hne
  have key : ∀ (a : V) (l : List V), (a :: l).IsChain (isolate G x x).Adj → ∀ v ∈ l, v ≠ x := by
    intro a l hl v hv
    induction l generalizing a with
    | nil => exact absurd hv List.not_mem_nil
    | cons b l ih =>
      rw [List.isChain_cons_cons] at hl
      rcases List.mem_cons.1 hv with rfl | hv
      · exact hl.1.2.2.2.1
      · exact ih b hl.2 hv
  intro v hv
  rcases List.mem_cons.1 hv with rfl | hv
  · intro e
    have h1 := (G.mem_neighborFinset _ _).1 hA
    rw [List.head_cons, e] at h1
    exact G.irrefl h1
  · exact key a l hch v hv

end GraphClassics.Menger

open GraphClassics.Menger in
/-- **The fan lemma** (Dirac 1960): in a `k`-connected graph, a vertex `x` and a set `Y ∌ x` of at
least `k` vertices are joined by `k` paths from `x` to `Y`, any two sharing only `x`, each meeting
`Y` only at its last vertex. -/
theorem GraphClassics.Menger.exists_fan {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ}
    (h : ∀ (s t : V) (S : Finset V), s ≠ t → s ∉ S → t ∉ S → Separates G {s} {t} S → k ≤ #S)
    {x : V} {Y : Finset V} (hxY : x ∉ Y) (hY : k ≤ #Y) :
    ∃ PP : Finset (List V), #PP = k ∧
      (∀ p ∈ PP, IsABPath G {x} Y p ∧ ∀ v ∈ p, v ∈ Y → p.getLast? = some v) ∧
      ∀ p ∈ PP, ∀ p' ∈ PP, p ≠ p' → ∀ v ∈ p, v ∈ p' → v = x := by
  set A := G.neighborFinset x
  have hsep : ∀ X, Separates (isolate G x x) A Y X → k ≤ #X := by
    intro X hX
    by_contra hlt
    push Not at hlt
    obtain ⟨y, hyY, hyX⟩ := exists_mem_notMem_of_card_lt_card (lt_of_lt_of_le hlt hY)
    have hxy : x ≠ y := fun e => hxY (e ▸ hyY)
    have := h x y (X.erase x) hxy (fun h' => (mem_erase.1 h').1 rfl)
      (fun h' => hyX (mem_of_mem_erase h')) fun p hp => by
        have hxy' : x ∉ ({y} : Finset V) := by simpa using hxy
        obtain ⟨inner, rfl, hin⟩ := exists_inner hxy' hp
        obtain ⟨v, hv, hvX⟩ := hX inner ⟨hin.1, hin.2.1, hin.2.2.1, hin.2.2.2.1,
          by have h' := hin.2.2.2.2; rw [mem_singleton] at h'; rw [h']; exact hyY⟩
        have hvx : v ≠ x := fun e => (List.nodup_cons.1 hp.1).1 (e ▸ hv)
        exact ⟨v, List.mem_cons_of_mem _ hv, mem_erase.2 ⟨hvx, hvX⟩⟩
    have := card_le_card (erase_subset x X)
    omega
  obtain ⟨PP₀, hcard₀, hPP₀, hd₀⟩ := exists_disjoint_paths (isolate G x x) A Y k hsep
  obtain ⟨PP, hcard, hPP, hd⟩ := exists_onlyLast PP₀ hPP₀ hd₀
  have hnx : ∀ p ∈ PP, ∀ v ∈ p, v ≠ x := fun p hp v hv =>
    ne_of_isABPath_isolate_left (hPP p hp).1 v hv
  let f : List V → List V := fun p => x :: p
  have hinj : Set.InjOn f PP := fun p _ p' _ e => List.cons_injective e
  refine ⟨PP.image f, by rw [card_image_of_injOn hinj, hcard, hcard₀], fun q hq => ?_,
    fun q hq q' hq' hqq' v hv hv' => ?_⟩
  · obtain ⟨p, hp, rfl⟩ := mem_image.1 hq
    obtain ⟨⟨hnd, hch, hne, hpA, hpY⟩, honly⟩ := hPP p hp
    obtain ⟨a, l, rfl⟩ := List.exists_cons_of_ne_nil hne
    refine ⟨⟨List.nodup_cons.2 ⟨fun hm => hnx _ hp x hm rfl, hnd⟩,
      List.IsChain.cons_cons ((G.mem_neighborFinset _ _).1 hpA) (hch.imp fun _ _ h => h.1),
      List.cons_ne_nil _ _, mem_singleton_self _, ?_⟩, fun v hv hvY => ?_⟩
    · simpa [f] using hpY
    · rcases List.mem_cons.1 hv with rfl | hv
      · exact absurd hvY hxY
      · rw [show f (a :: l) = x :: a :: l from rfl, List.getLast?_cons_cons]
        exact honly v hv hvY
  · obtain ⟨p, hp, rfl⟩ := mem_image.1 hq
    obtain ⟨p', hp', rfl⟩ := mem_image.1 hq'
    have hpp' : p ≠ p' := fun e => hqq' (e ▸ rfl)
    rcases List.mem_cons.1 hv with rfl | hv
    · rfl
    rcases List.mem_cons.1 hv' with rfl | hv'
    · rfl
    exact absurd hv' (hd p hp p' hp' hpp' hv)

open GraphClassics.Menger in
/-- **Whitney's inequality `κ ≤ δ`**: in a `k`-connected graph every vertex has degree at least
`k`, since the neighbourhood of a vertex separates it from any vertex outside its closed
neighbourhood. -/
theorem GraphClassics.Menger.le_degree_of_connectivity {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ} (hn : k < Fintype.card V)
    (h : ∀ (s t : V) (S : Finset V), s ≠ t → s ∉ S → t ∉ S → Separates G {s} {t} S → k ≤ #S)
    (v : V) : k ≤ G.degree v := by
  by_contra hlt
  push Not at hlt
  rw [← G.card_neighborFinset_eq_degree] at hlt
  have hcard : #(insert v (G.neighborFinset v)) < #(univ : Finset V) := by
    have := card_insert_le v (G.neighborFinset v)
    rw [card_univ]
    omega
  obtain ⟨t, -, ht⟩ := exists_mem_notMem_of_card_lt_card hcard
  rw [mem_insert, not_or] at ht
  obtain ⟨htv, htN⟩ := ht
  have := h v t (G.neighborFinset v) (Ne.symm htv) (fun h' => G.irrefl ((G.mem_neighborFinset _ _).1
    h')) htN fun p hp => by
      obtain ⟨hnd, hch, hne, hpv, hpt⟩ := hp
      obtain ⟨a, l, rfl⟩ := List.exists_cons_of_ne_nil hne
      rw [List.head_cons, mem_singleton] at hpv
      subst a
      rcases l with _ | ⟨b, l⟩
      · exact absurd (by simpa using hpt : v = t).symm htv
      · exact ⟨b, by simp, (G.mem_neighborFinset _ _).2 (List.isChain_cons_cons.1 hch).1⟩
  omega
