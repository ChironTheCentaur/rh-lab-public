import GraphClassics.IntervalSplit

/-!
# The Földes–Hammer theorem

A finite graph is split (a clique plus an independent set) exactly when it and its complement
are chordal (Földes–Hammer 1977): `GraphClassics.FoldesHammer.isSplit_iff_isChordal`.

## Proof

The forward direction is `GraphClassics.IntervalSplit`. Conversely, a chordal graph has no
induced `C₄` or `C₅` (their vertex sets have no simplicial vertex), and a graph with chordal
complement has no induced `2K₂`. Take a largest clique `K` with the fewest edges outside it, and
suppose `x ~ y` outside `K`. Each of `x, y` misses some vertex of `K`; if `x` misses `a` and `y`
misses `b` with `x ~ b`, `y ~ a`, then `x b a y` is an induced `C₄`, so say every vertex of `K`
that `x` misses, `y` misses too. Two such vertices `a, c` would give the `2K₂` `xy, ac`, so `x`
misses only `a`, and `K - a + x` is another largest clique. Since `K - a + x + y` is not a
clique, `y` misses some `k ∈ K - a`. Now every neighbour `z ≠ x` of `a` outside `K` is a
neighbour of `x`: otherwise `z ~ y` (else `za, xy` is a `2K₂`), and then `x k z y` is an
induced `C₄` if `z ~ k`, and `x y z a k` an induced `C₅` if not. As `y` is a neighbour of `x`
but not of `a`, swapping `a` for `x` lowers the number of edges outside the clique.
-/

set_option linter.unusedSectionVars false

open Finset GraphClassics.Chordal GraphClassics.Perfect GraphClassics.IntervalSplit

namespace GraphClassics.FoldesHammer

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}

/-- A chordal graph has no induced `C₄`. -/
lemma no_C4 (hG : IsChordal G) {a b c d : V} (hab : G.Adj a b) (hbc : G.Adj b c)
    (hcd : G.Adj c d) (hda : G.Adj d a) (hac : ¬ G.Adj a c) (hbd : ¬ G.Adj b d) (hac' : a ≠ c)
    (hbd' : b ≠ d) : False := by
  rw [SimpleGraph.isChordal_iff_forall_exists_simplicial] at hG
  obtain ⟨v, hv, hs⟩ := hG {a, b, c, d} ⟨a, by simp⟩
  simp only [mem_insert, mem_singleton] at hv
  rcases hv with h | h | h | h <;> rw [h] at hs
  · exact hbd (hs b (by simp) d (by simp) hab hda.symm hbd')
  · exact hac (hs a (by simp) c (by simp) hab.symm hbc hac')
  · exact hbd (hs b (by simp) d (by simp) hbc.symm hcd hbd')
  · exact hac (hs a (by simp) c (by simp) hda hcd.symm hac')

/-- A chordal graph has no induced `C₅`. -/
lemma no_C5 (hG : IsChordal G) {a b c d e : V} (hab : G.Adj a b) (hbc : G.Adj b c)
    (hcd : G.Adj c d) (hde : G.Adj d e) (hea : G.Adj e a) (hac : ¬ G.Adj a c)
    (had : ¬ G.Adj a d) (hbd : ¬ G.Adj b d) (hbe : ¬ G.Adj b e) (hce : ¬ G.Adj c e)
    (hac' : a ≠ c) (had' : a ≠ d) (hbd' : b ≠ d) (hbe' : b ≠ e) (hce' : c ≠ e) : False := by
  rw [SimpleGraph.isChordal_iff_forall_exists_simplicial] at hG
  obtain ⟨v, hv, hs⟩ := hG {a, b, c, d, e} ⟨a, by simp⟩
  simp only [mem_insert, mem_singleton] at hv
  rcases hv with h | h | h | h | h <;> rw [h] at hs
  · exact hbe (hs b (by simp) e (by simp) hab hea.symm hbe')
  · exact hac (hs a (by simp) c (by simp) hab.symm hbc hac')
  · exact hbd (hs b (by simp) d (by simp) hbc.symm hcd hbd')
  · exact hce (hs c (by simp) e (by simp) hcd.symm hde hce')
  · exact had (hs a (by simp) d (by simp) hea hde.symm had')

/-- A graph with chordal complement has no induced `2K₂`. -/
lemma no_2K2 (hG : IsChordal Gᶜ) {a b c d : V} (hab : G.Adj a b) (hcd : G.Adj c d)
    (hac : ¬ G.Adj a c) (had : ¬ G.Adj a d) (hbc : ¬ G.Adj b c) (hbd : ¬ G.Adj b d)
    (hac' : a ≠ c) (had' : a ≠ d) (hbc' : b ≠ c) (hbd' : b ≠ d) : False :=
  no_C4 hG (a := a) (b := c) (c := b) (d := d) ⟨hac', hac⟩ ⟨hbc'.symm, fun h => hbc h.symm⟩
    ⟨hbd', hbd⟩ ⟨had'.symm, fun h => had h.symm⟩ (fun h => h.2 hab) (fun h => h.2 hcd) hab.ne
    hcd.ne

/-- Twice the number of edges inside `T`. -/
def ein [DecidableRel G.Adj] (T : Finset V) : ℕ := ∑ p ∈ T, #(T.filter (G.Adj p ·))

lemma ein_insert [DecidableRel G.Adj] {T : Finset V} {v : V} (hv : v ∉ T) :
    ein (G := G) (insert v T) = ein (G := G) T + 2 * #(T.filter (G.Adj v ·)) := by
  unfold ein
  rw [sum_insert hv]
  have h1 : (insert v T).filter (G.Adj v ·) = T.filter (G.Adj v ·) := by
    rw [filter_insert]
    simp
  have h2 : ∀ p ∈ T, #((insert v T).filter (G.Adj p ·)) =
      #(T.filter (G.Adj p ·)) + if G.Adj p v then 1 else 0 := by
    intro p _
    rw [filter_insert]
    split_ifs with h
    · rw [card_insert_of_notMem (fun h' => hv (mem_filter.1 h').1)]
    · rfl
  have h3 : ∑ p ∈ T, (if G.Adj p v then 1 else 0) = #(T.filter (G.Adj v ·)) := by
    rw [card_filter]
    exact sum_congr rfl fun p _ => by simp only [G.adj_comm]
  rw [h1, sum_congr rfl h2, sum_add_distrib, h3]
  omega

/-- The core of the proof: with `K` a largest clique having the fewest edges outside it, no edge
`xy` lies outside `K` when every vertex of `K` that `x` misses is missed by `y` too. -/
lemma key [Fintype V] [DecidableRel G.Adj] (h1 : IsChordal G) (h2 : IsChordal Gᶜ)
    {K : Finset V} (hK : G.IsClique (K : Set V))
    (hmax : ∀ t : Finset V, G.IsClique (t : Set V) → #t ≤ #K)
    (hmin : ∀ K' : Finset V, G.IsClique (K' : Set V) → #K' = #K →
      ein (G := G) Kᶜ ≤ ein (G := G) K'ᶜ)
    {x y : V} (hx : x ∉ K) (hy : y ∉ K) (hxy : G.Adj x y)
    (hAB : ∀ a ∈ K, ¬ G.Adj x a → ¬ G.Adj y a) : False := by
  have hA : ∃ a ∈ K, ¬ G.Adj x a := by
    by_contra h
    push Not at h
    have hc : G.IsClique ((insert x K : Finset V) : Set V) := by
      rw [coe_insert]
      exact hK.insert fun b hb _ => h b hb
    have := hmax _ hc
    rw [card_insert_of_notMem hx] at this
    omega
  obtain ⟨a, haK, hxa⟩ := hA
  have hya : ¬ G.Adj y a := hAB a haK hxa
  have hxa' : x ≠ a := fun h => hx (h ▸ haK)
  have hya' : y ≠ a := fun h => hy (h ▸ haK)
  -- `a` is the only vertex of `K` that `x` misses
  have honly : ∀ c ∈ K, c ≠ a → G.Adj x c := by
    intro c hc hca
    by_contra hxc
    have hyc := hAB c hc hxc
    exact no_2K2 h2 hxy (hK haK hc (Ne.symm hca)) hxa hxc hya hyc hxa'
      (fun h => hx (h ▸ hc)) hya' (fun h => hy (h ▸ hc))
  -- `y` misses some `k ∈ K - a`
  have hk : ∃ k ∈ K, k ≠ a ∧ ¬ G.Adj y k := by
    by_contra h
    push Not at h
    have hc : G.IsClique ((insert x (insert y (K.erase a)) : Finset V) : Set V) := by
      rw [coe_insert, coe_insert]
      refine SimpleGraph.IsClique.insert (SimpleGraph.IsClique.insert (hK.subset (by simp)) fun b hb _ => ?_)
        fun b hb _ => ?_
      · rw [mem_coe, mem_erase] at hb
        exact h b hb.2 hb.1
      · rw [Set.mem_insert_iff, mem_coe, mem_erase] at hb
        rcases hb with rfl | hb
        · exact hxy
        · exact honly b hb.2 hb.1
    have := hmax _ hc
    have hyK : y ∉ K.erase a := fun h => hy (mem_of_mem_erase h)
    have hxK : x ∉ insert y (K.erase a) := by
      rw [mem_insert, not_or]
      exact ⟨hxy.ne, fun h => hx (mem_of_mem_erase h)⟩
    rw [card_insert_of_notMem hxK, card_insert_of_notMem hyK, card_erase_of_mem haK] at this
    have : 0 < #K := card_pos.2 ⟨a, haK⟩
    omega
  obtain ⟨k, hkK, hka, hyk⟩ := hk
  have hxk : G.Adj x k := honly k hkK hka
  have hak : G.Adj a k := hK haK hkK (Ne.symm hka)
  have hyk' : y ≠ k := fun h => hy (h ▸ hkK)
  -- every neighbour `z ≠ x` of `a` outside `K` is a neighbour of `x`
  have hN : ∀ z ∉ K, z ≠ x → G.Adj a z → G.Adj x z := by
    intro z hz hzx haz
    by_contra hxz
    have hzy : z ≠ y := fun h => hya (by rw [← h]; exact haz.symm)
    have hza' : z ≠ a := fun h => hz (h ▸ haK)
    have hzk' : z ≠ k := fun h => hz (h ▸ hkK)
    have hyz : G.Adj y z := by
      by_contra hyz
      exact no_2K2 h2 haz.symm hxy (fun h => hxz h.symm) (fun h => hyz h.symm)
        (fun h => hxa h.symm) (fun h => hya h.symm) hzx hzy (Ne.symm hxa') (Ne.symm hya')
    by_cases hzk : G.Adj z k
    · exact no_C4 h1 hxk hzk.symm hyz.symm hxy.symm hxz (fun h => hyk h.symm) (Ne.symm hzx)
        (Ne.symm hyk')
    · exact no_C5 h1 hxy hyz haz.symm hak hxk.symm hxz hxa hya hyk hzk (Ne.symm hzx) hxa'
        hya' hyk' hzk'
  -- swapping `a` for `x` lowers the number of edges outside the clique
  have hK' : G.IsClique ((insert x (K.erase a) : Finset V) : Set V) := by
    rw [coe_insert]
    refine SimpleGraph.IsClique.insert (hK.subset (by simp)) fun b hb _ => ?_
    rw [mem_coe, mem_erase] at hb
    exact honly b hb.2 hb.1
  have hcard : #(insert x (K.erase a)) = #K := by
    rw [card_insert_of_notMem (fun h => hx (mem_of_mem_erase h)), card_erase_of_mem haK]
    have : 0 < #K := card_pos.2 ⟨a, haK⟩
    omega
  have hle := hmin _ hK' hcard
  let T := Kᶜ.erase x
  have hc1 : Kᶜ = insert x T := (insert_erase (mem_compl.2 hx)).symm
  have hc2 : (insert x (K.erase a))ᶜ = insert a T := by
    ext v
    simp only [T, mem_compl, mem_insert, mem_erase]
    constructor
    · intro hv
      by_cases hva : v = a
      · exact Or.inl hva
      · exact Or.inr ⟨fun h => hv (Or.inl h), fun h => hv (Or.inr ⟨hva, h⟩)⟩
    · rintro (rfl | ⟨hvx, hvK⟩)
      · rintro (h | ⟨h, -⟩)
        · exact hxa' h.symm
        · exact h rfl
      · rintro (h | ⟨-, h⟩)
        · exact hvx h
        · exact hvK h
  have hxT : x ∉ T := fun h => (mem_erase.1 h).1 rfl
  have haT : a ∉ T := fun h => mem_compl.1 (mem_of_mem_erase h) haK
  rw [hc1, hc2, ein_insert hxT, ein_insert haT] at hle
  have hsub : T.filter (G.Adj a ·) ⊆ (T.filter (G.Adj x ·)).erase y := by
    intro z hz
    rw [mem_filter] at hz
    obtain ⟨hzT, haz⟩ := hz
    have hzx : z ≠ x := (mem_erase.1 hzT).1
    have hzK : z ∉ K := mem_compl.1 (mem_of_mem_erase hzT)
    refine mem_erase.2 ⟨fun h => hya (by rw [← h]; exact haz.symm), mem_filter.2 ⟨hzT, hN z hzK hzx haz⟩⟩
  have hyT : y ∈ T.filter (G.Adj x ·) :=
    mem_filter.2 ⟨mem_erase.2 ⟨hxy.ne.symm, mem_compl.2 hy⟩, hxy⟩
  have := card_le_card hsub
  rw [card_erase_of_mem hyT] at this
  have : 0 < #(T.filter (G.Adj x ·)) := card_pos.2 ⟨y, hyT⟩
  omega

/-- A graph that is chordal with chordal complement is split. -/
theorem isSplit_of_isChordal [Fintype V] (h1 : IsChordal G) (h2 : IsChordal Gᶜ) : IsSplit G := by
  classical
  let C := (univ : Finset (Finset V)).filter fun K : Finset V =>
    G.IsClique (K : Set V) ∧ #K = cliqueNumOn G univ
  have hC : C.Nonempty := by
    obtain ⟨K, -, hK, hKw⟩ := exists_clique (G := G) univ
    exact ⟨K, mem_filter.2 ⟨mem_univ _, hK, hKw⟩⟩
  obtain ⟨K, hKC, hmin⟩ := exists_min_image C (fun K => ein (G := G) Kᶜ) hC
  obtain ⟨-, hK, hKw⟩ := mem_filter.1 hKC
  have hmax : ∀ t : Finset V, G.IsClique (t : Set V) → #t ≤ #K := fun t ht =>
    hKw ▸ card_le_cliqueNumOn (subset_univ t) ht
  have hmin' : ∀ K' : Finset V, G.IsClique (K' : Set V) → #K' = #K →
      ein (G := G) Kᶜ ≤ ein (G := G) K'ᶜ := fun K' hK' hc =>
    hmin K' (mem_filter.2 ⟨mem_univ _, hK', hc.trans hKw⟩)
  refine ⟨K, hK, fun x hx y hy _ hadj => ?_⟩
  have hx' : x ∉ K := hx
  have hy' : y ∉ K := hy
  by_cases hAB : ∀ a ∈ K, ¬ G.Adj x a → ¬ G.Adj y a
  · exact key h1 h2 hK hmax hmin' hx' hy' hadj hAB
  by_cases hBA : ∀ a ∈ K, ¬ G.Adj y a → ¬ G.Adj x a
  · exact key h1 h2 hK hmax hmin' hy' hx' hadj.symm hBA
  push Not at hAB hBA
  obtain ⟨a, haK, hxa, hya⟩ := hAB
  obtain ⟨b, hbK, hyb, hxb⟩ := hBA
  have hab : a ≠ b := fun h => hyb (h ▸ hya)
  exact no_C4 h1 hxb (hK hbK haK (Ne.symm hab)) hya.symm hadj.symm hxa (fun h => hyb h.symm)
    (fun h => hx' (h ▸ haK)) (fun h => hy' (h ▸ hbK))

/-- **The Földes–Hammer theorem**: a finite graph is split exactly when it and its complement are
chordal. -/
theorem isSplit_iff_isChordal [Fintype V] : IsSplit G ↔ IsChordal G ∧ IsChordal Gᶜ :=
  ⟨fun h => ⟨isChordal_of_isSplit h, isChordal_compl_of_isSplit h⟩,
    fun h => isSplit_of_isChordal h.1 h.2⟩

end GraphClassics.FoldesHammer
