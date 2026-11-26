import Mathlib.Combinatorics.SimpleGraph.Finite

/-!
# The Havel–Hakimi theorem

Let `d : V → ℕ`, let `v` be a vertex and let `N` be a set of `d v` other vertices of largest
`d`-value. Then `d` is the degree function of a graph on `V` iff every vertex of `N` has
`d ≥ 1` and the function `d'` with `d' v = 0`, `d' w = d w - 1` on `N` and `d' w = d w` elsewhere
is one (Havel 1955, Hakimi 1962): `SimpleGraph.havel_hakimi`.

## Proof

The core is the switching lemma: some realization has `N(v) = N` exactly. Take a realization and
`x ∈ N \ N(v)`, `y ∈ N(v) \ N`. Since `d x ≥ d y` and `v` is a neighbour of `y` but not of `x`, some
neighbour `z ≠ y` of `x` is not a neighbour of `y`. Replacing the edges `vy`, `xz` by `vx`, `yz`
keeps every degree and brings `N(v)` one vertex closer to `N`. Given `N(v) = N`, deleting the
edges at `v` realizes `d'`; conversely joining the isolated `v` of a realization of `d'` to `N`
realizes `d`.
-/

set_option linter.unusedSectionVars false

open Finset

namespace GraphClassics.HavelHakimi

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `G` with the edges `ab`, `cd` replaced by `ad`, `bc`. -/
def switch (G : SimpleGraph V) (a b c d : V) (had : a ≠ d) (hbc : b ≠ c) : SimpleGraph V where
  Adj p q := (G.Adj p q ∧ ¬((p = a ∧ q = b) ∨ (p = b ∧ q = a)) ∧
      ¬((p = c ∧ q = d) ∨ (p = d ∧ q = c))) ∨
    ((p = a ∧ q = d) ∨ (p = d ∧ q = a)) ∨ ((p = b ∧ q = c) ∨ (p = c ∧ q = b))
  symm := ⟨fun p q h => by
    rcases h with ⟨h1, h2, h3⟩ | h | h
    · exact Or.inl ⟨h1.symm, by tauto, by tauto⟩
    · exact Or.inr (Or.inl (by tauto))
    · exact Or.inr (Or.inr (by tauto))⟩
  loopless := ⟨fun p h => by
    rcases h with ⟨h1, -, -⟩ | h | h
    · exact G.loopless.irrefl p h1
    · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact had rfl
    · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact hbc rfl⟩

instance (G : SimpleGraph V) [DecidableRel G.Adj] (a b c d : V) (had : a ≠ d) (hbc : b ≠ c) :
    DecidableRel (switch G a b c d had hbc).Adj := fun p q => by
  unfold switch; infer_instance

/-- Replacing one neighbour `r` of `w` by a non-neighbour `t` keeps the degree. -/
lemma card_filter_eq (G : SimpleGraph V) [DecidableRel G.Adj] (P : V → Prop) [DecidablePred P]
    {w r t : V} (hP : ∀ u, P u ↔ (G.Adj w u ∧ u ≠ r) ∨ u = t) (hr : G.Adj w r)
    (ht : ¬ G.Adj w t) : #(univ.filter P) = #(univ.filter (G.Adj w)) := by
  have e : univ.filter P = insert t ((univ.filter (G.Adj w)).erase r) := by
    ext u
    simp only [mem_filter, mem_univ, true_and, mem_insert, mem_erase, hP]
    tauto
  rw [e, card_insert_of_notMem (fun h => ht (by simpa using (mem_erase.1 h).2)),
    card_erase_of_mem (by simpa using hr)]
  have : 0 < #(univ.filter (G.Adj w)) := card_pos.2 ⟨r, by simpa using hr⟩
  omega

/-- The switch keeps every degree. -/
lemma degree_switch (G : SimpleGraph V) [DecidableRel G.Adj] {a b c d : V} (had : a ≠ d)
    (hbc : b ≠ c) (hab : a ≠ b) (hac : a ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) (h1 : G.Adj a b)
    (h2 : G.Adj c d) (h3 : ¬ G.Adj a d) (h4 : ¬ G.Adj b c) (w : V) :
    (switch G a b c d had hbc).degree w = G.degree w := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree,
    SimpleGraph.neighborFinset_eq_filter, SimpleGraph.neighborFinset_eq_filter]
  have hda := had.symm; have hcb := hbc.symm; have hba := hab.symm; have hca := hac.symm
  have hdb := hbd.symm; have hdc := hcd.symm
  by_cases hwa : w = a
  · subst hwa
    refine card_filter_eq G _ (fun u => ?_) h1 h3
    dsimp only [switch]
    constructor
    · rintro (⟨h, h', -⟩ | (⟨-, rfl⟩ | ⟨e, -⟩) | (⟨e, -⟩ | ⟨e, -⟩))
      · exact Or.inl ⟨h, fun e => h' (Or.inl ⟨rfl, e⟩)⟩
      · exact Or.inr rfl
      all_goals simp_all
    · rintro (⟨h, h'⟩ | rfl)
      · refine Or.inl ⟨h, ?_, ?_⟩ <;> rintro (⟨e, e'⟩ | ⟨e, e'⟩) <;> simp_all
      · exact Or.inr (Or.inl (Or.inl ⟨rfl, rfl⟩))
  by_cases hwb : w = b
  · subst hwb
    refine card_filter_eq G _ (fun u => ?_) h1.symm h4
    dsimp only [switch]
    constructor
    · rintro (⟨h, h', -⟩ | (⟨e, -⟩ | ⟨e, -⟩) | (⟨-, rfl⟩ | ⟨e, -⟩))
      · exact Or.inl ⟨h, fun e => h' (Or.inr ⟨rfl, e⟩)⟩
      · simp_all
      · simp_all
      · exact Or.inr rfl
      · simp_all
    · rintro (⟨h, h'⟩ | rfl)
      · refine Or.inl ⟨h, ?_, ?_⟩ <;> rintro (⟨e, e'⟩ | ⟨e, e'⟩) <;> simp_all
      · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
  by_cases hwc : w = c
  · subst hwc
    refine card_filter_eq G _ (fun u => ?_) h2 (fun h => h4 h.symm)
    dsimp only [switch]
    constructor
    · rintro (⟨h, -, h'⟩ | (⟨e, -⟩ | ⟨e, -⟩) | (⟨e, -⟩ | ⟨-, rfl⟩))
      · exact Or.inl ⟨h, fun e => h' (Or.inl ⟨rfl, e⟩)⟩
      · simp_all
      · simp_all
      · simp_all
      · exact Or.inr rfl
    · rintro (⟨h, h'⟩ | rfl)
      · refine Or.inl ⟨h, ?_, ?_⟩ <;> rintro (⟨e, e'⟩ | ⟨e, e'⟩) <;> simp_all
      · exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))
  by_cases hwd : w = d
  · subst hwd
    refine card_filter_eq G _ (fun u => ?_) h2.symm (fun h => h3 h.symm)
    dsimp only [switch]
    constructor
    · rintro (⟨h, -, h'⟩ | (⟨e, -⟩ | ⟨-, rfl⟩) | (⟨e, -⟩ | ⟨e, -⟩))
      · exact Or.inl ⟨h, fun e => h' (Or.inr ⟨rfl, e⟩)⟩
      · simp_all
      · exact Or.inr rfl
      · simp_all
      · simp_all
    · rintro (⟨h, h'⟩ | rfl)
      · refine Or.inl ⟨h, ?_, ?_⟩ <;> rintro (⟨e, e'⟩ | ⟨e, e'⟩) <;> simp_all
      · exact Or.inr (Or.inl (Or.inr ⟨rfl, rfl⟩))
  congr 1
  ext u
  rw [mem_filter, mem_filter]
  dsimp only [switch]
  simp only [mem_univ, true_and]
  constructor
  · rintro (⟨h, -, -⟩ | h | h)
    · exact h
    · rcases h with ⟨e, -⟩ | ⟨e, -⟩ <;> contradiction
    · rcases h with ⟨e, -⟩ | ⟨e, -⟩ <;> contradiction
  · intro h
    refine Or.inl ⟨h, ?_, ?_⟩ <;> rintro (⟨e, -⟩ | ⟨e, -⟩) <;> contradiction

lemma deg_eq (G : SimpleGraph V) [DecidableRel G.Adj] (w : V) :
    G.degree w = #(univ.filter (G.Adj w)) := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter]

/-- If `deg y ≤ deg x` and `v` is a neighbour of `y` but not of `x`, then some neighbour `z ≠ y`
of `x` is not a neighbour of `y`. -/
lemma exists_switch_nbr (G : SimpleGraph V) [DecidableRel G.Adj] {x y v : V} (hxv : x ≠ v)
    (hyv : G.Adj y v) (hxv' : ¬ G.Adj x v) (hdeg : G.degree y ≤ G.degree x) :
    ∃ z, G.Adj x z ∧ z ≠ y ∧ ¬ G.Adj y z := by
  by_contra h
  push Not at h
  rw [deg_eq, deg_eq] at hdeg
  have hvmem : v ∈ univ.filter (G.Adj y) := by simpa using hyv
  by_cases hxy : G.Adj x y
  · have hsub : univ.filter (G.Adj x) ⊆
        insert y (((univ.filter (G.Adj y)).erase v).erase x) := by
      intro z hz
      simp only [mem_filter, mem_univ, true_and] at hz
      by_cases hzy : z = y
      · exact mem_insert.2 (Or.inl hzy)
      · refine mem_insert.2 (Or.inr (mem_erase.2 ⟨fun e => G.loopless.irrefl x (e ▸ hz),
          mem_erase.2 ⟨fun e => hxv' (e ▸ hz), by simpa using h z hz hzy⟩⟩))
    have hxmem : x ∈ (univ.filter (G.Adj y)).erase v := mem_erase.2 ⟨hxv, by simpa using hxy.symm⟩
    have := card_le_card hsub
    have := card_insert_le y (((univ.filter (G.Adj y)).erase v).erase x)
    rw [card_erase_of_mem hxmem, card_erase_of_mem hvmem] at this
    have : 2 ≤ #(univ.filter (G.Adj y)) := by
      have := card_erase_of_mem hvmem
      have : 0 < #((univ.filter (G.Adj y)).erase v) := card_pos.2 ⟨x, hxmem⟩
      omega
    omega
  · have hsub : univ.filter (G.Adj x) ⊆ (univ.filter (G.Adj y)).erase v := by
      intro z hz
      simp only [mem_filter, mem_univ, true_and] at hz
      have hzy : z ≠ y := fun e => hxy (e ▸ hz)
      exact mem_erase.2 ⟨fun e => hxv' (e ▸ hz), by simpa using h z hz hzy⟩
    have := card_le_card hsub
    rw [card_erase_of_mem hvmem] at this
    have : 0 < #(univ.filter (G.Adj y)) := card_pos.2 ⟨v, hvmem⟩
    omega

lemma switch_adj_a (G : SimpleGraph V) {a b c d : V} (had : a ≠ d) (hbc : b ≠ c) (hab : a ≠ b)
    (hac : a ≠ c) (u : V) :
    (switch G a b c d had hbc).Adj a u ↔ (G.Adj a u ∧ u ≠ b) ∨ u = d := by
  have hda := had.symm; have hca := hac.symm; have hba := hab.symm
  dsimp only [switch]
  constructor
  · rintro (⟨h, h', -⟩ | (⟨-, rfl⟩ | ⟨e, -⟩) | (⟨e, -⟩ | ⟨e, -⟩))
    · exact Or.inl ⟨h, fun e => h' (Or.inl ⟨rfl, e⟩)⟩
    · exact Or.inr rfl
    all_goals simp_all
  · rintro (⟨h, h'⟩ | rfl)
    · refine Or.inl ⟨h, ?_, ?_⟩ <;> rintro (⟨e, e'⟩ | ⟨e, e'⟩) <;> simp_all
    · exact Or.inr (Or.inl (Or.inl ⟨rfl, rfl⟩))

/-- **Switching lemma**: some realization of `d` has `N(v) = N`. -/
lemma exists_realization_nbr (d : V → ℕ) (v : V) (N : Finset V) (hvN : v ∉ N) (hN : #N = d v)
    (hmax : ∀ x ∈ N, ∀ y, y ≠ v → y ∉ N → d y ≤ d x) :
    ∀ m (G : SimpleGraph V) [DecidableRel G.Adj], (∀ w, G.degree w = d w) →
      #(N \ univ.filter (G.Adj v)) = m →
      ∃ (G' : SimpleGraph V) (_ : DecidableRel G'.Adj), (∀ w, G'.degree w = d w) ∧
        ∀ w, G'.Adj v w ↔ w ∈ N := by
  intro m
  induction m with
  | zero =>
    intro G _ hG hm
    have hsub : N ⊆ univ.filter (G.Adj v) := sdiff_eq_empty_iff_subset.1 (card_eq_zero.1 hm)
    have heq := eq_of_subset_of_card_le hsub (by rw [← deg_eq, hG, hN])
    exact ⟨G, inferInstance, hG, fun w => by rw [heq]; simp⟩
  | succ m ih =>
    intro G _ hG hm
    obtain ⟨x, hx⟩ : (N \ univ.filter (G.Adj v)).Nonempty := card_pos.1 (by omega)
    rw [mem_sdiff, mem_filter] at hx
    obtain ⟨hxN, hxv⟩ := hx
    simp only [mem_univ, true_and] at hxv
    obtain ⟨y, hyG, hyN⟩ : ∃ y, G.Adj v y ∧ y ∉ N := by
      by_contra hc
      push Not at hc
      have hsub : univ.filter (G.Adj v) ⊆ N := fun y hy => hc y (by simpa using hy)
      have heq := eq_of_subset_of_card_le hsub (by rw [← deg_eq, hG, hN])
      rw [heq, sdiff_self] at hm
      simp at hm
    have hyv : y ≠ v := fun e => G.loopless.irrefl v (e ▸ hyG)
    have hxv' : x ≠ v := fun e => hvN (e ▸ hxN)
    have hxy : x ≠ y := fun e => hyN (e ▸ hxN)
    have hdeg : G.degree y ≤ G.degree x := by rw [hG, hG]; exact hmax x hxN y hyv hyN
    obtain ⟨z, hxz, hzy, hyz⟩ :=
      exists_switch_nbr G hxv' hyG.symm (fun h => hxv h.symm) hdeg
    have hvz : v ≠ z := fun e => hxv (e ▸ hxz.symm)
    have hzx : z ≠ x := fun e => G.loopless.irrefl x (e ▸ hxz)
    let G' := switch G v y z x (Ne.symm hxv') (Ne.symm hzy)
    have hG' : ∀ w, G'.degree w = d w := fun w => by
      rw [degree_switch G (Ne.symm hxv') (Ne.symm hzy) (Ne.symm hyv) hvz (Ne.symm hxy) hzx hyG
        hxz.symm hxv hyz w, hG]
    refine ih G' hG' ?_
    have e : N \ univ.filter (G'.Adj v) = (N \ univ.filter (G.Adj v)).erase x := by
      ext u
      simp only [mem_sdiff, mem_filter, mem_univ, true_and, mem_erase, G',
        switch_adj_a G (Ne.symm hxv') (Ne.symm hzy) (Ne.symm hyv) hvz]
      constructor
      · rintro ⟨huN, hu⟩
        exact ⟨fun e => hu (Or.inr e), huN, fun h => hu (Or.inl ⟨h, fun e => hyN (e ▸ huN)⟩)⟩
      · rintro ⟨hux, huN, hu⟩
        exact ⟨huN, by rintro (⟨h, -⟩ | h) <;> contradiction⟩
    rw [e, card_erase_of_mem (by simpa [mem_sdiff] using ⟨hxN, hxv⟩), hm]
    rfl

end GraphClassics.HavelHakimi

open GraphClassics.HavelHakimi in
/-- **The Havel–Hakimi theorem**: let `v` be a vertex and `N` a set of `d v` other vertices with
the largest values of `d`. Then `d` is the degree function of a graph on `V` iff `d ≥ 1` on `N` and
the reduced function (`0` at `v`, `d - 1` on `N`, `d` elsewhere) is one. -/
theorem SimpleGraph.havel_hakimi {V : Type*} [Fintype V] [DecidableEq V] (d : V → ℕ) (v : V)
    (N : Finset V) (hvN : v ∉ N) (hN : #N = d v)
    (hmax : ∀ x ∈ N, ∀ y, y ≠ v → y ∉ N → d y ≤ d x) :
    (∃ (G : SimpleGraph V) (_ : DecidableRel G.Adj), ∀ w, G.degree w = d w) ↔
      (∀ w ∈ N, 1 ≤ d w) ∧ ∃ (H : SimpleGraph V) (_ : DecidableRel H.Adj),
        ∀ w, H.degree w = if w = v then 0 else if w ∈ N then d w - 1 else d w := by
  constructor
  · rintro ⟨G, _, hG⟩
    obtain ⟨G', _, hG', hN'⟩ := exists_realization_nbr d v N hvN hN hmax _ G hG rfl
    refine ⟨fun w hw => ?_, ?_⟩
    · rw [← hG', deg_eq]
      exact card_pos.2 ⟨v, by simpa using ((hN' w).2 hw).symm⟩
    let H : SimpleGraph V :=
      { Adj := fun p q => G'.Adj p q ∧ p ≠ v ∧ q ≠ v
        symm := ⟨fun p q h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
        loopless := ⟨fun p h => G'.loopless.irrefl p h.1⟩ }
    refine ⟨H, fun p q => by dsimp only [H]; infer_instance, fun w => ?_⟩
    rw [deg_eq]
    split_ifs with hwv hwN
    · subst hwv
      rw [card_eq_zero, filter_eq_empty_iff]
      exact fun u _ h => h.2.1 rfl
    · have e : univ.filter (H.Adj w) = (univ.filter (G'.Adj w)).erase v := by
        ext u; simp only [mem_filter, mem_univ, true_and, mem_erase, H]; tauto
      rw [e, card_erase_of_mem (by simpa using ((hN' w).2 hwN).symm), ← deg_eq, hG']
    · have e : univ.filter (H.Adj w) = univ.filter (G'.Adj w) := by
        ext u
        simp only [mem_filter, mem_univ, true_and, H]
        constructor
        · exact fun h => h.1
        · intro h
          refine ⟨h, hwv, fun e => hwN ((hN' w).1 ?_)⟩
          rw [e] at h; exact h.symm
      rw [e, ← deg_eq, hG']
  · rintro ⟨hpos, H, _, hH⟩
    have hv0 : ∀ u, ¬ H.Adj v u := by
      intro u h
      have := hH v
      rw [ite_eq_left rfl, deg_eq, card_eq_zero, filter_eq_empty_iff] at this
      exact this (mem_univ u) h
    let G : SimpleGraph V :=
      { Adj := fun p q => H.Adj p q ∨ (p = v ∧ q ∈ N) ∨ (q = v ∧ p ∈ N)
        symm := ⟨fun p q h => by
          rcases h with h | h | h
          · exact Or.inl h.symm
          · exact Or.inr (Or.inr h)
          · exact Or.inr (Or.inl h)⟩
        loopless := ⟨fun p h => by
          rcases h with h | ⟨rfl, h⟩ | ⟨rfl, h⟩
          · exact H.loopless.irrefl p h
          · exact hvN h
          · exact hvN h⟩ }
    refine ⟨G, fun p q => by dsimp only [G]; infer_instance, fun w => ?_⟩
    rw [deg_eq]
    by_cases hwv : w = v
    · subst hwv
      have e : univ.filter (G.Adj w) = N := by
        ext u
        simp only [mem_filter, mem_univ, true_and]
        dsimp only [G]
        constructor
        · rintro (h | ⟨-, h⟩ | ⟨rfl, h⟩)
          · exact absurd h (hv0 u)
          · exact h
          · exact absurd h hvN
        · exact fun h => Or.inr (Or.inl ⟨rfl, h⟩)
      rw [e, hN]
    · have hvH : v ∉ univ.filter (H.Adj w) := by simpa using fun h => hv0 w h.symm
      have hHw := hH w
      rw [ite_eq_right hwv, deg_eq] at hHw
      by_cases hwN : w ∈ N
      · have e : univ.filter (G.Adj w) = insert v (univ.filter (H.Adj w)) := by
          ext u
          simp only [mem_filter, mem_univ, true_and, mem_insert, G]
          constructor
          · rintro (h | ⟨e, -⟩ | ⟨rfl, -⟩)
            · exact Or.inr h
            · exact absurd e hwv
            · exact Or.inl rfl
          · rintro (rfl | h)
            · exact Or.inr (Or.inr ⟨rfl, hwN⟩)
            · exact Or.inl h
        rw [e, card_insert_of_notMem hvH, hHw, ite_eq_left hwN]
        have := hpos w hwN
        omega
      · have e : univ.filter (G.Adj w) = univ.filter (H.Adj w) := by
          ext u
          simp only [mem_filter, mem_univ, true_and, G]
          constructor
          · rintro (h | ⟨e, -⟩ | ⟨-, h⟩)
            · exact h
            · exact absurd e hwv
            · exact absurd h hwN
          · exact Or.inl
        rw [e, hHw, ite_eq_right hwN]
