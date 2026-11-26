import GraphClassics.ErdosGallaiCycle
import GraphClassics.Menger

/-!
# Dirac's theorem on long cycles in 2-connected graphs

A 2-connected graph on `n ≥ 3` vertices with minimum degree `δ` has a cycle of length at least
`min(n, 2δ)` (Dirac 1952): `SimpleGraph.exists_isCycle_min_le_length_of_twoConnected`.
"2-connected" is stated as: for every vertex `v`, any two vertices other than `v` are joined by a
walk avoiding `v`. `SimpleGraph.exists_isCycle_min_le_length_of_separates` restates it with the
`Separates` hypothesis of `SimpleGraph.twoConnected_iff_forall_exists_isCycle`.

## Proof

Take a longest path `x 0, …, x m`; the neighbours of both ends lie on it, at least
`deg (x 0) + deg (x m) ≥ 2δ` of them counted from both ends.

* If the end-neighbourhoods cross (`x m ~ x j`, `x 0 ~ x (j + 1)`), there is a cycle on the whole
  path. A neighbour off it would give a longer path, so its vertex set is closed under adjacency;
  the graph is connected, so the cycle passes through all `n` vertices.
* If a neighbour of `x m` comes before a neighbour of `x 0`, the gap cycle
  (`GraphClassics.LongCycle.exists_isCycle_card_add_card_le_length`) has at least `2δ` edges.
* Otherwise every inner `x w` is avoided by some walk from `x 0` to `x m` (2-connectivity), and the
  bridge chain (`GraphClassics.LongCycle.exists_isCycle_card_add_card_lt_length_of_bridges`) gives
  more than `2δ` edges.
-/

set_option linter.unusedSectionVars false

namespace GraphClassics.DiracCircumference

open Finset SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

/-- A vertex property closed under adjacency holds along every walk. -/
lemma of_walk {C : V → Prop} (hC : ∀ v w, C v → G.Adj v w → C w) :
    ∀ {a b : V} (_ : G.Walk a b), C a → C b
  | _, _, .nil, h => h
  | _, _, .cons hadj p, h => of_walk hC p (hC _ _ h hadj)

end GraphClassics.DiracCircumference

open GraphClassics.DiracCircumference GraphClassics.ErdosGallaiCycle GraphClassics.LongCycle
  GraphClassics.Ore Finset in
/-- **Dirac (1952)**: a 2-connected graph on `n ≥ 3` vertices (no vertex `v` separates two other
vertices) has a cycle of length at least `min(n, 2 δ)`, `δ` the minimum degree. -/
theorem SimpleGraph.exists_isCycle_min_le_length_of_twoConnected {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (hn : 3 ≤ Fintype.card V)
    (h2 : ∀ v a b : V, a ≠ v → b ≠ v → ∃ p : G.Walk a b, v ∉ p.support) :
    ∃ (u : V) (w : G.Walk u u), w.IsCycle ∧ min (Fintype.card V) (2 * G.minDegree) ≤ w.length := by
  classical
  -- connected
  have hconn : ∀ a b : V, G.Reachable a b := by
    intro a b
    have hcard : 0 < #((univ.erase a).erase b) := by
      have h1 := pred_card_le_card_erase (s := univ.erase a) (a := b)
      have h2 := pred_card_le_card_erase (s := (univ : Finset V)) (a := a)
      rw [card_univ] at h2
      omega
    obtain ⟨v, hv⟩ := card_pos.mp hcard
    simp only [mem_erase, mem_univ, and_true] at hv
    obtain ⟨p, -⟩ := h2 v a b (Ne.symm hv.2) (Ne.symm hv.1)
    exact ⟨p⟩
  -- an edge
  obtain ⟨a₀, b₀, hab₀⟩ : ∃ a b, G.Adj a b := by
    obtain ⟨a, b, hab⟩ := Fintype.exists_pair_of_one_lt_card (by omega : 1 < Fintype.card V)
    obtain ⟨p⟩ := hconn a b
    cases p with
    | nil => exact absurd rfl hab
    | cons h _ => exact ⟨_, _, h⟩
  -- a longest path `x 0, …, x m`
  obtain ⟨l, hl, hl2, hmax⟩ := exists_longest hab₀
  have hne : l ≠ [] := by rintro rfl; simp at hl2
  obtain ⟨u, rest, rfl⟩ := List.exists_cons_of_ne_nil hne
  set m := (u :: rest).length - 1 with hm
  set x : ℕ → V := fun i => (u :: rest).getD i u with hx
  have hP : IsIdxPath G x m := isIdxPath_of_list hl hne u
  have hlen : (u :: rest).length = m + 1 := by omega
  have hm1 : 1 ≤ m := by omega
  have hx0 : x 0 = u := by simp [hx]
  have hxm : x m = (u :: rest).getLast hne := by
    rw [List.getLast_eq_getElem]
    simp only [hx]
    rw [List.getD_eq_getElem _ _ (by omega)]
  have hon : ∀ v, v ∈ u :: rest → ∃ i ≤ m, x i = v := fun v hv => by
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hv
    exact ⟨i, by omega, by simp only [hx]; rw [List.getD_eq_getElem _ _ hi]⟩
  have hn0 : ∀ v, G.Adj (x 0) v → ∃ i ≤ m, x i = v := fun v hv =>
    hon v (mem_of_adj_head hmax hl rfl (hx0 ▸ hv))
  have hnm : ∀ v, G.Adj (x m) v → ∃ i ≤ m, x i = v := fun v hv =>
    hon v (mem_of_adj_last hl hmax hne (hxm ▸ hv))
  have hA : G.degree (x 0) ≤ #(nbrL G x m) := by
    rw [← card_neighborFinset_eq_degree]
    refine (card_le_card (t := (nbrL G x m).image x) fun v hv => ?_).trans card_image_le
    rw [mem_neighborFinset] at hv
    obtain ⟨i, hi, rfl⟩ := hn0 v hv
    exact mem_image.mpr ⟨i, by simp only [nbrL, mem_filter, mem_range]; exact ⟨by omega, hv⟩, rfl⟩
  have hB : G.degree (x m) ≤ #(nbrR G x m) := by
    rw [← card_neighborFinset_eq_degree]
    refine (card_le_card (t := (nbrR G x m).image x) fun v hv => ?_).trans card_image_le
    rw [mem_neighborFinset] at hv
    obtain ⟨i, hi, rfl⟩ := hnm v hv
    exact mem_image.mpr ⟨i, by simp only [nbrR, mem_filter, mem_range]; exact ⟨by omega, hv⟩, rfl⟩
  have hδ : 2 * G.minDegree ≤ #(nbrL G x m) + #(nbrR G x m) := by
    have := G.minDegree_le_degree (x 0)
    have := G.minDegree_le_degree (x m)
    omega
  by_cases hcross : ∃ j < m, G.Adj (x m) (x j) ∧ G.Adj (x 0) (x (j + 1))
  · -- a cycle on the whole path; it is closed, so it is Hamiltonian
    obtain ⟨j, hjm, hj1, hj2⟩ := hcross
    have L1 := pathL_seg hP (Nat.zero_le j) hjm.le
    have L2 := (pathL_seg hP (s := j + 1) (t := m) (by omega) le_rfl).reverse
    have hc := L1.append L2 hj1.symm (fun v hv hv' => by
      obtain ⟨p, -, hp, rfl⟩ := mem_seg.mp hv
      obtain ⟨q, hq, hq', e⟩ := mem_seg.mp (List.mem_reverse.mp hv')
      have := hP.1 q (by omega) p (by omega) e
      omega)
    have hcyc := hc.isCycleList hj2.symm
    set c := seg x 0 (j + 1 - 0) ++ (seg x (j + 1) (m + 1 - (j + 1))).reverse with hcdef
    have hclen : c.length = m + 1 := by simp [c, length_seg]; omega
    have hclosed : ∀ v ∈ c, ∀ y, G.Adj v y → y ∈ c := by
      intro v hv y hvy
      by_contra hy
      obtain ⟨B, hB', hBperm⟩ := hcyc.open_at hv
      have hext : IsPathList G (y :: v :: B) :=
        ⟨List.nodup_cons.mpr ⟨fun h => hy (hBperm.mem_iff.mp h), hB'.1⟩,
          List.isChain_cons_cons.mpr ⟨hvy.symm, hB'.2⟩⟩
      have h1 := hmax _ hext
      have h2 : (v :: B).length = m + 1 := hBperm.length_eq.trans hclen
      have h3 := hlen
      simp only [List.length_cons] at h1 h2 h3
      omega
    have hx0c : x 0 ∈ c := by
      simp only [c, List.mem_append, mem_seg]
      exact Or.inl ⟨0, le_rfl, by omega, rfl⟩
    have hall : ∀ y, y ∈ c := fun y =>
      of_walk (C := (· ∈ c)) (fun v w hv h => hclosed v hv w h) (hconn (x 0) y).some hx0c
    have hcard : c.length = Fintype.card V := by
      rw [← List.toFinset_card_of_nodup hcyc.1.1, ← card_univ]
      congr 1
      ext y
      simp [hall y]
    obtain ⟨a, p, hp, hplen⟩ := GraphClassics.DiracCycle.exists_isCycle_of_cycleList hcyc (by omega)
    exact ⟨a, p, hp, by rw [hplen, hcard]; exact min_le_left _ _⟩
  push Not at hcross
  by_cases hgap : ∃ j i, j < i ∧ i ≤ m ∧ G.Adj (x 0) (x i) ∧ G.Adj (x m) (x j)
  · -- the gap cycle
    obtain ⟨j, i, hji, him, hi, hj⟩ := hgap
    obtain ⟨a, p, hp, hle⟩ :=
      exists_isCycle_card_add_card_le_length G x m hP.1 hP.2 hcross hji him hi hj
    refine ⟨a, p, hp, (min_le_right _ _).trans (hδ.trans ?_)⟩
    simpa only [nbrL, nbrR] using hle
  push Not at hgap
  -- the neighbours of `x 0` come before those of `x m`: the bridge chain
  have hAne : (nbrL G x m).Nonempty :=
    ⟨1, by simp only [nbrL, mem_filter, mem_range]; exact ⟨by omega, hP.2 0 (by omega)⟩⟩
  have hBne : (nbrR G x m).Nonempty := by
    refine ⟨m - 1, ?_⟩
    simp only [nbrR, mem_filter, mem_range]
    have := hP.2 (m - 1) (by omega)
    rw [show m - 1 + 1 = m by omega] at this
    exact ⟨by omega, this.symm⟩
  have ha := (nbrL G x m).max'_mem hAne
  have hb := (nbrR G x m).min'_mem hBne
  set a := (nbrL G x m).max' hAne
  set b := (nbrR G x m).min' hBne
  simp only [nbrL, nbrR, mem_filter, mem_range] at ha hb
  have hA' : ∀ i ≤ m, G.Adj (x 0) (x i) → i ≤ a := fun i hi h =>
    le_max' _ _ (by simp only [nbrL, mem_filter, mem_range]; exact ⟨by omega, h⟩)
  have hB' : ∀ j ≤ m, G.Adj (x m) (x j) → b ≤ j := fun j hj h =>
    min'_le _ _ (by simp only [nbrR, mem_filter, mem_range]; exact ⟨by omega, h⟩)
  have hab : a ≤ b := by
    by_contra h
    exact hgap b a (by omega) (by omega) ha.2 hb.2
  have ha0 : 0 < a := by
    rcases Nat.eq_zero_or_pos a with h | h
    · exact absurd (h ▸ ha.2) (G.loopless.irrefl _)
    · exact h
  have hbm : b < m := by
    rcases (show b ≤ m by omega).eq_or_lt with h | h
    · exact absurd (h ▸ hb.2) (G.loopless.irrefl _)
    · exact h
  have hsep : ∀ w, 0 < w → w < m → ∃ p : G.Walk (x 0) (x m), x w ∉ p.support := by
    intro w hw0 hwm
    refine h2 (x w) (x 0) (x m) (fun e => ?_) (fun e => ?_)
    · have := hP.1 0 (by omega) w hwm.le e
      omega
    · have := hP.1 m le_rfl w hwm.le e
      omega
  obtain ⟨c, p, hp, hlt⟩ :=
    exists_isCycle_card_add_card_lt_length_of_bridges G x m a b hP.1 hP.2 ha0 hab hbm hA' ha.2 hB'
      hb.2 hsep
  refine ⟨c, p, hp, (min_le_right _ _).trans (hδ.trans ?_)⟩
  have : #(nbrL G x m) + #(nbrR G x m) < p.length := by simpa only [nbrL, nbrR] using hlt
  omega

open GraphClassics.Menger Finset in
/-- **Dirac (1952)**, with 2-connectivity in the `Separates` form of
`SimpleGraph.twoConnected_iff_forall_exists_isCycle`: if no single vertex separates two others,
there is a cycle of length at least `min(n, 2 δ)`. -/
theorem SimpleGraph.exists_isCycle_min_le_length_of_separates {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (hn : 3 ≤ Fintype.card V)
    (h : ∀ (s t : V) (S : Finset V), s ≠ t → s ∉ S → t ∉ S → Separates G {s} {t} S → 2 ≤ #S) :
    ∃ (u : V) (w : G.Walk u u), w.IsCycle ∧ min (Fintype.card V) (2 * G.minDegree) ≤ w.length := by
  refine G.exists_isCycle_min_le_length_of_twoConnected hn fun v a b hav hbv => ?_
  by_cases hab : a = b
  · subst hab
    exact ⟨.nil, by simpa using hav.symm⟩
  by_contra hno
  push Not at hno
  have hS : Separates G {a} {b} {v} := by
    rintro q ⟨-, hch, hne, hA, hB⟩
    rw [mem_singleton] at hA hB
    let w := (Walk.ofSupport q hne hch).copy hA hB
    refine ⟨v, ?_, mem_singleton_self v⟩
    have := hno w
    rwa [Walk.support_copy, Walk.support_ofSupport] at this
  have := h a b {v} hab (by simpa using hav) (by simpa using hbv) hS
  simp at this
