import GraphClassics.BondyChvatal

/-!
# The Moon–Moser theorem: an Ore-type condition for bipartite graphs

* `SimpleGraph.isHamiltonian_of_moonMoser` (Moon and Moser 1963): a bipartite graph with both
  sides of size `n ≥ 2`, in which every two non-adjacent vertices on opposite sides have degree
  sum greater than `n`, is Hamiltonian.
* `SimpleGraph.isHamiltonian_of_bipartite_dirac`: the corollary for minimum degree greater than
  `n / 2` (stated as `n < 2 * minDegree`).
* `SimpleGraph.isHamiltonian_of_isHamiltonian_sup_edge_bipartite`: the bipartite Bondy–Chvátal
  lemma behind it, with `deg u + deg v > n` in place of `≥ 2n`.

The bipartition is a colouring `c : V → Bool` with adjacent vertices coloured differently.

## Proof

As for Ore's theorem (`GraphClassics.Ore`) and the Bondy–Chvátal lemma
(`GraphClassics.BondyChvatal`), with one change in the crossing step. On a Hamiltonian path
`u = x₀, …, x_{2n-1} = v` colours alternate, so `u` is adjacent only to `x_{i+1}` with `i` even
and `v` only to `x_i` with `i` even. Both index sets lie among the `n` even numbers below
`2n - 1`, so `deg u + deg v > n` makes them meet, and the cycle is built as before. Starting
from `G`, add missing cross edges one at a time (the degree condition survives); the end result
contains `K_{n,n}`, which is Hamiltonian, and the bipartite Bondy–Chvátal lemma carries the
Hamiltonian cycle back to `G`.
-/

set_option linter.unusedSectionVars false

namespace GraphClassics.BipartiteOre

open Finset SimpleGraph GraphClassics.Ore GraphClassics.BondyChvatal

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

/-- Colours alternate along a chain. -/
lemma color_getElem {c : V → Bool} (hc : ∀ x y, G.Adj x y → c x ≠ c y) {l : List V}
    (hl : l.IsChain G.Adj) (h0 : 0 < l.length) : ∀ k (hk : k < l.length),
    c l[k] = if Even k then c l[0] else !c l[0]
  | 0, _ => by simp
  | k + 1, hk => by
    have ih := color_getElem hc hl h0 k (by omega)
    have hadj : G.Adj l[k] l[k + 1] := List.isChain_iff_getElem.mp hl k hk
    have hne := hc _ _ hadj
    revert ih hne
    generalize c l[k] = a
    generalize c l[k + 1] = b
    generalize c l[0] = d
    by_cases he : Even k <;> simp only [Nat.even_add_one, he, ite_true, ite_false, not_true,
      not_false_eq_true] <;> cases a <;> cases b <;> cases d <;> simp

/-- The crossing step of Ore's theorem, with the pigeonhole run inside a set `E` of gaps. -/
lemma exists_cycle_of_crossing_in {u : V} {m : List V} (hm : m ≠ []) (hp : IsPathList G (u :: m))
    (hnu : ∀ x, G.Adj u x → x ∈ u :: m) (hnv : ∀ x, G.Adj (m.getLast hm) x → x ∈ u :: m)
    (hnadj : ¬ G.Adj u (m.getLast hm)) [DecidableRel G.Adj] (E : Finset ℕ)
    (hSE : ∀ i < m.length, G.Adj u (m.getD i u) → i ∈ E)
    (hTE : ∀ i < m.length, G.Adj (m.getLast hm) ((u :: m).getD i u) → i ∈ E)
    (hdeg : #E < G.degree u + G.degree (m.getLast hm)) :
    ∃ c : List V, IsCycleList G c ∧ c.Perm (u :: m) := by
  set v := m.getLast hm with hv
  set S := (range m.length).filter fun i => G.Adj u (m.getD i u)
  set T := (range m.length).filter fun i => G.Adj v ((u :: m).getD i u)
  have hS : G.degree u ≤ #S := by
    rw [← card_neighborFinset_eq_degree]
    refine (card_le_card (s := G.neighborFinset u) (t := S.image fun i => m.getD i u)
      fun x hx => ?_).trans card_image_le
    rw [mem_neighborFinset] at hx
    have hxm : x ∈ m := by
      rcases List.mem_cons.mp (hnu x hx) with rfl | h
      · exact absurd hx (G.loopless.irrefl _)
      · exact h
    refine mem_image.mpr ⟨m.idxOf x, ?_, ?_⟩
    · simp only [S, mem_filter, mem_range, List.idxOf_lt_length_iff.mpr hxm, true_and]
      rwa [List.getD_eq_getElem _ _ (List.idxOf_lt_length_iff.mpr hxm), List.getElem_idxOf]
    · rw [List.getD_eq_getElem _ _ (List.idxOf_lt_length_iff.mpr hxm), List.getElem_idxOf]
  have hT : G.degree v ≤ #T := by
    rw [← card_neighborFinset_eq_degree]
    refine (card_le_card (s := G.neighborFinset v) (t := T.image fun i => (u :: m).getD i u)
      fun x hx => ?_).trans card_image_le
    rw [mem_neighborFinset] at hx
    have hxl := hnv x hx
    have hlt := List.idxOf_lt_length_iff.mpr hxl
    have hget : (u :: m)[(u :: m).idxOf x] = x := List.getElem_idxOf hlt
    have hne : (u :: m).idxOf x ≠ m.length := by
      intro h
      have hlast : (u :: m)[m.length]'(by simp) = v := by
        rw [hv, ← List.getLast_cons (a := u) hm, List.getLast_eq_getElem]
        simp
      have hxv : x = v := by
        rw [← hlast, ← hget]
        simp only [h]
      exact G.loopless.irrefl _ (hxv ▸ hx)
    refine mem_image.mpr ⟨(u :: m).idxOf x, ?_, ?_⟩
    · simp only [T, mem_filter, mem_range]
      refine ⟨?_, by rwa [List.getD_eq_getElem _ _ hlt, hget]⟩
      simp only [List.length_cons] at hlt
      omega
    · rw [List.getD_eq_getElem _ _ hlt, hget]
  -- pigeonhole inside `E`
  have hcard : 0 < #(S ∩ T) := by
    have h1 := card_union_add_card_inter S T
    have h2 : #(S ∪ T) ≤ #E := by
      refine card_le_card (union_subset (fun i hi => ?_) (fun i hi => ?_))
      · simp only [S, mem_filter, mem_range] at hi
        exact hSE i hi.1 hi.2
      · simp only [T, mem_filter, mem_range] at hi
        exact hTE i hi.1 hi.2
    omega
  obtain ⟨i, hi⟩ := card_pos.mp hcard
  simp only [S, T, mem_inter, mem_filter, mem_range] at hi
  obtain ⟨⟨him, hui⟩, -, hvi⟩ := hi
  -- `i ≠ 0`, else `v ~ u`
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := by
    rcases i with _ | j
    · exact absurd hvi.symm (by simpa using hnadj)
    · exact ⟨j, rfl⟩
  simp only [List.getD_cons_succ] at hvi
  rw [List.getD_eq_getElem _ _ him] at hui
  rw [List.getD_eq_getElem _ _ (by omega)] at hvi
  -- the cycle `u, m[j+1], …, v, m[j], …, m[0]`
  set D := m.drop (j + 1)
  set R := (m.take (j + 1)).reverse
  have hperm : (u :: (D ++ R)).Perm (u :: m) := by
    refine List.Perm.cons u ?_
    refine List.perm_append_comm.trans ((List.Perm.append_right _ (List.reverse_perm _)).trans ?_)
    rw [List.take_append_drop]
  have hDne : D ≠ [] := by simp [D]; omega
  have hRne : R ≠ [] := by simp [R, hm]
  have hchm : m.IsChain G.Adj := hp.2.tail
  refine ⟨u :: (D ++ R), ⟨⟨hperm.nodup_iff.mpr hp.1, ?_⟩, List.cons_ne_nil _ _, ?_⟩, hperm⟩
  · rw [← List.cons_append, List.isChain_append]
    refine ⟨?_, ?_, ?_⟩
    · rw [List.isChain_cons]
      refine ⟨fun y hy => ?_, hchm.drop _⟩
      rw [List.head?_drop, List.getElem?_eq_getElem him, Option.mem_some_iff] at hy
      exact hy ▸ hui
    · exact List.isChain_reverse.mpr ((hchm.take _).imp fun _ _ h => h.symm)
    · intro x hx y hy
      rw [List.getLast?_cons, Option.mem_def] at hx
      have hx' : x = v := by
        rw [List.getLast?_drop, ite_eq_right (by omega), List.getLast?_eq_some_getLast hm] at hx
        simpa [hv] using hx.symm
      rw [List.head?_reverse, List.getLast?_take, ite_eq_right (by omega), Nat.add_sub_cancel,
        List.getElem?_eq_getElem (by omega), Option.some_or, Option.mem_some_iff] at hy
      rw [hx', ← hy]
      exact hvi
  · simp only [List.head_cons]
    rw [List.getLast_cons (by simp [hDne]), List.getLast_append_of_ne_nil _ hRne,
      List.getLast_reverse, List.head_take]
    obtain ⟨a, m', rfl⟩ := List.exists_cons_of_ne_nil hm
    exact (List.isChain_cons_cons.mp hp.2).1.symm

/-- The even numbers below `2n - 1` number at most `n`. -/
lemma card_even_le (n : ℕ) : #((range (2 * n - 1)).filter Even) ≤ n := by
  refine ((card_le_card (t := (range n).image (2 * ·)) fun i hi => ?_).trans card_image_le).trans
    (card_range n).le
  simp only [mem_filter, mem_range] at hi
  obtain ⟨⟨j, rfl⟩, hj⟩ := hi.symm
  exact mem_image.mpr ⟨j, by simp only [mem_range]; omega, by omega⟩

/-- The bipartite crossing step applied to a Hamiltonian path. -/
lemma isHamiltonian_of_path_bip [DecidableRel G.Adj] {c : V → Bool}
    (hc : ∀ x y, G.Adj x y → c x ≠ c y) {n : ℕ} (hV : Fintype.card V = 2 * n) (hn : 2 ≤ n)
    {x : V} {m : List V} (hm : m ≠ []) (hp : IsPathList G (x :: m)) (hall : ∀ z, z ∈ x :: m)
    (hdeg : n + 1 ≤ G.degree x + G.degree (m.getLast hm)) :
    ∃ a, ∃ p : G.Walk a a, p.IsHamiltonianCycle := by
  have hlen : (x :: m).length = Fintype.card V := by
    rw [← List.toFinset_card_of_nodup hp.1]
    congr 1
    ext z
    simp only [List.mem_toFinset, Finset.mem_univ, iff_true]
    exact hall z
  have hmlen : m.length = 2 * n - 1 := by simp at hlen; omega
  have hcol := color_getElem hc hp.2 (by simp)
  have hlast : (x :: m)[m.length]'(by simp) = m.getLast hm := by
    rw [← List.getLast_cons (a := x) hm, List.getLast_eq_getElem]
    simp
  have hcv : c (m.getLast hm) = !c x := by
    rw [← hlast, hcol]
    have : ¬ Even m.length := by rw [hmlen, Nat.not_even_iff_odd]; exact ⟨n - 1, by omega⟩
    simp [this]
  obtain ⟨cy, hcy, hcyperm⟩ : ∃ cy : List V, IsCycleList G cy ∧ cy.Perm (x :: m) := by
    by_cases hxy : G.Adj x (m.getLast hm)
    · refine ⟨x :: m, ⟨hp, List.cons_ne_nil _ _, ?_⟩, List.Perm.refl _⟩
      simpa [List.getLast_cons hm] using hxy.symm
    · refine exists_cycle_of_crossing_in hm hp (fun z _ => hall z) (fun z _ => hall z) hxy
        ((range m.length).filter Even) (fun i hi hadj => ?_) (fun i hi hadj => ?_) ?_
      · rw [List.getD_eq_getElem _ _ hi] at hadj
        have h1 := hc _ _ hadj
        have h2 := hcol (i + 1) (by simp; omega)
        simp only [List.getElem_cons_succ, List.getElem_cons_zero] at h2
        simp only [mem_filter, mem_range]
        refine ⟨hi, ?_⟩
        by_contra hev
        simp only [Nat.even_add_one, hev, not_false_eq_true, ite_true] at h2
        exact h1 h2.symm
      · rw [List.getD_eq_getElem _ _ (by simp; omega)] at hadj
        have h1 := hc _ _ hadj
        have h2 := hcol i (by simp; omega)
        simp only [List.getElem_cons_zero] at h2
        simp only [mem_filter, mem_range]
        refine ⟨hi, ?_⟩
        by_contra hev
        simp only [hev, ite_false] at h2
        exact h1 (hcv.trans h2.symm)
      · have := card_even_le n
        rw [hmlen]
        omega
  have hall' : ∀ z, z ∈ cy := fun z => hcyperm.mem_iff.mpr (hall z)
  exact exists_isHamiltonianCycle_of_cycleList hcy hall' (hcyperm.length_eq ▸ hlen ▸ by omega)

/-- `K_{n,n}` (with `n ≥ 2`), and anything containing it, is Hamiltonian. -/
lemma isHamiltonian_of_complete {c : V → Bool} {n : ℕ} (hn : 2 ≤ n)
    (ht : #(univ.filter fun x => c x = true) = n) (hf : #(univ.filter fun x => c x = false) = n)
    (hG : ∀ x y, c x ≠ c y → G.Adj x y) : G.IsHamiltonian := by
  classical
  intro _
  let et : Fin n ≃ {x // c x = true} :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_subtype]; exact ht)).symm
  let ef : Fin n ≃ {x // c x = false} :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_subtype]; exact hf)).symm
  let f : Fin (2 * n) → V := fun k =>
    if k.val % 2 = 0 then (et ⟨k.val / 2, by omega⟩).1 else (ef ⟨k.val / 2, by omega⟩).1
  have hcf : ∀ k, c (f k) = decide (k.val % 2 = 0) := by
    intro k
    by_cases h : k.val % 2 = 0
    · simp only [f, h, ite_true, decide_true]; exact (et _).2
    · simp only [f, h, ite_false, decide_false]; exact (ef _).2
  have hinj : Function.Injective f := by
    intro a b hab
    have hpar : a.val % 2 = b.val % 2 := by
      have := congrArg c hab
      rw [hcf, hcf] at this
      by_cases ha : a.val % 2 = 0 <;> by_cases hb : b.val % 2 = 0 <;> simp_all
    have hdiv : a.val / 2 = b.val / 2 := by
      by_cases ha : a.val % 2 = 0
      · have hb : b.val % 2 = 0 := hpar ▸ ha
        simp only [f, ha, hb, ite_true] at hab
        have := congrArg Fin.val (et.injective (Subtype.ext hab))
        simpa using this
      · have hb : b.val % 2 ≠ 0 := hpar ▸ ha
        simp only [f, ha, hb, ite_false] at hab
        have := congrArg Fin.val (ef.injective (Subtype.ext hab))
        simpa using this
    exact Fin.ext (by omega)
  have hadj : ∀ a b : Fin (2 * n), a.val % 2 ≠ b.val % 2 → G.Adj (f a) (f b) := by
    intro a b hab
    refine hG _ _ ?_
    rw [hcf, hcf]
    by_cases ha : a.val % 2 = 0 <;> by_cases hb : b.val % 2 = 0 <;> simp_all
  let l := List.ofFn f
  have hlen : l.length = 2 * n := List.length_ofFn
  have hne : l ≠ [] := by
    intro h
    have := congrArg List.length h
    rw [hlen] at this
    simp at this
    omega
  have hcyc : IsCycleList G l := by
    refine ⟨⟨List.nodup_ofFn.mpr hinj, List.isChain_iff_getElem.mpr fun i hi => ?_⟩, hne, ?_⟩
    · simp only [l, List.getElem_ofFn]
      exact hadj _ _ (by simp; omega)
    · rw [List.getLast_eq_getElem, List.head_eq_getElem]
      simp only [l, List.getElem_ofFn]
      exact hadj _ _ (by simp; omega)
  have hall : ∀ z, z ∈ l := by
    intro z
    rw [List.mem_ofFn]
    by_cases hz : c z = true
    · refine ⟨⟨2 * (et.symm ⟨z, hz⟩).val, by omega⟩, ?_⟩
      simp [f]
    · have hz' : c z = false := by simpa using hz
      refine ⟨⟨2 * (ef.symm ⟨z, hz'⟩).val + 1, by omega⟩, ?_⟩
      simp [f, Nat.add_mod, show (2 * (ef.symm ⟨z, hz'⟩).val + 1) / 2 = (ef.symm ⟨z, hz'⟩).val by
        omega]
  exact exists_isHamiltonianCycle_of_cycleList hcyc hall (by omega)

end GraphClassics.BipartiteOre

open GraphClassics.BipartiteOre GraphClassics.BondyChvatal GraphClassics.Ore SimpleGraph in
/-- **Bipartite Bondy–Chvátal lemma**: in a bipartite graph with sides of size `n ≥ 2`, if
`deg u + deg v > n` and `G + uv` is Hamiltonian, then `G` is Hamiltonian. -/
theorem SimpleGraph.isHamiltonian_of_isHamiltonian_sup_edge_bipartite {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {c : V → Bool}
    (hc : ∀ x y, G.Adj x y → c x ≠ c y) {n : ℕ} (hV : Fintype.card V = 2 * n) (hn : 2 ≤ n)
    {u v : V} (huv : u ≠ v) (hdeg : n + 1 ≤ G.degree u + G.degree v)
    (hH : (G ⊔ edge u v).IsHamiltonian) : G.IsHamiltonian := by
  by_cases hadj : G.Adj u v
  · rwa [sup_edge_of_adj G hadj] at hH
  intro hcard
  obtain ⟨a, p, hp⟩ := hH hcard
  have hn4 : 4 ≤ Fintype.card V := by omega
  obtain ⟨hc', hall⟩ := cycleList_of_isHamiltonianCycle hp
  obtain ⟨B, hB, hBperm⟩ := IsCycleList.rotate_to hc' (hall u)
  have hallB : ∀ z, z ∈ u :: B := fun z => hBperm.mem_iff.mpr (hall z)
  have hlen : (u :: B).length = Fintype.card V := by
    rw [← List.toFinset_card_of_nodup hB.1.1]
    congr 1
    ext z
    simp only [List.mem_toFinset, Finset.mem_univ, iff_true]
    exact hallB z
  have huB : u ∉ B := (List.nodup_cons.mp hB.1.1).1
  have hBnd : B.Nodup := (List.nodup_cons.mp hB.1.1).2
  have hBne : B ≠ [] := by rintro rfl; simp at hlen; omega
  have hBchain : B.IsChain G.Adj := isChain_of_not_mem B huB hB.1.2.tail
  obtain ⟨b, B', rfl⟩ := List.exists_cons_of_ne_nil hBne
  have hwrap := hB.2.2
  simp only [List.head_cons, List.getLast_cons_cons] at hwrap
  have hB'len : 2 ≤ B'.length := by simp at hlen; omega
  by_cases hbv : b = v
  · -- the cycle starts `u, v, …`: the path `v, B', u` lies in `G`
    subst hbv
    have hB'ne : B' ≠ [] := by rintro rfl; simp at hB'len
    have hlast' : (b :: B').getLast (List.cons_ne_nil _ _) = B'.getLast hB'ne :=
      List.getLast_cons hB'ne
    have hvB' : b ∉ B' := (List.nodup_cons.mp hBnd).1
    have hlast_ne_v : B'.getLast hB'ne ≠ b := fun h => hvB' (h ▸ List.getLast_mem hB'ne)
    have hpath : IsPathList G (b :: (B' ++ [u])) := by
      refine ⟨?_, ?_⟩
      · have : (b :: (B' ++ [u])).Perm (u :: b :: B') := by
          rw [← List.cons_append]
          exact List.perm_append_singleton _ _
        exact this.nodup_iff.mpr hB.1.1
      · rw [← List.cons_append, List.isChain_append]
        refine ⟨hBchain, List.isChain_singleton _, fun x hx z hz => ?_⟩
        rw [List.getLast?_eq_some_getLast (List.cons_ne_nil _ _), Option.mem_some_iff] at hx
        simp only [List.head?_cons, Option.mem_some_iff] at hz
        subst hx hz
        rw [hlast'] at hwrap ⊢
        exact adj_of_adj_sup' hwrap huv hlast_ne_v
    have hall' : ∀ z, z ∈ b :: (B' ++ [u]) := by
      intro z
      rcases List.mem_cons.mp (hallB z) with h | h
      · simp [h]
      · rcases List.mem_cons.mp h with h | h
        · simp [h]
        · simp [h]
    have hm : B' ++ [u] ≠ [] := by simp
    exact isHamiltonian_of_path_bip hc hV hn hm hpath hall'
      (by rw [List.getLast_append_singleton]; omega)
  · by_cases hlv : (b :: B').getLast (List.cons_ne_nil _ _) = v
    · -- the cycle ends `…, v, u`: the path `u, b, B'` from `u` to `v` lies in `G`
      have hpath : IsPathList G (u :: b :: B') :=
        ⟨hB.1.1, List.isChain_cons_cons.mpr
          ⟨adj_of_adj_sup' (List.isChain_cons_cons.mp hB.1.2).1 hbv huv, hBchain⟩⟩
      exact isHamiltonian_of_path_bip hc hV hn (List.cons_ne_nil _ _) hpath hallB
        (by rw [hlv]; omega)
    · -- the cycle avoids the edge `uv`
      have hcyc : IsCycleList G (u :: b :: B') :=
        ⟨⟨hB.1.1, List.isChain_cons_cons.mpr
          ⟨adj_of_adj_sup' (List.isChain_cons_cons.mp hB.1.2).1 hbv huv, hBchain⟩⟩,
          List.cons_ne_nil _ _, by
            rw [List.getLast_cons (List.cons_ne_nil _ _), List.head_cons]
            exact adj_of_adj_sup' hwrap huv hlv⟩
      exact exists_isHamiltonianCycle_of_cycleList hcyc hallB (hlen ▸ by omega)

namespace GraphClassics.BipartiteOre

open Finset SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

open Classical in
/-- Missing cross edges, as ordered pairs. -/
noncomputable def crossNonEdges (c : V → Bool) (G : SimpleGraph V) : ℕ :=
  #(univ.filter fun p : V × V => c p.1 ≠ c p.2 ∧ ¬ G.Adj p.1 p.2)

open Classical in
lemma isHamiltonian_main (c : V → Bool) {n : ℕ} (hn : 2 ≤ n)
    (ht : #(univ.filter fun x => c x = true) = n) (hf : #(univ.filter fun x => c x = false) = n) :
    ∀ m (G : SimpleGraph V), crossNonEdges c G = m → (∀ x y, G.Adj x y → c x ≠ c y) →
    (∀ x y, c x ≠ c y → ¬ G.Adj x y → n + 1 ≤ G.degree x + G.degree y) → G.IsHamiltonian := by
  have hV : Fintype.card V = 2 * n := by
    rw [← card_univ, ← card_filter_add_card_filter_not (s := univ) (fun x => c x = true)]
    simp only [Bool.not_eq_true]
    omega
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro G hm hc hdeg
    by_cases hstep : ∃ u v, c u ≠ c v ∧ ¬ G.Adj u v
    · obtain ⟨u, v, huv, hnadj⟩ := hstep
      have huv' : u ≠ v := fun h => huv (h ▸ rfl)
      refine G.isHamiltonian_of_isHamiltonian_sup_edge_bipartite hc hV hn huv'
        (hdeg u v huv hnadj) ?_
      have hle : G ≤ G ⊔ edge u v := le_sup_left
      refine ih (crossNonEdges c (G ⊔ edge u v)) ?_ _ rfl ?_ ?_
      · rw [← hm]
        refine card_lt_card ⟨fun p hp => ?_, fun hsub => ?_⟩
        · simp only [mem_filter, mem_univ, true_and] at hp ⊢
          exact ⟨hp.1, fun h' => hp.2 (hle h')⟩
        · have : (u, v) ∈ univ.filter fun p : V × V => c p.1 ≠ c p.2 ∧ ¬ G.Adj p.1 p.2 := by
            simp [huv, hnadj]
          have := hsub this
          have hadj : (G ⊔ edge u v).Adj u v := by
            simp [edge_adj, huv']
          simp only [mem_filter, mem_univ, true_and] at this
          exact this.2 hadj
      · intro x y hxy
        rcases hxy with h | h
        · exact hc x y h
        · rw [edge_adj] at h
          rcases h.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact huv
          · exact huv.symm
      · intro x y hxy hn'
        have := hdeg x y hxy (fun h => hn' (hle h))
        have h1 : G.degree x ≤ (G ⊔ edge u v).degree x := degree_le_of_le hle
        have h2 : G.degree y ≤ (G ⊔ edge u v).degree y := degree_le_of_le hle
        convert this.trans (Nat.add_le_add h1 h2) using 3
    · push Not at hstep
      exact isHamiltonian_of_complete hn ht hf fun x y h => hstep x y h

end GraphClassics.BipartiteOre

open GraphClassics.BipartiteOre Finset in
/-- **Moon–Moser theorem** (1963): a bipartite graph with both sides of size `n ≥ 2`, in which
every two non-adjacent vertices on opposite sides have degree sum greater than `n`, is
Hamiltonian. -/
theorem SimpleGraph.isHamiltonian_of_moonMoser {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (c : V → Bool) (hc : ∀ x y, G.Adj x y → c x ≠ c y)
    {n : ℕ} (hn : 2 ≤ n) (ht : #(univ.filter fun x => c x = true) = n)
    (hf : #(univ.filter fun x => c x = false) = n)
    (hdeg : ∀ x y, c x ≠ c y → ¬ G.Adj x y → n + 1 ≤ G.degree x + G.degree y) :
    G.IsHamiltonian := by
  classical
  exact isHamiltonian_main c hn ht hf _ G rfl hc (by convert hdeg)

open Finset in
/-- **Bipartite Dirac theorem** (Moon–Moser 1963): a bipartite graph with both sides of size
`n ≥ 2` and minimum degree greater than `n / 2` is Hamiltonian. -/
theorem SimpleGraph.isHamiltonian_of_bipartite_dirac {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (c : V → Bool) (hc : ∀ x y, G.Adj x y → c x ≠ c y)
    {n : ℕ} (hn : 2 ≤ n) (ht : #(univ.filter fun x => c x = true) = n)
    (hf : #(univ.filter fun x => c x = false) = n) (hdeg : n < 2 * G.minDegree) :
    G.IsHamiltonian :=
  G.isHamiltonian_of_moonMoser c hc hn ht hf fun x y _ _ => by
    have := G.minDegree_le_degree x
    have := G.minDegree_le_degree y
    omega
