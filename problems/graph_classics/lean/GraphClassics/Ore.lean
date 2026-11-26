import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.List.GetD

/-!
# Ore's theorem and Dirac's theorem

* `SimpleGraph.isHamiltonian_of_ore` (Ore 1960): a graph on `n ≥ 3` vertices in which every two
  distinct non-adjacent vertices have degree sum at least `n` is Hamiltonian.
* `SimpleGraph.isHamiltonian_of_dirac` (Dirac 1952): a graph on `n ≥ 3` vertices with minimum
  degree at least `n / 2` (stated as `n ≤ 2 * minDegree`) is Hamiltonian.

## Proof

Paths and cycles are handled as lists of distinct vertices with consecutive entries adjacent
(a cycle also has its last entry adjacent to its first) and turned into a `Walk` at the end.

The graph is connected: two non-adjacent vertices have neighbourhoods inside the other `n - 2`
vertices of total size at least `n`, so they share a neighbour. Take a longest path
`u = x₀, …, x_{k-1} = v`. Every neighbour of `u` and of `v` lies on it. If `u ~ v` it closes to a
cycle; otherwise `deg u + deg v ≥ n ≥ k` and pigeonhole on the `k - 1` gaps gives `j` with
`u ~ x_{j+1}` and `v ~ x_j`, and `u, x_{j+1}, …, v, x_j, …, x₁` is a cycle on the same vertices.
If a vertex were off that cycle, connectivity gives one adjacent to it, and opening the cycle
there gives a longer path. So the cycle passes through every vertex.
-/

set_option linter.unusedSectionVars false

namespace GraphClassics.Ore

open Finset SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- A list of distinct vertices, consecutive entries adjacent. -/
def IsPathList (G : SimpleGraph V) (l : List V) : Prop := l.Nodup ∧ l.IsChain G.Adj

/-- A path list whose last entry is adjacent to its first. -/
def IsCycleList (G : SimpleGraph V) (l : List V) : Prop :=
  IsPathList G l ∧ ∃ h : l ≠ [], G.Adj (l.getLast h) (l.head h)

lemma IsPathList.reverse {l : List V} (h : IsPathList G l) : IsPathList G l.reverse :=
  ⟨List.nodup_reverse.mpr h.1, List.isChain_reverse.mpr (h.2.imp fun _ _ h => h.symm)⟩

lemma IsPathList.length_le {l : List V} (h : IsPathList G l) : l.length ≤ Fintype.card V := by
  rw [← List.toFinset_card_of_nodup h.1]
  exact card_le_univ _

/-- Opening a cycle at any of its vertices gives a path on the same vertices starting there. -/
lemma IsCycleList.open_at {c : List V} (hc : IsCycleList G c) {y : V} (hy : y ∈ c) :
    ∃ B : List V, IsPathList G (y :: B) ∧ (y :: B).Perm c := by
  obtain ⟨⟨hnd, hch⟩, hne, hwrap⟩ := hc
  obtain ⟨A, B, rfl⟩ := List.append_of_mem hy
  have hperm : (y :: B ++ A).Perm (A ++ y :: B) := List.perm_append_comm
  refine ⟨B ++ A, ⟨?_, ?_⟩, hperm⟩
  · exact hperm.nodup_iff.mpr hnd
  · have hA := hch.left_of_append
    have hB := hch.right_of_append
    rw [← List.cons_append, List.isChain_append]
    refine ⟨hB, hA, fun x hx z hz => ?_⟩
    have hx' : x = (A ++ y :: B).getLast hne := by
      rw [List.getLast?_eq_some_getLast (List.cons_ne_nil y B), Option.mem_some_iff] at hx
      rw [← hx]
      simp
    have hz' : z = (A ++ y :: B).head hne := by
      cases A with
      | nil => simp at hz
      | cons a A => simp_all
    rw [hx', hz']
    exact hwrap

/-- In a longest path every neighbour of the first vertex is on the path. -/
lemma mem_of_adj_head {K : ℕ} (hmax : ∀ l, IsPathList G l → l.length ≤ K) {u : V} {m : List V}
    (hp : IsPathList G (u :: m)) (hK : (u :: m).length = K) {x : V} (hx : G.Adj u x) :
    x ∈ u :: m := by
  by_contra hxm
  have : IsPathList G (x :: u :: m) :=
    ⟨List.nodup_cons.mpr ⟨hxm, hp.1⟩, List.isChain_cons_cons.mpr ⟨hx.symm, hp.2⟩⟩
  have := hmax _ this
  simp only [List.length_cons] at this hK
  omega

/-- The crossing step: a path `u :: m` (ending at `v`, not adjacent to `u`) that contains all
neighbours of both ends, with `deg u + deg v ≥` its length, carries a cycle on the same vertices. -/
lemma exists_cycle_of_crossing {u : V} {m : List V} (hm : m ≠ []) (hp : IsPathList G (u :: m))
    (hnu : ∀ x, G.Adj u x → x ∈ u :: m) (hnv : ∀ x, G.Adj (m.getLast hm) x → x ∈ u :: m)
    (hnadj : ¬ G.Adj u (m.getLast hm))
    (hdeg : (u :: m).length ≤ G.degree u + G.degree (m.getLast hm)) :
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
  -- pigeonhole on the `m.length` gaps
  have hcard : 0 < #(S ∩ T) := by
    have h1 := card_union_add_card_inter S T
    have h2 : #(S ∪ T) ≤ m.length := by
      refine (card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))).trans ?_
      simp
    simp only [List.length_cons] at hdeg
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
        rw [List.getLast?_drop, if_neg (by omega), List.getLast?_eq_some_getLast hm] at hx
        simpa [hv] using hx.symm
      rw [List.head?_reverse, List.getLast?_take, if_neg (by omega), Nat.add_sub_cancel,
        List.getElem?_eq_getElem (by omega), Option.some_or, Option.mem_some_iff] at hy
      rw [hx', ← hy]
      exact hvi
  · simp only [List.head_cons]
    rw [List.getLast_cons (by simp [hDne]), List.getLast_append_of_ne_nil _ hRne,
      List.getLast_reverse, List.head_take]
    obtain ⟨a, m', rfl⟩ := List.exists_cons_of_ne_nil hm
    exact (List.isChain_cons_cons.mp hp.2).1.symm

/-- A cycle list through every vertex, of length at least 3, gives a Hamiltonian cycle. -/
lemma exists_isHamiltonianCycle_of_cycleList {c : List V} (hc : IsCycleList G c)
    (hall : ∀ x, x ∈ c) (h3 : 3 ≤ c.length) :
    ∃ a, ∃ p : G.Walk a a, p.IsHamiltonianCycle := by
  obtain ⟨⟨hnd, hch⟩, hne, hwrap⟩ := hc
  obtain ⟨a, l, rfl⟩ := List.exists_cons_of_ne_nil hne
  have hl : l ≠ [] := by rintro rfl; simp at h3
  have hchain : (l ++ [a]).IsChain G.Adj := by
    rw [List.isChain_append]
    refine ⟨hch.tail, List.isChain_singleton _, fun x hx y hy => ?_⟩
    simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
    rw [List.getLast?_eq_some_getLast hl, Option.mem_def, Option.some.injEq] at hx
    subst hx hy
    simpa [List.getLast_cons hl] using hwrap
  have hne' : l ++ [a] ≠ [] := by simp
  let q := Walk.ofSupport (l ++ [a]) hne' hchain
  have hhead : (l ++ [a]).head hne' = l.head hl := List.head_append_of_ne_nil hl
  have hlast : (l ++ [a]).getLast hne' = a := List.getLast_append_singleton _
  have hadj : G.Adj a (l.head hl) := by
    obtain ⟨b, l', rfl⟩ := List.exists_cons_of_ne_nil hl
    exact (List.isChain_cons_cons.mp hch).1
  let p : G.Walk a a := .cons hadj (q.copy hhead hlast)
  have hsupp : p.support.tail = l ++ [a] := by simp [p, q]
  refine ⟨a, p, ?_⟩
  have hcount : ∀ x, (l ++ [a]).count x = 1 := by
    intro x
    have hperm : (l ++ [a]).Perm (a :: l) := List.perm_append_singleton _ _
    rw [hperm.count_eq]
    exact List.count_eq_one_of_mem hnd (hall x)
  rw [Walk.isHamiltonianCycle_iff_isCycle_and_support_count_tail_eq_one]
  refine ⟨?_, fun x => hsupp ▸ hcount x⟩
  rw [Walk.isCycle_iff_isPath_tail_and_le_length]
  refine ⟨?_, ?_⟩
  · rw [Walk.isPath_def, Walk.support_tail_of_not_nil _ (by simp [p]), hsupp]
    exact (List.perm_append_singleton _ _).nodup_iff.mpr hnd
  · simp only [p, Walk.length_cons, Walk.length_copy, q, Walk.length_ofSupport]
    simp only [List.length_cons, List.length_append] at h3 ⊢
    omega

/-- Under Ore's condition, two distinct non-adjacent vertices have a common neighbour. -/
lemma exists_common_neighbor (hore : ∀ u v, u ≠ v → ¬ G.Adj u v →
    Fintype.card V ≤ G.degree u + G.degree v) {u v : V} (huv : u ≠ v) (hn : ¬ G.Adj u v) :
    ∃ x, G.Adj u x ∧ G.Adj v x := by
  by_contra! h
  have hdisj : Disjoint (G.neighborFinset u) (G.neighborFinset v) :=
    Finset.disjoint_left.mpr fun x hu hv => h x ((mem_neighborFinset _ _ _).mp hu)
      ((mem_neighborFinset _ _ _).mp hv)
  have hsub : G.neighborFinset u ∪ G.neighborFinset v ⊆ (univ.erase u).erase v := by
    intro x hx
    simp only [mem_union, mem_neighborFinset] at hx
    simp only [mem_erase, mem_univ, and_true]
    rcases hx with hx | hx
    · exact ⟨fun h => hn (h ▸ hx), hx.ne.symm⟩
    · exact ⟨hx.ne.symm, fun h => hn (h ▸ hx.symm)⟩
  have := card_le_card hsub
  rw [card_union_of_disjoint hdisj, card_neighborFinset_eq_degree, card_neighborFinset_eq_degree,
    card_erase_of_mem (mem_erase.mpr ⟨huv.symm, mem_univ _⟩), card_erase_of_mem (mem_univ _),
    card_univ] at this
  have := hore u v huv hn
  have : 2 ≤ Fintype.card V := Fintype.one_lt_card_iff.mpr ⟨u, v, huv⟩
  omega

lemma preconnected_of_ore (hore : ∀ u v, u ≠ v → ¬ G.Adj u v →
    Fintype.card V ≤ G.degree u + G.degree v) : G.Preconnected := by
  intro u v
  by_cases huv : u = v
  · exact huv ▸ Reachable.refl _
  by_cases ha : G.Adj u v
  · exact ha.reachable
  obtain ⟨x, hux, hvx⟩ := exists_common_neighbor hore huv ha
  exact hux.reachable.trans hvx.reachable.symm

end GraphClassics.Ore

open GraphClassics.Ore Finset in
/-- **Ore's theorem** (1960): a graph on `n ≥ 3` vertices in which every two distinct non-adjacent
vertices have degree sum at least `n` is Hamiltonian. -/
theorem SimpleGraph.isHamiltonian_of_ore {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hn : 3 ≤ Fintype.card V)
    (hore : ∀ u v, u ≠ v → ¬ G.Adj u v → Fintype.card V ≤ G.degree u + G.degree v) :
    G.IsHamiltonian := by
  intro _
  have hconn := preconnected_of_ore hore
  -- a longest path list
  let P : ℕ → Prop := fun k => ∃ l : List V, IsPathList G l ∧ l.length = k
  have : DecidablePred P := Classical.decPred P
  have hbound : ∀ l, IsPathList G l → l.length ≤ Fintype.card V := fun l hl => hl.length_le
  -- some edge exists, so some path has 2 vertices
  obtain ⟨a, b, hab⟩ : ∃ a b : V, G.Adj a b := by
    obtain ⟨a, b, hne⟩ := Fintype.exists_pair_of_one_lt_card (by omega : 1 < Fintype.card V)
    obtain ⟨p⟩ := hconn a b
    cases p with
    | nil => exact absurd rfl hne
    | cons h _ => exact ⟨_, _, h⟩
  have hP2 : P 2 := ⟨[a, b], ⟨by simp [hab.ne], by simp [hab]⟩, rfl⟩
  obtain ⟨l, hl, hlK⟩ : P (Nat.findGreatest P (Fintype.card V)) :=
    Nat.findGreatest_spec (by omega) hP2
  set K := Nat.findGreatest P (Fintype.card V)
  have hmax : ∀ l', IsPathList G l' → l'.length ≤ K :=
    fun l' hl' => Nat.le_findGreatest (hbound l' hl') ⟨l', hl', rfl⟩
  have hK2 : 2 ≤ K := Nat.le_findGreatest (by omega) hP2
  obtain ⟨u, m, rfl⟩ := List.exists_cons_of_ne_nil (by rintro rfl; simp at hlK; omega : l ≠ [])
  have hm : m ≠ [] := by rintro rfl; simp at hlK; omega
  set v := m.getLast hm
  have hnu : ∀ x, G.Adj u x → x ∈ u :: m := fun x hx => mem_of_adj_head hmax hl hlK hx
  have hnv : ∀ x, G.Adj v x → x ∈ u :: m := by
    intro x hx
    have hrev := hl.reverse
    have hrev' : (u :: m).reverse = v :: (u :: m).reverse.tail := by
      have hne : (u :: m).reverse ≠ [] := by simp
      conv_lhs => rw [← List.cons_head_tail hne]
      congr 1
      rw [List.head_reverse, List.getLast_cons hm]
    rw [hrev'] at hrev
    have := mem_of_adj_head hmax hrev (by rw [← hrev', List.length_reverse, hlK]) hx
    rw [← hrev', List.mem_reverse] at this
    exact this
  -- a cycle on the vertices of the longest path
  obtain ⟨c, hc, hcperm⟩ : ∃ c : List V, IsCycleList G c ∧ c.Perm (u :: m) := by
    by_cases huv : G.Adj u v
    · refine ⟨u :: m, ⟨hl, List.cons_ne_nil _ _, ?_⟩, List.Perm.refl _⟩
      simpa [List.getLast_cons hm] using huv.symm
    · refine exists_cycle_of_crossing hm hl hnu hnv huv ?_
      have huv' : u ≠ v := by
        intro h
        have : v ∈ m := List.getLast_mem hm
        exact (List.nodup_cons.mp hl.1).1 (h ▸ this)
      have := hore u v huv' huv
      have := hbound _ hl
      change (u :: m).length ≤ G.degree u + G.degree v
      omega
  -- the cycle passes through every vertex
  have hall : ∀ x, x ∈ c := by
    by_contra! hx
    obtain ⟨w, hw⟩ := hx
    obtain ⟨y, hy⟩ : ∃ y, y ∈ c := ⟨u, hcperm.mem_iff.mpr (List.mem_cons_self ..)⟩
    obtain ⟨p⟩ := hconn w y
    obtain ⟨d, -, hd1, hd2⟩ := p.exists_boundary_dart {x | x ∉ c} hw (by simpa using hy)
    simp only [Set.mem_ofPred_eq, not_not] at hd1 hd2
    obtain ⟨B, hB, hBperm⟩ := hc.open_at hd2
    have hext : IsPathList G (d.fst :: d.snd :: B) :=
      ⟨List.nodup_cons.mpr ⟨fun h => hd1 (hBperm.mem_iff.mp h), hB.1⟩,
        List.isChain_cons_cons.mpr ⟨d.adj, hB.2⟩⟩
    have h1 := hmax _ hext
    have h2 := (hBperm.trans hcperm).length_eq
    simp only [List.length_cons] at h1 h2 hlK
    omega
  have hlen : c.length = Fintype.card V := by
    rw [← List.toFinset_card_of_nodup hc.1.1]
    congr 1
    ext x
    simp [hall x]
  exact exists_isHamiltonianCycle_of_cycleList hc hall (hlen ▸ hn)

/-- **Dirac's theorem** (1952): a graph on `n ≥ 3` vertices with minimum degree at least `n / 2`
is Hamiltonian. -/
theorem SimpleGraph.isHamiltonian_of_dirac {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hn : 3 ≤ Fintype.card V)
    (hdeg : Fintype.card V ≤ 2 * G.minDegree) : G.IsHamiltonian :=
  G.isHamiltonian_of_ore hn fun u v _ _ => by
    have := G.minDegree_le_degree u
    have := G.minDegree_le_degree v
    omega
