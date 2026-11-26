import GraphClassics.Ore

/-!
# Dirac's long path and long cycle theorem

For a finite graph with minimum degree `δ` (Dirac 1952):

* `SimpleGraph.exists_isPath_minDegree_le_length`: there is a path with at least `δ` edges.
* `SimpleGraph.exists_isCycle_minDegree_lt_length`: if `δ ≥ 2`, there is a cycle with at least
  `δ + 1` edges.

## Proof

Take a longest path `u = x₀, x₁, …, x_{K-1}` (as a vertex list). Every neighbour of `u` lies on
it, at a position `≥ 1`, so the path has at least `δ` more vertices after `u`. If `x_j` is the
neighbour of `u` furthest along, then `j ≥ δ`, and `x₀ … x_j` closes into a cycle of length
`j + 1 ≥ δ + 1`.
-/

set_option linter.unusedSectionVars false

namespace GraphClassics.DiracCycle

open Finset SimpleGraph GraphClassics.Ore

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- A cycle list with at least three vertices gives a `Walk` cycle of the same length. -/
lemma exists_isCycle_of_cycleList {c : List V} (hc : IsCycleList G c) (h3 : 3 ≤ c.length) :
    ∃ a, ∃ p : G.Walk a a, p.IsCycle ∧ p.length = c.length := by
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
  have hlen : p.length = (a :: l).length := by
    simp only [p, Walk.length_cons, Walk.length_copy, q, Walk.length_ofSupport]
    simp only [List.length_cons, List.length_append, List.length_nil] at h3 ⊢
    omega
  refine ⟨a, p, ?_, hlen⟩
  rw [Walk.isCycle_iff_isPath_tail_and_le_length]
  refine ⟨?_, by omega⟩
  rw [Walk.isPath_def, Walk.support_tail_of_not_nil _ (by simp [p]), hsupp]
  exact (List.perm_append_singleton _ _).nodup_iff.mpr hnd

/-- A longest path list exists. -/
lemma exists_longest [Nonempty V] :
    ∃ l : List V, IsPathList G l ∧ l ≠ [] ∧ ∀ l', IsPathList G l' → l'.length ≤ l.length := by
  classical
  let P : ℕ → Prop := fun n => ∃ l : List V, IsPathList G l ∧ l.length = n
  have hbound : ∀ l, IsPathList G l → l.length ≤ Fintype.card V := fun l hl => hl.length_le
  obtain ⟨x⟩ := ‹Nonempty V›
  have hP1 : P 1 := ⟨[x], ⟨by simp, by simp⟩, rfl⟩
  have h1card : 1 ≤ Fintype.card V := hbound _ hP1.choose_spec.1 |>.trans' hP1.choose_spec.2.ge
  obtain ⟨l, hl, hlK⟩ : P (Nat.findGreatest P (Fintype.card V)) :=
    Nat.findGreatest_spec h1card hP1
  have hK1 : 1 ≤ Nat.findGreatest P (Fintype.card V) := Nat.le_findGreatest h1card hP1
  refine ⟨l, hl, ?_, fun l' hl' => hlK ▸ Nat.le_findGreatest (hbound l' hl') ⟨l', hl', rfl⟩⟩
  rintro rfl
  simp at hlK
  omega

/-- On a longest path `u :: m`, the neighbours of `u` occupy positions `1, …, j` with
`deg u ≤ j`, and `u` is adjacent to the vertex at position `j`. -/
lemma exists_far_neighbor {u : V} {m : List V} (hl : IsPathList G (u :: m))
    (hmax : ∀ l', IsPathList G l' → l'.length ≤ (u :: m).length) (hdeg : 0 < G.degree u) :
    ∃ j, ∃ hj : j < (u :: m).length, G.Adj u ((u :: m)[j]) ∧ G.degree u ≤ j := by
  classical
  have hnb : ∀ x, G.Adj u x → x ∈ u :: m := fun x hx => mem_of_adj_head hmax hl rfl hx
  set L := u :: m
  let P : ℕ → Prop := fun i => ∃ h : i < L.length, G.Adj u L[i]
  obtain ⟨x0, hx0⟩ := (G.degree_pos_iff_exists_adj u).mp hdeg
  obtain ⟨i0, hi0, hx0i⟩ := List.mem_iff_getElem.mp (hnb x0 hx0)
  have hPi0 : P i0 := ⟨hi0, hx0i ▸ hx0⟩
  set j := Nat.findGreatest P L.length
  obtain ⟨hj, hadj⟩ : P j := Nat.findGreatest_spec hi0.le hPi0
  refine ⟨j, hj, hadj, ?_⟩
  -- every neighbour sits at some position in `1, …, j`
  have hsub : G.neighborFinset u ⊆ (Icc 1 j).image fun i => L.getD i u := by
    intro x hx
    rw [mem_neighborFinset] at hx
    obtain ⟨i, hi, hxi⟩ := List.mem_iff_getElem.mp (hnb x hx)
    have hPi : P i := ⟨hi, hxi ▸ hx⟩
    have hij : i ≤ j := Nat.le_findGreatest hi.le hPi
    have hi1 : 1 ≤ i := by
      rcases Nat.eq_zero_or_pos i with rfl | h
      · exact absurd (hxi ▸ hx : G.Adj u L[0]) (by simp [L])
      · exact h
    refine mem_image.mpr ⟨i, mem_Icc.mpr ⟨hi1, hij⟩, ?_⟩
    rw [List.getD_eq_getElem _ _ hi, hxi]
  rw [← card_neighborFinset_eq_degree]
  exact (card_le_card hsub).trans (card_image_le.trans (by simp))

end GraphClassics.DiracCycle

open GraphClassics.DiracCycle GraphClassics.Ore Finset in
/-- **Dirac** (1952): a finite graph with minimum degree `δ` has a path with at least `δ` edges. -/
theorem SimpleGraph.exists_isPath_minDegree_le_length {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∃ u v, ∃ p : G.Walk u v, p.IsPath ∧ G.minDegree ≤ p.length := by
  obtain ⟨l, hl, hne, hmax⟩ := exists_longest (G := G)
  obtain ⟨u, m, rfl⟩ := List.exists_cons_of_ne_nil hne
  refine ⟨_, _, Walk.ofSupport (u :: m) hne hl.2, ?_, ?_⟩
  · rw [Walk.isPath_def, Walk.support_ofSupport]; exact hl.1
  · rw [Walk.length_ofSupport]
    rcases Nat.eq_zero_or_pos (G.degree u) with h0 | hpos
    · have := G.minDegree_le_degree u; omega
    obtain ⟨j, hj, -, hdj⟩ := exists_far_neighbor hl hmax hpos
    have := G.minDegree_le_degree u
    simp only [List.length_cons] at hj ⊢
    omega

open GraphClassics.DiracCycle GraphClassics.Ore Finset in
/-- **Dirac** (1952): a finite graph with minimum degree `δ ≥ 2` has a cycle with at least
`δ + 1` edges. -/
theorem SimpleGraph.exists_isCycle_minDegree_lt_length {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] (h2 : 2 ≤ G.minDegree) :
    ∃ a, ∃ p : G.Walk a a, p.IsCycle ∧ G.minDegree < p.length := by
  obtain ⟨l, hl, hne, hmax⟩ := exists_longest (G := G)
  obtain ⟨u, m, rfl⟩ := List.exists_cons_of_ne_nil hne
  have hdu := G.minDegree_le_degree u
  obtain ⟨j, hj, hadj, hdj⟩ := exists_far_neighbor hl hmax (by omega)
  set c := (u :: m).take (j + 1)
  have hj' : j < m.length + 1 := by simpa using hj
  have hclen : c.length = j + 1 := by simp [c, List.length_take]; omega
  have hcne : c ≠ [] := by rw [← List.length_pos_iff]; omega
  have hcyc : IsCycleList G c := by
    refine ⟨⟨hl.1.sublist (List.take_sublist _ _), hl.2.take _⟩, hcne, ?_⟩
    have hlast : c.getLast hcne = (u :: m)[j] := by
      rw [List.getLast_eq_getElem]
      simp only [c, List.getElem_take, List.length_take, List.length_cons]
      congr 1
      omega
    have hhead : c.head hcne = u := by simp [c]
    rw [hlast, hhead]
    exact hadj.symm
  obtain ⟨a, p, hp, hplen⟩ := exists_isCycle_of_cycleList hcyc (by omega)
  exact ⟨a, p, hp, by omega⟩
