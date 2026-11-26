import Mathlib.Combinatorics.SimpleGraph.Hamiltonian

/-!
# A cyclic vertex list through every vertex gives a Hamiltonian cycle

`exists_isHamiltonianCycle_of_cycleList` and the two definitions it uses are copied from
`problems/graph_classics/lean/GraphClassics/Ore.lean` (same Mathlib rev 49fd9dee), so that this package
does not depend on graph_classics.
-/

namespace Six78.Hamilton

open SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- A list of distinct vertices, consecutive entries adjacent. -/
def IsPathList (G : SimpleGraph V) (l : List V) : Prop := l.Nodup ∧ l.IsChain G.Adj

/-- A path list whose last entry is adjacent to its first. -/
def IsCycleList (G : SimpleGraph V) (l : List V) : Prop :=
  IsPathList G l ∧ ∃ h : l ≠ [], G.Adj (l.getLast h) (l.head h)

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

end Six78.Hamilton
