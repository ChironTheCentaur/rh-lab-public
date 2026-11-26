import GraphClassics.Ore
import Mathlib.Data.Fintype.Option

/-!
# Ore's condition for a Hamiltonian path

A graph on `n ≥ 1` vertices in which every two distinct non-adjacent vertices have degree sum at
least `n - 1` has a Hamiltonian path (Ore 1961): `SimpleGraph.exists_isHamiltonian_walk_of_ore`.
Dirac's analogue with minimum degree at least `(n - 1) / 2` is a special case:
`SimpleGraph.exists_isHamiltonian_walk_of_dirac`.

## Proof

Add a vertex adjacent to every vertex. The new graph has `n + 1` vertices and satisfies Ore's
condition for `n + 1`, so it has a Hamiltonian cycle (`SimpleGraph.isHamiltonian_of_ore`); deleting
the new vertex from that cycle leaves a Hamiltonian path of the original graph.
-/

open Finset

namespace GraphClassics.OrePath

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `G` with one extra vertex `none` adjacent to every vertex. -/
def cone (G : SimpleGraph V) : SimpleGraph (Option V) where
  Adj x y := match x, y with
    | some a, some b => G.Adj a b
    | none, some _ => True
    | some _, none => True
    | none, none => False
  symm := ⟨fun x y h => by
    match x, y with
    | some a, some b => exact SimpleGraph.Adj.symm (G := G) h
    | none, some _ => trivial
    | some _, none => trivial
    | none, none => exact h.elim⟩
  loopless := ⟨fun x h => by
    match x with
    | some a => exact G.loopless.irrefl a h
    | none => exact h⟩

instance (G : SimpleGraph V) [DecidableRel G.Adj] : DecidableRel (cone G).Adj := fun x y =>
  match x, y with
  | some a, some b => inferInstanceAs (Decidable (G.Adj a b))
  | none, some _ => isTrue trivial
  | some _, none => isTrue trivial
  | none, none => isFalse id

lemma degree_cone_some (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) :
    (cone G).degree (some u) = G.degree u + 1 := by
  have : (cone G).neighborFinset (some u) =
      insert none ((G.neighborFinset u).map Function.Embedding.some) := by
    ext x
    rcases x with _ | v
    · simp only [SimpleGraph.mem_neighborFinset, mem_insert, true_or, iff_true]
      exact trivial
    · simp only [SimpleGraph.mem_neighborFinset, mem_insert, reduceCtorEq, false_or, mem_map,
        Function.Embedding.some_apply, Option.some.injEq, exists_eq_right]
      rfl
  rw [← SimpleGraph.card_neighborFinset_eq_degree, this, card_insert_of_notMem (by simp),
    card_map, SimpleGraph.card_neighborFinset_eq_degree]

omit [Fintype V] [DecidableEq V] in
lemma exists_map_some {L : List (Option V)} (h : none ∉ L) : ∃ l : List V, L = l.map some := by
  induction L with
  | nil => exact ⟨[], rfl⟩
  | cons x L ih =>
    obtain ⟨l, rfl⟩ := ih fun hm => h (List.mem_cons_of_mem _ hm)
    rcases x with _ | a
    · exact absurd List.mem_cons_self h
    · exact ⟨a :: l, rfl⟩

end GraphClassics.OrePath

open GraphClassics.OrePath in
/-- **Ore (1961)**: if every two distinct non-adjacent vertices have degree sum at least `n - 1`,
the graph has a Hamiltonian path. -/
theorem SimpleGraph.exists_isHamiltonian_walk_of_ore {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hore : ∀ u v, u ≠ v → ¬ G.Adj u v → Fintype.card V ≤ G.degree u + G.degree v + 1) :
    ∃ a b, ∃ p : G.Walk a b, p.IsHamiltonian := by
  rcases Nat.lt_or_ge (Fintype.card V) 2 with hn | hn
  · -- a single vertex
    obtain ⟨a⟩ := ‹Nonempty V›
    refine ⟨a, a, Walk.nil, fun x => ?_⟩
    have : x = a := Fintype.card_le_one_iff.1 (by omega) x a
    simp [this]
  -- the cone is Hamiltonian
  have hcone : (cone G).IsHamiltonian := by
    refine (cone G).isHamiltonian_of_ore (by rw [Fintype.card_option]; omega) ?_
    intro x y hxy hadj
    rw [Fintype.card_option]
    rcases x with _ | u <;> rcases y with _ | v
    · exact absurd rfl hxy
    · exact absurd trivial hadj
    · exact absurd trivial hadj
    · rw [degree_cone_some, degree_cone_some]
      have := hore u v (fun h => hxy (h ▸ rfl)) hadj
      omega
  have : Nontrivial (Option V) := by
    obtain ⟨a⟩ := ‹Nonempty V›
    exact ⟨⟨none, some a, by simp⟩⟩
  obtain ⟨p, hp⟩ := hcone.exists_isHamiltonianCycle none
  -- the support of the cycle after its first vertex ends in `none` and has no other `none`
  set L := p.tail.support with hL
  have hnd : L.Nodup := by
    rw [hL, Walk.support_tail_of_not_nil _ hp.isCycle.not_nil]
    exact hp.isCycle.support_nodup
  have hmemL : ∀ x, x ∈ L := fun x => hp.isHamiltonian_tail.mem_support x
  have hLne : L ≠ [] := by simp [hL]
  have hlast : L.getLast hLne = none := by simp [hL]
  set L' := L.dropLast with hL'
  have hsplit : L = L' ++ [none] := by
    rw [hL', ← hlast, List.dropLast_append_getLast]
  have hnd' : (L' ++ [none]).Nodup := hsplit ▸ hnd
  have hnone : none ∉ L' := fun hm =>
    List.disjoint_of_nodup_append hnd' hm (List.mem_singleton_self _)
  obtain ⟨l, hl⟩ := exists_map_some hnone
  have hchainL : L.IsChain (cone G).Adj := p.tail.isChain_adj_support
  have hchainL' : L'.IsChain (cone G).Adj := by
    rw [hsplit] at hchainL
    exact (List.isChain_append.1 hchainL).1
  have hchain : l.IsChain G.Adj := by
    rw [hl, List.isChain_map] at hchainL'
    exact hchainL'
  have hndl : l.Nodup := by
    have := (List.nodup_append.1 hnd').1
    rw [hl] at this
    exact (List.nodup_map_iff (Option.some_injective _)).1 this
  have hmeml : ∀ v, v ∈ l := by
    intro v
    have := hmemL (some v)
    rw [hsplit, List.mem_append, hl] at this
    rcases this with h | h
    · simpa using h
    · simp at h
  have hcountl : ∀ v, l.count v = 1 := fun v => List.count_eq_one_of_mem hndl (hmeml v)
  have hlne : l ≠ [] := by
    obtain ⟨a⟩ := ‹Nonempty V›
    intro h
    have := hcountl a
    simp [h] at this
  refine ⟨_, _, Walk.ofSupport l hlne hchain, fun v => ?_⟩
  rw [Walk.support_ofSupport]
  exact hcountl v

/-- **Dirac's condition for a Hamiltonian path**: minimum degree at least `(n - 1) / 2`, stated as
`n ≤ 2 δ + 1`. -/
theorem SimpleGraph.exists_isHamiltonian_walk_of_dirac {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : Fintype.card V ≤ 2 * G.minDegree + 1) :
    ∃ a b, ∃ p : G.Walk a b, p.IsHamiltonian :=
  G.exists_isHamiltonian_walk_of_ore fun u v _ _ => by
    have := G.minDegree_le_degree u
    have := G.minDegree_le_degree v
    omega
