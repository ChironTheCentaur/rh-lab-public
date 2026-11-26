import GraphClassics.ChvatalErdos
import GraphClassics.OrePath

/-!
# The Chvátal–Erdős condition for a Hamiltonian path

A graph whose independence number is at most one more than its connectivity has a Hamiltonian path
(Chvátal–Erdős 1972): `SimpleGraph.exists_isHamiltonian_walk_of_independence_le_connectivity_add_one`,
and the same with Mathlib's `indepNum`.

## Proof

Add a vertex adjacent to every vertex (`GraphClassics.OrePath.cone`). This raises the connectivity
by one and leaves the independence number unchanged (an independent set through the new vertex is
just that vertex), so the cone is Hamiltonian by Chvátal–Erdős; deleting the new vertex from the
cycle leaves a Hamiltonian path.
-/

open Finset GraphClassics.Menger GraphClassics.OrePath

namespace GraphClassics.ChvatalErdosPath

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A Hamiltonian cycle of the cone gives a Hamiltonian path (as in Ore's path form). -/
lemma exists_isHamiltonian_walk_of_cone [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hcone : (cone G).IsHamiltonian) : ∃ a b, ∃ p : G.Walk a b, p.IsHamiltonian := by
  have : Nontrivial (Option V) := by
    obtain ⟨a⟩ := ‹Nonempty V›
    exact ⟨⟨none, some a, by simp⟩⟩
  obtain ⟨p, hp⟩ := hcone.exists_isHamiltonianCycle none
  -- the support of the cycle after its first vertex ends in `none` and has no other `none`
  set L := p.tail.support with hL
  have hnd : L.Nodup := by
    rw [hL, SimpleGraph.Walk.support_tail_of_not_nil _ hp.isCycle.not_nil]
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
  refine ⟨_, _, SimpleGraph.Walk.ofSupport l hlne hchain, fun v => ?_⟩
  rw [SimpleGraph.Walk.support_ofSupport]
  exact hcountl v

/-- The cone of a graph satisfying the separator condition for `k` satisfies it for `k + 1`. -/
lemma separates_cone {G : SimpleGraph V} {k : ℕ}
    (h : ∀ (s t : V) (S : Finset V), s ≠ t → s ∉ S → t ∉ S → Separates G {s} {t} S → k ≤ #S) :
    ∀ (s t : Option V) (S : Finset (Option V)), s ≠ t → s ∉ S → t ∉ S →
      Separates (cone G) {s} {t} S → k + 1 ≤ #S := by
  intro s t S hst hs ht hS
  -- an edge `s t` would be a path avoiding `S`
  have hedge : ¬ (cone G).Adj s t := fun hadj => by
    obtain ⟨v, hv, hvS⟩ := hS [s, t] ⟨by simpa using hst,
      List.IsChain.cons_cons hadj (List.isChain_singleton _), by simp, by simp, by simp⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl
    exacts [hs hvS, ht hvS]
  rcases s with _ | a
  · rcases t with _ | b
    · exact absurd rfl hst
    · exact absurd trivial hedge
  rcases t with _ | b
  · exact absurd trivial hedge
  have hab : a ≠ b := fun e => hst (e ▸ rfl)
  -- the new vertex is in `S`, or `a, none, b` avoids it
  have hnone : none ∈ S := by
    by_contra hn
    obtain ⟨v, hv, hvS⟩ := hS [some a, none, some b] ⟨by simp [hab],
      List.IsChain.cons_cons trivial (List.IsChain.cons_cons trivial (List.isChain_singleton _)),
      by simp, by simp, by simp⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl
    exacts [hs hvS, hn hvS, ht hvS]
  -- the rest of `S` separates `a` from `b` in `G`
  set S0 := univ.filter fun v => some v ∈ S
  have hsub : insert none (S0.map Function.Embedding.some) ⊆ S := by
    intro x hx
    rcases mem_insert.1 hx with rfl | hx
    · exact hnone
    · obtain ⟨v, hv, rfl⟩ := mem_map.1 hx
      exact (mem_filter.1 hv).2
  have hcard : #(insert none (S0.map Function.Embedding.some)) = #S0 + 1 := by
    rw [card_insert_of_notMem (by simp), card_map]
  have hk := h a b S0 hab (fun h' => hs (mem_filter.1 h').2) (fun h' => ht (mem_filter.1 h').2)
    fun p hp => by
      obtain ⟨hnd, hch, hne, hpa, hpb⟩ := hp
      obtain ⟨v, hv, hvS⟩ := hS (p.map some)
        ⟨(List.nodup_map_iff (Option.some_injective _)).2 hnd, (List.isChain_map _).2 hch,
          by simpa using hne, by simpa [List.head_map] using hpa,
          by simpa [List.getLast_map] using hpb⟩
      obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hv
      exact ⟨w, hw, mem_filter.2 ⟨mem_univ _, hvS⟩⟩
  have := card_le_card hsub
  omega

/-- Independent sets of the cone are no larger than those of `G`, or have one vertex. -/
lemma indep_cone {G : SimpleGraph V} {k : ℕ}
    (hα : ∀ I : Finset V, (∀ a ∈ I, ∀ b ∈ I, a ≠ b → ¬ G.Adj a b) → #I ≤ k + 1) :
    ∀ I : Finset (Option V), (∀ a ∈ I, ∀ b ∈ I, a ≠ b → ¬ (cone G).Adj a b) → #I ≤ k + 1 := by
  intro I hI
  by_cases hn : none ∈ I
  · have hsub : I ⊆ {none} := by
      intro x hx
      rcases x with _ | v
      · exact mem_singleton_self _
      · exact (hI none hn (some v) hx (by simp) trivial).elim
    have := card_le_card hsub
    rw [card_singleton] at this
    omega
  · set I0 := univ.filter fun v => some v ∈ I
    have hsub : I ⊆ I0.map Function.Embedding.some := by
      intro x hx
      rcases x with _ | v
      · exact absurd hx hn
      · exact mem_map.2 ⟨v, mem_filter.2 ⟨mem_univ _, hx⟩, rfl⟩
    have := card_le_card hsub
    rw [card_map] at this
    exact this.trans (hα I0 fun a ha b hb hab =>
      hI (some a) (mem_filter.1 ha).2 (some b) (mem_filter.1 hb).2 (by simpa using hab))

end GraphClassics.ChvatalErdosPath

open GraphClassics.ChvatalErdosPath in
/-- **Chvátal–Erdős (1972), path form**: if every independent set has at most `k + 1` vertices
and the graph is `k`-connected (more than `k` vertices, and no set of fewer than `k` vertices
separates two vertices outside it), the graph has a Hamiltonian path. -/
theorem SimpleGraph.exists_isHamiltonian_walk_of_independence_le_connectivity_add_one {V : Type*}
    [Fintype V] [DecidableEq V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ}
    (hkn : k < Fintype.card V)
    (h : ∀ (s t : V) (S : Finset V), s ≠ t → s ∉ S → t ∉ S → Separates G {s} {t} S → k ≤ #S)
    (hα : ∀ I : Finset V, (∀ a ∈ I, ∀ b ∈ I, a ≠ b → ¬ G.Adj a b) → #I ≤ k + 1) :
    ∃ a b, ∃ p : G.Walk a b, p.IsHamiltonian := by
  rcases Nat.lt_or_ge (Fintype.card V) 2 with hn | hn
  · obtain ⟨a⟩ := ‹Nonempty V›
    refine ⟨a, a, SimpleGraph.Walk.nil, fun x => ?_⟩
    have : x = a := Fintype.card_le_one_iff.1 (by omega) x a
    simp [this]
  exact exists_isHamiltonian_walk_of_cone G
    ((cone G).isHamiltonian_of_independence_le_connectivity (k := k + 1)
      (by rw [Fintype.card_option]; omega) (by rw [Fintype.card_option]; omega)
      (separates_cone h) (indep_cone hα))

/-- **Chvátal–Erdős, path form** with Mathlib's independence number: `G.indepNum ≤ k + 1`. -/
theorem SimpleGraph.exists_isHamiltonian_walk_of_indepNum_le_connectivity_add_one {V : Type*}
    [Fintype V] [DecidableEq V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ}
    (hkn : k < Fintype.card V)
    (h : ∀ (s t : V) (S : Finset V), s ≠ t → s ∉ S → t ∉ S →
      GraphClassics.Menger.Separates G {s} {t} S → k ≤ #S)
    (hα : G.indepNum ≤ k + 1) : ∃ a b, ∃ p : G.Walk a b, p.IsHamiltonian :=
  G.exists_isHamiltonian_walk_of_independence_le_connectivity_add_one hkn h fun _ hI =>
    (SimpleGraph.IsIndepSet.card_le_indepNum fun a ha b hb hab => hI a ha b hb hab).trans hα
