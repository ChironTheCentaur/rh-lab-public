import GraphClassics.BondyChvatal
import GraphClassics.OrePath

/-!
# Ore's theorem for Hamiltonian-connected graphs

If every two distinct non-adjacent vertices of a graph on `n` vertices have degree sum at least
`n + 1`, then any two distinct vertices `x`, `y` are the ends of a Hamiltonian path (Ore 1963):
`SimpleGraph.exists_isHamiltonian_walk_of_ore_add_one`.

## Proof

Add a vertex `w` adjacent to `x` and `y` only; a Hamiltonian cycle of the new graph is `w` followed
by a Hamiltonian `x`–`y` path of `G`. Non-adjacent old vertices still have degree sum at least
`n + 1`, the new number of vertices, so by the Bondy–Chvátal lemma
(`isHamiltonian_of_isHamiltonian_sup_edge`) the edges between old vertices may be added one at a
time without changing Hamiltonicity. Once they are all present, Ore's theorem applies: `w` and an
old vertex `u ∉ {x, y}` have degree sum `2 + (n - 1) = n + 1`.
-/

set_option linter.unusedSectionVars false

open Finset

namespace GraphClassics.OreConnected

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `G` with one extra vertex `none` adjacent to `x` and `y`. -/
def link (G : SimpleGraph V) (x y : V) : SimpleGraph (Option V) where
  Adj p q := match p, q with
    | some a, some b => G.Adj a b
    | none, some b => b = x ∨ b = y
    | some a, none => a = x ∨ a = y
    | none, none => False
  symm := ⟨fun p q h => by
    match p, q with
    | some a, some b => exact SimpleGraph.Adj.symm (G := G) h
    | none, some _ => exact h
    | some _, none => exact h
    | none, none => exact h.elim⟩
  loopless := ⟨fun p h => by
    match p with
    | some a => exact G.loopless.irrefl a h
    | none => exact h⟩

lemma degree_link_some_ge (G : SimpleGraph V) [DecidableRel G.Adj] (x y u : V)
    [Fintype ((link G x y).neighborSet (some u))] :
    G.degree u ≤ (link G x y).degree (some u) := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree,
    ← card_map Function.Embedding.some]
  refine card_le_card fun p hp => ?_
  obtain ⟨b, hb, rfl⟩ := mem_map.1 hp
  rw [SimpleGraph.mem_neighborFinset] at hb ⊢
  exact hb

lemma degree_link_none (G : SimpleGraph V) {x y : V} (hxy : x ≠ y)
    [Fintype ((link G x y).neighborSet none)] : (link G x y).degree none = 2 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have : (link G x y).neighborFinset none = {some x, some y} := by
    ext p
    rw [SimpleGraph.mem_neighborFinset]
    rcases p with _ | b
    · simp [link]
    · simp [link]
  rw [this, card_pair (by simpa using hxy)]

lemma degree_link_top_some (x y u : V) [Fintype ((link ⊤ x y).neighborSet (some u))] :
    Fintype.card V - 1 ≤ (link ⊤ x y).degree (some u) := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← card_univ, ← card_erase_of_mem (mem_univ u),
    ← card_map Function.Embedding.some]
  refine card_le_card fun p hp => ?_
  obtain ⟨b, hb, rfl⟩ := mem_map.1 hp
  rw [SimpleGraph.mem_neighborFinset]
  exact (Ne.symm (mem_erase.1 hb).1 : u ≠ b)

lemma link_sup_edge (G : SimpleGraph V) (x y u v : V) :
    link (G ⊔ SimpleGraph.edge u v) x y = link G x y ⊔ SimpleGraph.edge (some u) (some v) := by
  ext p q
  rcases p with _ | a <;> rcases q with _ | b <;>
    simp [link, SimpleGraph.sup_adj, SimpleGraph.edge_adj]

/-- With all old edges present, Ore's theorem applies. -/
lemma isHamiltonian_link_top {x y : V} (hxy : x ≠ y) : (link ⊤ x y).IsHamiltonian := by
  classical
  have hn : 2 ≤ Fintype.card V := by
    have := card_le_univ ({x, y} : Finset V)
    rw [card_pair hxy] at this; exact this
  refine (link ⊤ x y).isHamiltonian_of_ore (by rw [Fintype.card_option]; omega) ?_
  intro p q hpq hadj
  rw [Fintype.card_option]
  rcases p with _ | a <;> rcases q with _ | b
  · exact absurd rfl hpq
  · have := degree_link_top_some x y b
    rw [degree_link_none _ hxy]; omega
  · have := degree_link_top_some x y a
    rw [degree_link_none _ hxy]; omega
  · exact absurd (show a ≠ b from fun e => hpq (e ▸ rfl)) (fun h => hadj h)

end GraphClassics.OreConnected

open GraphClassics.OreConnected GraphClassics.OrePath in
/-- **Ore's theorem for Hamiltonian paths between given ends** (Ore 1963): if non-adjacent
distinct vertices have degree sum at least `n + 1`, any two distinct vertices are the ends of a
Hamiltonian path; i.e. the graph is Hamiltonian-connected. -/
theorem SimpleGraph.exists_isHamiltonian_walk_of_ore_add_one {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hore : ∀ u v, u ≠ v → ¬ G.Adj u v → Fintype.card V + 1 ≤ G.degree u + G.degree v)
    {x y : V} (hxy : x ≠ y) : ∃ p : G.Walk x y, p.IsHamiltonian := by
  classical
  -- the linked graph is Hamiltonian
  have hstep : ∀ m (G₀ : SimpleGraph V), G ≤ G₀ →
      #((univ : Finset (V × V)).filter (fun p => p.1 ≠ p.2 ∧ ¬ G₀.Adj p.1 p.2)) = m →
      (link G₀ x y).IsHamiltonian := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro G₀ hle hm
      by_cases hall : ∀ a b, a ≠ b → G₀.Adj a b
      · have : G₀ = ⊤ := by
          ext a b
          exact ⟨fun h => G₀.ne_of_adj h, hall a b⟩
        subst this
        exact isHamiltonian_link_top hxy
      push Not at hall
      obtain ⟨u, v, huv, hnadj⟩ := hall
      set G₁ := G₀ ⊔ SimpleGraph.edge u v
      have hH : (link G₁ x y).IsHamiltonian := by
        refine ih _ ?_ G₁ (hle.trans le_sup_left) rfl
        rw [← hm]
        refine card_lt_card ⟨fun p hp => ?_, fun hsub => ?_⟩
        · simp only [mem_filter, mem_univ, true_and] at hp ⊢
          exact ⟨hp.1, fun h => hp.2 (Or.inl h)⟩
        · have := hsub (show (u, v) ∈ _ by simpa using ⟨huv, hnadj⟩)
          simp only [mem_filter, mem_univ, true_and] at this
          exact this.2 (Or.inr (by simp [SimpleGraph.edge_adj, huv]))
      rw [link_sup_edge] at hH
      refine (link G₀ x y).isHamiltonian_of_isHamiltonian_sup_edge (u := some u) (v := some v)
        (by simpa using huv) ?_ hH
      rw [Fintype.card_option]
      have h1 := degree_link_some_ge G₀ x y u
      have h2 := degree_link_some_ge G₀ x y v
      have h3 := SimpleGraph.degree_le_of_le (v := u) hle
      have h4 := SimpleGraph.degree_le_of_le (v := v) hle
      have := hore u v huv (fun h => hnadj (hle h))
      omega
  have hH := hstep _ G le_rfl rfl
  -- read off the path
  have hn : 2 ≤ Fintype.card V := by
    have := card_le_univ ({x, y} : Finset V)
    rw [card_pair hxy] at this; exact this
  have : Nontrivial (Option V) := ⟨⟨none, some x, by simp⟩⟩
  obtain ⟨p, hp⟩ := hH.exists_isHamiltonianCycle none
  set L := p.tail.support with hL
  have hsupp : p.support = none :: L := by
    rw [hL, SimpleGraph.Walk.support_tail_of_not_nil _ hp.isCycle.not_nil]
    exact p.cons_tail_support.symm
  have hnd : L.Nodup := by
    rw [hL, SimpleGraph.Walk.support_tail_of_not_nil _ hp.isCycle.not_nil]
    exact hp.isCycle.support_nodup
  have hmemL : ∀ q, q ∈ L := fun q => hp.isHamiltonian_tail.mem_support q
  have hLne : L ≠ [] := by simp [hL]
  have hlast : L.getLast hLne = none := by simp [hL]
  set L' := L.dropLast with hL'
  have hsplit : L = L' ++ [none] := by
    rw [hL', ← hlast, List.dropLast_append_getLast]
  have hnd' : (L' ++ [none]).Nodup := hsplit ▸ hnd
  have hnone : none ∉ L' := fun hm =>
    List.disjoint_of_nodup_append hnd' hm (List.mem_singleton_self _)
  obtain ⟨l, hl⟩ := exists_map_some hnone
  have hchainAll : (none :: (l.map some ++ [none])).IsChain (link G x y).Adj := by
    rw [← hl, ← hsplit, ← hsupp]; exact p.isChain_adj_support
  have hchain : l.IsChain G.Adj := by
    have := (List.isChain_append.1 (List.isChain_cons.1 hchainAll).2).1
    rw [List.isChain_map] at this
    exact this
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
  have hlne : l ≠ [] := by
    intro h; have := hmeml x; simp [h] at this
  -- the ends of `l` are `x` and `y`
  have hhead : l.head hlne = x ∨ l.head hlne = y := by
    obtain ⟨a, t, rfl⟩ := List.exists_cons_of_ne_nil hlne
    have := (List.isChain_cons_cons.1 hchainAll).1
    exact this
  have hlastl : l.getLast hlne = x ∨ l.getLast hlne = y := by
    have := (List.isChain_append.1 (List.isChain_cons.1 hchainAll).2).2.2
    have h := this (some (l.getLast hlne)) (by
      rw [List.getLast?_map, List.getLast?_eq_some_getLast hlne]; rfl) none (by simp)
    exact h
  have hne : l.head hlne ≠ l.getLast hlne := by
    obtain ⟨a, t, rfl⟩ := List.exists_cons_of_ne_nil hlne
    intro e
    rcases t with _ | ⟨b, t⟩
    · have hx := hmeml x; have hy := hmeml y
      simp at hx hy; exact hxy (hx.trans hy.symm)
    · rw [List.head_cons, List.getLast_cons (List.cons_ne_nil _ _)] at e
      exact (List.nodup_cons.1 hndl).1 (e ▸ List.getLast_mem _)
  let W := SimpleGraph.Walk.ofSupport l hlne hchain
  have hW : W.IsHamiltonian := fun v => by
    rw [SimpleGraph.Walk.support_ofSupport]
    exact List.count_eq_one_of_mem hndl (hmeml v)
  rcases hhead with hx | hy
  · have hy : l.getLast hlne = y := by
      rcases hlastl with h | h
      · exact absurd (hx.trans h.symm) hne
      · exact h
    refine ⟨W.copy hx hy, fun v => ?_⟩
    rw [SimpleGraph.Walk.support_copy]; exact hW v
  · have hx : l.getLast hlne = x := by
      rcases hlastl with h | h
      · exact h
      · exact absurd (hy.trans h.symm) hne
    refine ⟨(W.copy hy hx).reverse, ?_⟩
    refine SimpleGraph.Walk.IsHamiltonian.reverse fun v => ?_
    rw [SimpleGraph.Walk.support_copy]; exact hW v
