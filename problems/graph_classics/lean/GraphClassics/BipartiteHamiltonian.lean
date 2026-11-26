import GraphClassics.Toughness
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex

/-!
# A Hamiltonian bipartite graph has parts of equal size

If `G` is Hamiltonian and `C` is a proper 2-colouring of `G`, the two colour classes have the
same number of vertices, unless `G` has exactly one vertex (which Mathlib counts as
Hamiltonian): `SimpleGraph.card_colorClass_eq_of_isHamiltonian`.

## Proof

From 1-toughness (`SimpleGraph.card_connectedComponent_le_of_isHamiltonian`). Deleting one
colour class leaves the other with no edges, so each of its vertices is its own component, and
toughness bounds their number by the size of the deleted class. Do this both ways.
-/

open Finset

namespace GraphClassics.BipartiteHamiltonian

/-- Deleting a nonempty set whose complement is independent leaves at most `|S|` vertices. -/
lemma card_compl_le {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (hG : G.IsHamiltonian) (S : Finset V) (hS : S.Nonempty)
    (hind : ∀ u v, u ∉ S → v ∉ S → ¬ G.Adj u v) : #Sᶜ ≤ #S := by
  classical
  set H := G.induce ((S : Set V)ᶜ)
  have hbot : H = ⊥ := by
    ext u v
    simp only [SimpleGraph.bot_adj, iff_false]
    exact hind u v u.2 v.2
  have hinj : Function.Injective H.connectedComponentMk := by
    intro u v huv
    have := SimpleGraph.ConnectedComponent.exact huv
    rw [hbot, SimpleGraph.reachable_bot] at this
    exact this
  have hsurj : Function.Surjective H.connectedComponentMk := fun C => by
    obtain ⟨x, hx⟩ := C.exists_rep
    exact ⟨x, hx⟩
  have hcard := SimpleGraph.card_connectedComponent_le_of_isHamiltonian hG S hS
  rw [← Nat.card_eq_of_bijective _ ⟨hinj, hsurj⟩, Nat.card_eq_fintype_card,
    Fintype.card_compl_set] at hcard
  rw [card_compl]
  simpa using hcard

end GraphClassics.BipartiteHamiltonian

/-- **A Hamiltonian bipartite graph is balanced.** If `G` is Hamiltonian, then any proper
2-colouring of `G` has colour classes of equal size. One vertex is excluded: Mathlib counts the
one-vertex graph as Hamiltonian, and its two classes have sizes 1 and 0. -/
theorem SimpleGraph.card_colorClass_eq_of_isHamiltonian {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} (hG : G.IsHamiltonian) (hV : Fintype.card V ≠ 1)
    (C : G.Coloring Bool) : #(univ.filter fun v => C v = true) = #(univ.filter fun v => C v = false) := by
  classical
  set A := univ.filter fun v => C v = true
  set B := univ.filter fun v => C v = false
  have hAc : Aᶜ = B := by
    ext v
    simp [A, B]
  have hBc : Bᶜ = A := by rw [← hAc, compl_compl]
  have hindA : ∀ u v, u ∉ A → v ∉ A → ¬ G.Adj u v := by
    intro u v hu hv huv
    have := C.valid huv
    simp only [A, mem_filter, mem_univ, true_and, Bool.not_eq_true] at hu hv
    exact this (hu.trans hv.symm)
  have hindB : ∀ u v, u ∉ B → v ∉ B → ¬ G.Adj u v := by
    intro u v hu hv huv
    have := C.valid huv
    simp only [B, mem_filter, mem_univ, true_and, Bool.not_eq_false] at hu hv
    exact this (hu.trans hv.symm)
  -- if one class is empty, the graph has no edges, so it has at most one vertex
  have hedge : ∀ D : Finset V, D = ∅ → (∀ u v, u ∉ D → v ∉ D → ¬ G.Adj u v) →
      Fintype.card V ≤ 1 := by
    intro D hD hind
    by_contra h1
    obtain ⟨a, p, hp⟩ := hG (by omega)
    have h3 := hp.isCycle.three_le_length
    have hadj := p.adj_getVert_succ (show 0 < p.length by omega)
    exact hind _ _ (by simp [hD]) (by simp [hD]) hadj
  have hzero : ∀ D : Finset V, D = ∅ → (∀ u v, u ∉ D → v ∉ D → ¬ G.Adj u v) →
      #A = 0 ∧ #B = 0 := by
    intro D hD hind
    have h0 : Fintype.card V = 0 := by have := hedge D hD hind; omega
    have := card_le_univ A
    have := card_le_univ B
    omega
  rcases A.eq_empty_or_nonempty with hA | hA
  · obtain ⟨h1, h2⟩ := hzero A hA hindA
    omega
  rcases B.eq_empty_or_nonempty with hB | hB
  · obtain ⟨h1, h2⟩ := hzero B hB hindB
    omega
  have h1 := GraphClassics.BipartiteHamiltonian.card_compl_le hG A hA hindA
  have h2 := GraphClassics.BipartiteHamiltonian.card_compl_le hG B hB hindB
  rw [hAc] at h1
  rw [hBc] at h2
  omega
