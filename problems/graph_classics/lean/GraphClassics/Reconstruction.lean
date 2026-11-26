import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.LinearCombination

/-!
# Kelly's lemma for graph reconstruction: the deck determines edges and degrees

The *deck* of a graph `G` on `n` vertices is the family of its vertex-deleted subgraphs `G - v`.
Two graphs are *hypomorphic* if there is a bijection `σ : V ≃ W` with `G - v ≅ H - σ v` for every
`v`. The Kelly–Ulam reconstruction conjecture says hypomorphic graphs on `n ≥ 3` vertices are
isomorphic. It is open; this file proves the classical first steps (Kelly 1957):

* `card_edgeFinset_eq`: hypomorphic graphs on `n ≥ 3` vertices have the same number of edges,
  from `(n - 2) |E(G)| = ∑ᵥ |E(G - v)|`;
* `degree_eq`: corresponding vertices have the same degree, `deg v = |E(G)| - |E(G - v)|`;
* `card_degree_eq`: hence the same number of vertices of each degree.

Control: `two_vertex_control`, `K₂` and its complement are hypomorphic on two vertices but have
different edge counts, so `n ≥ 3` cannot be dropped.
-/

namespace GraphClassics.Reconstruction

open Finset SimpleGraph

variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

/-- `G` and `H` are hypomorphic via `σ`: each card of `G`'s deck is isomorphic to the matching card
of `H`'s. -/
def Hypomorphic (G : SimpleGraph V) (H : SimpleGraph W) (σ : V ≃ W) : Prop :=
  ∀ v, Nonempty (G.induce ({v}ᶜ : Set V) ≃g H.induce ({σ v}ᶜ : Set W))

omit [DecidableEq V] in
theorem degree_le_card_edgeFinset (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    G.degree v ≤ #G.edgeFinset := by
  rw [← card_incidenceFinset_eq_degree]
  exact card_le_card (G.incidenceFinset_subset v)

/-- A card of the deck has `|E(G)| - deg v` edges. -/
theorem card_card (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    #(G.induce ({v}ᶜ : Set V)).edgeFinset + G.degree v = #G.edgeFinset := by
  rw [card_edgeFinset_induce_compl_singleton, card_edgeFinset_deleteIncidenceSet,
    Nat.sub_add_cancel (degree_le_card_edgeFinset G v)]

/-- **Kelly's counting identity**: `∑ᵥ |E(G - v)| + 2 |E(G)| = n |E(G)|`. -/
theorem sum_deck (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∑ v, #(G.induce ({v}ᶜ : Set V)).edgeFinset + 2 * #G.edgeFinset =
      Fintype.card V * #G.edgeFinset := by
  rw [← sum_degrees_eq_twice_card_edges, ← sum_add_distrib]
  simp only [card_card, sum_const, card_univ, smul_eq_mul]

/-- **Kelly**: hypomorphic graphs on at least three vertices have the same number of edges. -/
theorem card_edgeFinset_eq (G : SimpleGraph V) (H : SimpleGraph W) [DecidableRel G.Adj]
    [DecidableRel H.Adj] (σ : V ≃ W) (hσ : Hypomorphic G H σ) (hn : 3 ≤ Fintype.card V) :
    #G.edgeFinset = #H.edgeFinset := by
  have hdeck : ∑ v, #(G.induce ({v}ᶜ : Set V)).edgeFinset =
      ∑ w, #(H.induce ({w}ᶜ : Set W)).edgeFinset := by
    rw [← σ.sum_comp]
    exact sum_congr rfl fun v _ => (hσ v).some.card_edgeFinset_eq
  have hG := sum_deck G
  have hH := sum_deck H
  rw [hdeck, ← Fintype.card_congr σ] at *
  set n := Fintype.card V
  have key : ((n : ℤ) - 2) * #G.edgeFinset = ((n : ℤ) - 2) * #H.edgeFinset := by
    have h1 : ((∑ w, #(H.induce ({w}ᶜ : Set W)).edgeFinset : ℕ) : ℤ) + 2 * #G.edgeFinset =
        n * #G.edgeFinset := by exact_mod_cast hG
    have h2 : ((∑ w, #(H.induce ({w}ᶜ : Set W)).edgeFinset : ℕ) : ℤ) + 2 * #H.edgeFinset =
        n * #H.edgeFinset := by exact_mod_cast hH
    linear_combination h2 - h1
  have hne : ((n : ℤ) - 2) ≠ 0 := by
    omega
  exact Nat.cast_injective (R := ℤ) (mul_left_cancel₀ hne key)

/-- **Kelly**: in hypomorphic graphs on at least three vertices, `v` and `σ v` have equal degree. -/
theorem degree_eq (G : SimpleGraph V) (H : SimpleGraph W) [DecidableRel G.Adj]
    [DecidableRel H.Adj] (σ : V ≃ W) (hσ : Hypomorphic G H σ) (hn : 3 ≤ Fintype.card V) (v : V) :
    G.degree v = H.degree (σ v) := by
  have hE := card_edgeFinset_eq G H σ hσ hn
  have hv := (hσ v).some.card_edgeFinset_eq
  have hG := card_card G v
  have hH := card_card H (σ v)
  omega

/-- Hence the degree sequence is reconstructible: the same number of vertices of each degree. -/
theorem card_degree_eq (G : SimpleGraph V) (H : SimpleGraph W) [DecidableRel G.Adj]
    [DecidableRel H.Adj] (σ : V ≃ W) (hσ : Hypomorphic G H σ) (hn : 3 ≤ Fintype.card V) (k : ℕ) :
    #(univ.filter fun v => G.degree v = k) = #(univ.filter fun w => H.degree w = k) := by
  rw [← (univ.filter fun v => G.degree v = k).card_map σ.toEmbedding]
  congr 1
  ext w
  simp only [mem_map_equiv, mem_filter, mem_univ, true_and]
  rw [degree_eq G H σ hσ hn (σ.symm w), Equiv.apply_symm_apply]

/-- Control: on two vertices, `⊤` (one edge) and `⊥` (no edge) are hypomorphic, since every card
is a single vertex, yet their edge counts differ. So `3 ≤ n` is needed. -/
theorem two_vertex_control :
    Hypomorphic (⊤ : SimpleGraph (Fin 2)) (⊥ : SimpleGraph (Fin 2)) (Equiv.refl _) ∧
      #(⊤ : SimpleGraph (Fin 2)).edgeFinset = 1 ∧ #(⊥ : SimpleGraph (Fin 2)).edgeFinset = 0 := by
  refine ⟨fun v => ⟨⟨Equiv.refl _, fun {a b} => ?_⟩⟩, by decide, by simp⟩
  have hab : a = b := by
    have ha := a.2
    have hb := b.2
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff, Fin.ext_iff] at ha hb
    exact Subtype.ext (Fin.ext (by omega))
  subst hab
  simp
end GraphClassics.Reconstruction
