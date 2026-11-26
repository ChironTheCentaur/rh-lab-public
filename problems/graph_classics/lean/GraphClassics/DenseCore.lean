import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A subgraph of large minimum degree

Every graph with an edge has a nonempty induced subgraph whose minimum degree exceeds the edge
density `|E| / |V|` of the whole graph, i.e. half its average degree (Diestel, *Graph Theory*,
Proposition 1.2.2; a folklore lemma going back to Erdős): `exists_lt_card_mul_card_inter`. The
statement is cleared of denominators: `|E| < |V| · |N(v) ∩ S|`.

## Proof

Write `e₂(S) = ∑_{v ∈ S} |N(v) ∩ S|` (twice the edges inside `S`) and `φ(S) = n e₂(S) - 2 |E| |S|`,
so `φ(V) = 0`. Take a smallest nonempty `S` with `φ(S) ≥ 0`. Deleting `v ∈ S` lowers `e₂` by
`2 |N(v) ∩ S|`, so if `n |N(v) ∩ S| ≤ |E|` then `φ(S \ {v}) ≥ φ(S) ≥ 0`, and `S \ {v}` is nonempty
because `φ` of a single vertex is `-2|E| < 0`; this contradicts minimality.
-/

open Finset

namespace SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Twice the number of edges inside `S`. -/
private def e₂ (S : Finset V) : ℕ := ∑ v ∈ S, #(G.neighborFinset v ∩ S)

private lemma e₂_univ : e₂ G univ = 2 * #G.edgeFinset := by
  rw [← sum_degrees_eq_twice_card_edges]
  refine sum_congr rfl fun v _ => ?_
  rw [inter_univ, card_neighborFinset_eq_degree]

private lemma e₂_erase {S : Finset V} {v : V} (hv : v ∈ S) :
    e₂ G (S.erase v) + 2 * #(G.neighborFinset v ∩ S) = e₂ G S := by
  unfold e₂
  have h1 : ∀ u ∈ S.erase v, #(G.neighborFinset u ∩ S.erase v) +
      (if G.Adj u v then 1 else 0) = #(G.neighborFinset u ∩ S) := by
    intro u _
    rw [inter_erase]
    split_ifs with huv
    · rw [card_erase_of_mem (mem_inter.2 ⟨(mem_neighborFinset _ _ _).2 huv, hv⟩)]
      have : 0 < #(G.neighborFinset u ∩ S) :=
        card_pos.2 ⟨v, mem_inter.2 ⟨(mem_neighborFinset _ _ _).2 huv, hv⟩⟩
      omega
    · rw [erase_eq_of_notMem fun h => huv ((mem_neighborFinset _ _ _).1 (mem_inter.1 h).1)]
      rfl
  have h2 : ∑ u ∈ S.erase v, (if G.Adj u v then 1 else 0) = #(G.neighborFinset v ∩ S) := by
    rw [sum_boole, Nat.cast_id]
    congr 1
    ext u
    simp only [mem_filter, mem_erase, mem_inter, mem_neighborFinset]
    constructor
    · rintro ⟨⟨-, hu⟩, h⟩; exact ⟨h.symm, hu⟩
    · rintro ⟨h, hu⟩; exact ⟨⟨fun e => G.irrefl (e ▸ h), hu⟩, h.symm⟩
  have hsum : ∑ u ∈ S.erase v, #(G.neighborFinset u ∩ S) =
      ∑ u ∈ S.erase v, #(G.neighborFinset u ∩ S.erase v) + #(G.neighborFinset v ∩ S) := by
    rw [← sum_congr rfl h1, sum_add_distrib, h2]
  rw [← add_sum_erase S _ hv, hsum]
  omega

/-- **A dense core**: a graph with an edge has a nonempty vertex set `S` in which every vertex has
more than `|E| / |V|` neighbours. -/
theorem exists_lt_card_mul_card_inter (h : G.edgeFinset.Nonempty) :
    ∃ S : Finset V, S.Nonempty ∧
      ∀ v ∈ S, #G.edgeFinset < Fintype.card V * #(G.neighborFinset v ∩ S) := by
  set n := Fintype.card V
  set e := #G.edgeFinset
  have he : 0 < e := card_pos.2 h
  let φ : Finset V → ℤ := fun S => n * (e₂ G S : ℤ) - 2 * e * #S
  have hφuniv : φ univ = 0 := by
    simp only [φ, e₂_univ, card_univ]
    push_cast
    ring
  let C := (univ : Finset (Finset V)).filter fun S => S.Nonempty ∧ 0 ≤ φ S
  have hC : C.Nonempty := by
    obtain ⟨x, -⟩ := h
    obtain ⟨a, b⟩ := x
    exact ⟨univ, mem_filter.2 ⟨mem_univ _, ⟨a, mem_univ _⟩, hφuniv.ge⟩⟩
  obtain ⟨S, hSC, hSmin⟩ := exists_min_image C card hC
  obtain ⟨-, hSne, hφS⟩ := mem_filter.1 hSC
  refine ⟨S, hSne, fun v hv => ?_⟩
  by_contra hle
  push Not at hle
  have herase := e₂_erase G hv
  -- `S \ {v}` still has `φ ≥ 0`
  have hφ' : 0 ≤ φ (S.erase v) := by
    have hc := card_erase_add_one hv
    simp only [φ] at hφS ⊢
    have : (n : ℤ) * #(G.neighborFinset v ∩ S) ≤ e := by exact_mod_cast hle
    have hcast : ((e₂ G (S.erase v) : ℕ) : ℤ) + 2 * #(G.neighborFinset v ∩ S) = e₂ G S := by
      exact_mod_cast herase
    have hc' : ((#(S.erase v) : ℕ) : ℤ) + 1 = #S := by exact_mod_cast hc
    nlinarith
  -- and is nonempty
  have hne : (S.erase v).Nonempty := by
    by_contra hemp
    rw [not_nonempty_iff_eq_empty] at hemp
    have hφ0 : φ (S.erase v) = 0 := by simp [φ, hemp, e₂]
    have hS1 : S = {v} := by
      rw [← insert_erase hv, hemp]; rfl
    have : φ S = -(2 * e) := by
      rw [hS1]
      simp only [φ, e₂, sum_singleton, card_singleton]
      have : G.neighborFinset v ∩ {v} = ∅ := by
        ext u; simp only [mem_inter, mem_neighborFinset, mem_singleton, notMem_empty, iff_false]
        rintro ⟨h, rfl⟩; exact G.irrefl h
      rw [this, card_empty]
      push_cast
      ring
    have : (0 : ℤ) < e := by exact_mod_cast he
    linarith
  have := hSmin (S.erase v) (mem_filter.2 ⟨mem_univ _, hne, hφ'⟩)
  rw [card_erase_of_mem hv] at this
  have := card_pos.2 hSne
  omega

end SimpleGraph
