import Mathlib.Combinatorics.SimpleGraph.Clique

/-!
# Ramsey's theorem for graphs (Erdős–Szekeres bound)

A graph on at least `C(s + t, s)` vertices has a clique on `s + 1` vertices or an independent
set on `t + 1` vertices (a clique of the complement). That is,
`R(s + 1, t + 1) ≤ C(s + t, s)` (Ramsey 1930, with the bound of Erdős–Szekeres 1935).
In particular `R(3, 3) ≤ 6`.

## Proof

Induction on `s` and `t` inside a finset `W` of vertices. Remove a vertex `v` from `W` and split
the rest into neighbours `A` and non-neighbours `B` of `v`. Since
`C(s + t + 2, s + 1) = C(s + t + 1, s) + C(s + t + 1, s + 1)`, either `|A| ≥ C(s + t + 1, s)` or
`|B| ≥ C(s + t + 1, s + 1)`. Apply the induction hypothesis there and add `v` when the clique
found is of the matching kind.
-/

namespace GraphClassics.Ramsey

open Finset SimpleGraph

variable {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

lemma exists_clique_or_indep (s : ℕ) :
    ∀ (t : ℕ) (W : Finset V), (s + t).choose s ≤ #W →
      (∃ K ⊆ W, G.IsNClique (s + 1) K) ∨ (∃ K ⊆ W, Gᶜ.IsNClique (t + 1) K) := by
  induction s with
  | zero =>
    intro t W hW
    obtain ⟨a, ha⟩ : W.Nonempty := card_pos.mp (by simpa using hW)
    exact Or.inl ⟨{a}, by simpa using ha, by simp⟩
  | succ s ihs =>
    intro t
    induction t with
    | zero =>
      intro W hW
      obtain ⟨a, ha⟩ : W.Nonempty := card_pos.mp (by simpa using hW)
      exact Or.inr ⟨{a}, by simpa using ha, by simp⟩
    | succ t iht =>
      intro W hW
      have hpos : 0 < #W := lt_of_lt_of_le (Nat.choose_pos (by omega)) hW
      obtain ⟨v, hv⟩ := card_pos.mp hpos
      set A := (W.erase v).filter (G.Adj v)
      set B := (W.erase v).filter (fun w => ¬ G.Adj v w)
      have hAB : #A + #B = #W - 1 := by
        rw [card_filter_add_card_filter_not, card_erase_of_mem hv]
      have hpas : (s + 1 + (t + 1)).choose (s + 1) =
          (s + (t + 1)).choose s + (s + 1 + t).choose (s + 1) := by
        rw [show s + 1 + (t + 1) = (s + t + 1) + 1 by omega, Nat.choose_succ_succ',
          show s + (t + 1) = s + t + 1 by omega, show s + 1 + t = s + t + 1 by omega]
      have hcases : (s + (t + 1)).choose s ≤ #A ∨ (s + 1 + t).choose (s + 1) ≤ #B := by
        by_contra! h
        have := Nat.choose_pos (n := s + (t + 1)) (k := s) (by omega)
        omega
      rcases hcases with hA | hB
      · rcases ihs (t + 1) A hA with ⟨K, hKA, hK⟩ | ⟨K, hKA, hK⟩
        · refine Or.inl ⟨insert v K, insert_subset hv (hKA.trans ?_), hK.insert fun b hb => ?_⟩
          · exact (filter_subset _ _).trans (erase_subset _ _)
          · exact (mem_filter.mp (hKA hb)).2
        · exact Or.inr ⟨K, hKA.trans ((filter_subset _ _).trans (erase_subset _ _)), hK⟩
      · rcases iht B hB with ⟨K, hKB, hK⟩ | ⟨K, hKB, hK⟩
        · exact Or.inl ⟨K, hKB.trans ((filter_subset _ _).trans (erase_subset _ _)), hK⟩
        · refine Or.inr ⟨insert v K, insert_subset hv (hKB.trans ?_), hK.insert fun b hb => ?_⟩
          · exact (filter_subset _ _).trans (erase_subset _ _)
          · have hb' := mem_filter.mp (hKB hb)
            rw [compl_adj]
            exact ⟨(ne_of_mem_erase hb'.1).symm, hb'.2⟩

end GraphClassics.Ramsey

open GraphClassics.Ramsey in
/-- **Ramsey's theorem for graphs**: a graph on at least `C(s + t, s)` vertices has a clique on
`s + 1` vertices or an independent set (a clique of the complement) on `t + 1` vertices. -/
theorem SimpleGraph.not_cliqueFree_or_not_cliqueFree_compl {V : Type*} [Fintype V]
    (G : SimpleGraph V) (s t : ℕ) (h : (s + t).choose s ≤ Fintype.card V) :
    ¬ G.CliqueFree (s + 1) ∨ ¬ Gᶜ.CliqueFree (t + 1) := by
  classical
  rcases exists_clique_or_indep G s t Finset.univ (by simpa using h) with ⟨K, -, hK⟩ | ⟨K, -, hK⟩
  · exact Or.inl fun hfree => hfree K hK
  · exact Or.inr fun hfree => hfree K hK

/-- **`R(3, 3) ≤ 6`**: any graph on six vertices has a triangle or three pairwise non-adjacent
vertices. -/
theorem SimpleGraph.not_cliqueFree_three_or_not_cliqueFree_three_compl {V : Type*} [Fintype V]
    (G : SimpleGraph V) (h : 6 ≤ Fintype.card V) :
    ¬ G.CliqueFree 3 ∨ ¬ Gᶜ.CliqueFree 3 :=
  G.not_cliqueFree_or_not_cliqueFree_compl 2 2 (by rw [show Nat.choose (2 + 2) 2 = 6 by decide]; exact h)
