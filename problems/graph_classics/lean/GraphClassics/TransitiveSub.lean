import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.Ring.Nat

/-!
# Transitive subtournaments

Every tournament on at least `2 ^ k` vertices contains a transitive subtournament on `k + 1`
vertices (Erdős and Moser 1964; Stearns 1959): `exists_list_pairwise_of_two_pow_le`. The
subtournament is a list `x₀, …, x_k` of distinct vertices with `R xᵢ xⱼ` for all `i < j`.

## Proof

Induction on `k`. Pick a vertex `v` of a set `S` with `2 ^ (k + 1) ≤ |S|`. The other vertices split
into out-neighbours and in-neighbours of `v`, and one side has at least `2 ^ k` of them. Put `v`
in front of (out) or behind (in) a transitive list from that side.
-/

open Finset

namespace GraphClassics.TransitiveSub

lemma exists_list {V : Type*} [DecidableEq V] (R : V → V → Prop) [DecidableRel R]
    (htot : ∀ x y, x ≠ y → R x y ∨ R y x) (k : ℕ) :
    ∀ S : Finset V, 2 ^ k ≤ #S →
      ∃ l : List V, l.length = k + 1 ∧ l.Nodup ∧ l.Pairwise R ∧ ∀ x ∈ l, x ∈ S := by
  induction k with
  | zero =>
    intro S hS
    obtain ⟨x, hx⟩ := card_pos.1 (by simpa using hS)
    exact ⟨[x], rfl, List.nodup_singleton x, List.pairwise_singleton R x, by simpa using hx⟩
  | succ k ih =>
    intro S hS
    obtain ⟨v, hv⟩ := card_pos.1 (lt_of_lt_of_le (Nat.two_pow_pos _) hS)
    let O := (S.erase v).filter (R v ·)
    let I := (S.erase v).filter (¬ R v ·)
    have hOI : #O + #I = #S - 1 := by
      rw [card_filter_add_card_filter_not, card_erase_of_mem hv]
    have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ]; omega
    by_cases hO : 2 ^ k ≤ #O
    · obtain ⟨l, hlen, hnd, hpw, hlS⟩ := ih O hO
      have hlO : ∀ x ∈ l, x ≠ v ∧ x ∈ S ∧ R v x := fun x hx => by
        simpa [O, and_assoc] using hlS x hx
      refine ⟨v :: l, by simp [hlen], ?_, ?_, ?_⟩
      · exact List.nodup_cons.2 ⟨fun hvl => (hlO v hvl).1 rfl, hnd⟩
      · exact List.pairwise_cons.2 ⟨fun x hx => (hlO x hx).2.2, hpw⟩
      · intro x hx
        rcases List.mem_cons.1 hx with rfl | hx
        · exact hv
        · exact (hlO x hx).2.1
    · have hI : 2 ^ k ≤ #I := by omega
      obtain ⟨l, hlen, hnd, hpw, hlS⟩ := ih I hI
      have hlI : ∀ x ∈ l, x ≠ v ∧ x ∈ S ∧ ¬ R v x := fun x hx => by
        simpa [I, and_assoc] using hlS x hx
      refine ⟨l ++ [v], by simp [hlen], ?_, ?_, ?_⟩
      · refine List.nodup_append.2 ⟨hnd, List.nodup_singleton v, ?_⟩
        intro a ha b hb hab
        rw [List.mem_singleton] at hb
        exact (hlI a ha).1 (hab.trans hb)
      · refine List.pairwise_append.2 ⟨hpw, List.pairwise_singleton R v, ?_⟩
        intro a ha b hb
        rw [List.mem_singleton] at hb
        subst hb
        exact (htot a b (hlI a ha).1).resolve_right (hlI a ha).2.2
      · intro x hx
        rcases List.mem_append.1 hx with hx | hx
        · exact (hlI x hx).2.1
        · rw [List.mem_singleton] at hx
          exact hx ▸ hv

end GraphClassics.TransitiveSub

/-- **Erdős–Moser / Stearns**: a tournament on at least `2 ^ k` vertices has a transitive
subtournament on `k + 1` vertices, listed as `x₀, …, x_k` with `R xᵢ xⱼ` whenever `i < j`. -/
theorem exists_list_pairwise_of_two_pow_le {V : Type*} [Fintype V] [DecidableEq V]
    (R : V → V → Prop) [DecidableRel R] (htot : ∀ x y, x ≠ y → R x y ∨ R y x) {k : ℕ}
    (hk : 2 ^ k ≤ Fintype.card V) :
    ∃ l : List V, l.length = k + 1 ∧ l.Nodup ∧ l.Pairwise R := by
  obtain ⟨l, h1, h2, h3, -⟩ :=
    GraphClassics.TransitiveSub.exists_list R htot k Finset.univ (by simpa using hk)
  exact ⟨l, h1, h2, h3⟩
