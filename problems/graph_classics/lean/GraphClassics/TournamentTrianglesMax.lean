import GraphClassics.TournamentTriangles
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# At most `(n³ - n) / 24` cyclic triangles in a tournament

A tournament on `n` vertices has at most `(n³ - n) / 24` cyclic triangles (Kendall and Babington
Smith 1940; Moon, *Topics on Tournaments*, Theorem 4): `twenty_four_mul_card_cyclic_triples_le`.

## Proof

By `card_cyclic_triples_add_sum_choose_two`, the number of cyclic triangles is
`C(n, 3) - ∑ C(s_v, 2)`. The out-degrees sum to `C(n, 2)`, and by Cauchy–Schwarz
`n ∑ s_v² ≥ (∑ s_v)²`; the identity
`n (n³ - n) - 24 n T = 12 (n ∑ s_v² - (∑ s_v)²)` finishes it.
-/

open Finset

lemma two_mul_choose_two (k : ℕ) : (2 : ℤ) * (k.choose 2 : ℕ) = k ^ 2 - k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right]
    push_cast at ih ⊢
    linarith

lemma six_mul_choose_three (n : ℕ) : (6 : ℤ) * (n.choose 3 : ℕ) = n * (n - 1) * (n - 2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.choose_succ_succ]
    have h2 := two_mul_choose_two n
    push_cast at ih h2 ⊢
    nlinarith

/-- **Kendall–Babington Smith**: a tournament on `n` vertices has at most `(n³ - n)/24` cyclic
triangles, stated as `24 T ≤ n³ - n`. -/
theorem twenty_four_mul_card_cyclic_triples_le {V : Type*} [Fintype V] [DecidableEq V]
    (R : V → V → Prop) [DecidableRel R] (hasymm : ∀ x y, R x y → ¬ R y x)
    (htot : ∀ x y, x ≠ y → R x y ∨ R y x) :
    24 * #{T ∈ powersetCard 3 (univ : Finset V) | ∀ x ∈ T, ∃ y ∈ T, R y x} + Fintype.card V ≤
      Fintype.card V ^ 3 := by
  have hirr : ∀ x, ¬ R x x := fun x h => hasymm x x h h
  set n := Fintype.card V
  set T := #{T ∈ powersetCard 3 (univ : Finset V) | ∀ x ∈ T, ∃ y ∈ T, R y x}
  let s : V → ℕ := fun v => #{w | R v w}
  have h4 := card_cyclic_triples_add_sum_choose_two R hasymm htot
  -- `6 C(n, 3) = n (n - 1) (n - 2)` and `2 C(s, 2) = s² - s`
  have h6 : (6 : ℤ) * (n.choose 3 : ℕ) = n * (n - 1) * (n - 2) := six_mul_choose_three n
  have h1 : ∀ k : ℕ, (2 : ℤ) * (k.choose 2 : ℕ) = k ^ 2 - k := two_mul_choose_two
  -- the out-degrees sum to `C(n, 2)`
  have h2 : (2 : ℤ) * ∑ v, (s v : ℤ) = n * (n - 1) := by
    have hsum : ∑ v, s v = #(univ.filter fun p : V × V => R p.1 p.2) := by
      simp only [s, card_filter]
      rw [← Fintype.sum_prod_type']
    have hswap : #(univ.filter fun p : V × V => R p.1 p.2) =
        #(univ.filter fun p : V × V => p.1 ≠ p.2 ∧ ¬ R p.1 p.2) := by
      refine card_bij (fun p _ => p.swap) (fun p hp => ?_) (fun p _ q _ h => ?_) (fun p hp => ?_)
      · simp only [mem_filter, mem_univ, true_and] at hp ⊢
        refine ⟨fun h => ?_, hasymm _ _ hp⟩
        simp only [Prod.fst_swap, Prod.snd_swap] at h
        rw [h] at hp
        exact hirr _ hp
      · exact Prod.swap_injective h
      · simp only [mem_filter, mem_univ, true_and] at hp
        exact ⟨p.swap, by simpa using (htot _ _ hp.1).resolve_left hp.2, Prod.swap_swap p⟩
    have hoff : #(univ.filter fun p : V × V => R p.1 p.2) +
        #(univ.filter fun p : V × V => p.1 ≠ p.2 ∧ ¬ R p.1 p.2) = n * n - n := by
      rw [show n * n - n = #(univ : Finset V).offDiag by rw [offDiag_card, card_univ],
        ← card_union_of_disjoint]
      · congr 1
        ext p
        simp only [mem_union, mem_filter, mem_univ, true_and, mem_offDiag]
        constructor
        · rintro (h | h)
          · exact fun he => hirr p.1 (he ▸ h)
          · exact h.1
        · intro hne
          by_cases h : R p.1 p.2
          · exact Or.inl h
          · exact Or.inr ⟨hne, h⟩
      · exact disjoint_filter.2 fun p _ h1 h2 => h2.2 h1
    have hnn : n ≤ n * n := Nat.le_mul_self n
    have : 2 * ∑ v, s v + n = n * n := by omega
    have h' : ((2 * ∑ v, s v + n : ℕ) : ℤ) = ((n * n : ℕ) : ℤ) := by rw [this]
    push_cast at h'
    linarith
  -- Cauchy–Schwarz
  have h3 : (∑ v, (s v : ℤ)) ^ 2 ≤ n * ∑ v, (s v : ℤ) ^ 2 := by
    have := sq_sum_le_card_mul_sum_sq (s := (univ : Finset V)) (f := fun v => (s v : ℤ))
    simpa [card_univ] using this
  have hT : (T : ℤ) + ∑ v, ((s v).choose 2 : ℤ) = (n.choose 3 : ℤ) := by exact_mod_cast h4
  have hC : (2 : ℤ) * ∑ v, ((s v).choose 2 : ℤ) = ∑ v, (s v : ℤ) ^ 2 - ∑ v, (s v : ℤ) := by
    rw [mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun v _ => h1 (s v)
  set a := ∑ v, (s v : ℤ)
  set b := ∑ v, (s v : ℤ) ^ 2
  set c := ∑ v, ((s v).choose 2 : ℤ)
  have key : (n : ℤ) * (n ^ 3 - n) - n * (24 * T) = 12 * (n * b - a ^ 2) := by
    have h24 : (24 : ℤ) * T = 4 * ((n : ℤ) * (n - 1) * (n - 2)) - 12 * (b - a) := by linarith
    have hna : (2 : ℤ) * (n * a) = n * (n * (n - 1)) := by rw [← h2]; ring
    have ha2 : (4 : ℤ) * a ^ 2 = (n * (n - 1)) ^ 2 := by rw [← h2]; ring
    rw [h24]
    ring_nf
    ring_nf at hna ha2
    linarith
  rcases Nat.eq_zero_or_pos n with hn | hn
  · have : T = 0 := by
      have hT0 : T ≤ (powersetCard 3 (univ : Finset V)).card := card_filter_le _ _
      rw [card_powersetCard, card_univ, show Fintype.card V = 0 from hn] at hT0
      simpa using hT0
    rw [this, hn]; simp
  · have hpos : (0 : ℤ) < n := by exact_mod_cast hn
    have : (n : ℤ) * (24 * T) ≤ n * (n ^ 3 - n) := by nlinarith
    have := le_of_mul_le_mul_left this hpos
    have : ((24 * T + n : ℕ) : ℤ) ≤ ((n ^ 3 : ℕ) : ℤ) := by push_cast; linarith
    exact_mod_cast this
