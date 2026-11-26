import Mathlib

/-!
# `d(n)` is odd exactly when `n` is a square

`odd_sigma_zero_iff`: for natural `n ≠ 0`, the number of divisors `d(n)` (Mathlib's
`ArithmeticFunction.sigma 0`) is odd if and only if `n` is a perfect square (`IsSquare n`).

`isSquare_iff_even_factorization`: for `n ≠ 0`, `n` is a square if and only if every exponent
in its prime factorization is even.

Proof. `d(n) = ∏_{p ∣ n} (a_p + 1)` (Mathlib's `Nat.card_divisors`), a product of naturals, so it is
odd exactly when every `a_p + 1` is odd (`odd_prod_iff`), i.e. every `a_p` is even. For the square
side, `k²` has exponents `2 b_p`, and conversely `n = (∏ p^{a_p/2})²` when every `a_p` is even.
-/

open Finset

namespace LeanClassics.DivisorParity

/-- A finite product of naturals is odd iff every factor is odd. -/
lemma odd_prod_iff {ι : Type*} (s : Finset ι) (f : ι → ℕ) :
    Odd (∏ i ∈ s, f i) ↔ ∀ i ∈ s, Odd (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [prod_insert ha, Nat.odd_mul, ih, forall_mem_insert]

/-- `n ≠ 0` is a square iff every exponent of its factorization is even. -/
theorem isSquare_iff_even_factorization {n : ℕ} (hn : n ≠ 0) :
    IsSquare n ↔ ∀ p, Even (n.factorization p) := by
  constructor
  · rintro ⟨k, rfl⟩ p
    have hk : k ≠ 0 := by rintro rfl; exact hn rfl
    rw [Nat.factorization_mul hk hk, Finsupp.add_apply]
    exact ⟨_, rfl⟩
  · intro h
    refine ⟨n.factorization.prod fun p a => p ^ (a / 2), ?_⟩
    rw [← Finsupp.prod_mul]
    conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hn]
    refine Finsupp.prod_congr fun p _ => ?_
    rw [← pow_add]
    congr 1
    obtain ⟨r, hr⟩ := h p
    omega

/-- `d(n)` is odd iff `n` is a square, for `n ≠ 0`. -/
theorem odd_sigma_zero_iff {n : ℕ} (hn : n ≠ 0) :
    Odd (ArithmeticFunction.sigma 0 n) ↔ IsSquare n := by
  rw [ArithmeticFunction.sigma_zero_apply, Nat.card_divisors hn, odd_prod_iff,
    isSquare_iff_even_factorization hn]
  constructor
  · intro h p
    by_cases hp : p ∈ n.primeFactors
    · obtain ⟨k, hk⟩ := h p hp
      exact ⟨k, by omega⟩
    · rw [Finsupp.notMem_support_iff.mp (by rwa [Nat.support_factorization])]
      exact ⟨0, rfl⟩
  · intro h p _
    exact (h p).add_one

end LeanClassics.DivisorParity
