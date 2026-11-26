import Mathlib

/-!
# `σ(n) ≤ n(1 + log n)`, `2^{Ω(n)} ≤ n` and `2^{ω(n)} ≤ d(n)`

`sigma_one_le`: for every natural `n`, `σ(n) ≤ n (1 + log n)`, where `σ(n) = ∑_{d ∣ n} d` is
Mathlib's `ArithmeticFunction.sigma 1`; in fact `σ(n) ≤ n H(n)` (`sigma_one_le_harmonic`).

`two_pow_cardFactors_le`: for `n ≠ 0`, `2^{Ω(n)} ≤ n`, where `Ω(n)` is the number of prime factors
with multiplicity (Mathlib's `ArithmeticFunction.cardFactors`).

`two_pow_cardDistinctFactors_le`: for `n ≠ 0`, `2^{ω(n)} ≤ d(n)`, where `ω(n)` is the number of
distinct prime factors (Mathlib's `ArithmeticFunction.cardDistinctFactors`) and `d(n)` the
number of divisors (`ArithmeticFunction.sigma 0`).

Proof. `σ(n) = ∑_{d ∣ n} n/d ≤ n ∑_{d ≤ n} 1/d` (Mathlib's `Nat.sum_div_divisors`,
`harmonic_le_one_add_log`). `n` is the product of its `Ω(n)` prime factors, each `≥ 2`.
`d(n) = ∏_{p ∣ n} (a_p + 1)` (Mathlib's `Nat.card_divisors`) with every factor `≥ 2`.
-/

open Finset

noncomputable section

namespace LeanClassics.SigmaOmegaBounds

/-- `σ(n) ≤ n H(n)`. -/
theorem sigma_one_le_harmonic (n : ℕ) :
    (ArithmeticFunction.sigma 1 n : ℝ) ≤ n * (harmonic n : ℝ) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  have hnr : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have h1 : (ArithmeticFunction.sigma 1 n : ℝ) = ∑ d ∈ n.divisors, (n : ℝ) / d := by
    rw [ArithmeticFunction.sigma_one_apply, ← Nat.sum_div_divisors]
    push_cast
    refine sum_congr rfl fun d hd => ?_
    exact Nat.cast_div (Nat.dvd_of_mem_divisors hd)
      (by exact_mod_cast (Nat.pos_of_mem_divisors hd).ne')
  have hH : (harmonic n : ℝ) = ∑ d ∈ Icc 1 n, 1 / (d : ℝ) := by
    rw [harmonic_eq_sum_Icc]
    push_cast
    simp [one_div]
  rw [h1, hH, mul_sum]
  calc ∑ d ∈ n.divisors, (n : ℝ) / d = ∑ d ∈ n.divisors, (n : ℝ) * (1 / (d : ℝ)) :=
        sum_congr rfl fun d _ => by ring
    _ ≤ ∑ d ∈ Icc 1 n, (n : ℝ) * (1 / (d : ℝ)) := by
        refine sum_le_sum_of_subset_of_nonneg (fun d hd => ?_) fun d _ _ => by positivity
        exact mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hd, Nat.divisor_le hd⟩

/-- `σ(n) ≤ n (1 + log n)`. -/
theorem sigma_one_le (n : ℕ) :
    (ArithmeticFunction.sigma 1 n : ℝ) ≤ n * (1 + Real.log n) :=
  (sigma_one_le_harmonic n).trans
    (mul_le_mul_of_nonneg_left (harmonic_le_one_add_log n) (Nat.cast_nonneg n))

/-- `2^{Ω(n)} ≤ n` for `n ≠ 0`. -/
theorem two_pow_cardFactors_le {n : ℕ} (hn : n ≠ 0) :
    2 ^ ArithmeticFunction.cardFactors n ≤ n := by
  rw [ArithmeticFunction.cardFactors_apply]
  conv_rhs => rw [← Nat.prod_primeFactorsList hn]
  exact List.pow_card_le_prod _ _ fun p hp => (Nat.prime_of_mem_primeFactorsList hp).two_le

/-- `2^{ω(n)} ≤ d(n)` for `n ≠ 0`. -/
theorem two_pow_cardDistinctFactors_le {n : ℕ} (hn : n ≠ 0) :
    2 ^ ArithmeticFunction.cardDistinctFactors n ≤ ArithmeticFunction.sigma 0 n := by
  have hω : ArithmeticFunction.cardDistinctFactors n = #n.primeFactors := by
    rw [ArithmeticFunction.cardDistinctFactors_apply, Nat.primeFactors, List.card_toFinset]
  rw [hω, ArithmeticFunction.sigma_zero_apply, Nat.card_divisors hn]
  exact Finset.pow_card_le_prod _ _ _ fun p hp =>
    Nat.succ_le_succ ((Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd hn
      (Nat.dvd_of_mem_primeFactors hp))

end LeanClassics.SigmaOmegaBounds
