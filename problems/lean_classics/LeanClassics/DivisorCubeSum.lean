import Mathlib

/-!
# `∑_{d ∣ n} d(d)³ = (∑_{d ∣ n} d(d))²`

`sum_sigma_zero_cube_eq`: for every natural `n`, `∑_{d ∣ n} d(d)³ = (∑_{d ∣ n} d(d))²`, where
`d(m)` is the number of divisors of `m` (Mathlib's `ArithmeticFunction.sigma 0`).

Proof. Both sides are multiplicative in `n` (Mathlib's `IsMultiplicative.pmul`), so it suffices
to check prime powers (`IsMultiplicative.eq_iff_eq_on_prime_powers`): there the identity is
`∑_{j ≤ i} (j + 1)³ = ((i + 1)(i + 2)/2)²`, by induction on `i`.
-/

open ArithmeticFunction Finset
open scoped ArithmeticFunction.zeta ArithmeticFunction.sigma

noncomputable section

namespace LeanClassics.DivisorCubeSum

/-- `S(n) = ∑_{d ∣ n} d(d)`. -/
def S : ArithmeticFunction ℕ := (ζ : ArithmeticFunction ℕ) * σ 0

lemma isMultiplicative_S : IsMultiplicative S :=
  isMultiplicative_zeta.mul isMultiplicative_sigma

lemma sum_cube (i : ℕ) :
    4 * ∑ j ∈ range (i + 1), (j + 1) ^ 3 = ((i + 1) * (i + 2)) ^ 2 := by
  induction i with
  | zero => simp
  | succ i ih => rw [sum_range_succ, mul_add, ih]; ring

lemma sum_lin (i : ℕ) : 2 * ∑ j ∈ range (i + 1), (j + 1) = (i + 1) * (i + 2) := by
  induction i with
  | zero => simp
  | succ i ih => rw [sum_range_succ, mul_add, ih]; ring

/-- `∑_{d ∣ n} d(d)³ = (∑_{d ∣ n} d(d))²`. -/
theorem sum_sigma_zero_cube_eq (n : ℕ) :
    ∑ d ∈ n.divisors, σ 0 d ^ 3 = (∑ d ∈ n.divisors, σ 0 d) ^ 2 := by
  have hL : IsMultiplicative ((ζ : ArithmeticFunction ℕ) * (σ 0).ppow 3) :=
    isMultiplicative_zeta.mul (isMultiplicative_sigma.ppow)
  have hR : IsMultiplicative (S.ppow 2) := isMultiplicative_S.ppow
  have h : (ζ : ArithmeticFunction ℕ) * (σ 0).ppow 3 = S.ppow 2 := by
    rw [IsMultiplicative.eq_iff_eq_on_prime_powers _ hL _ hR]
    intro p i hp
    rw [ppow_apply (by norm_num), S, zeta_mul_apply, zeta_mul_apply,
      Nat.sum_divisors_prime_pow hp, Nat.sum_divisors_prime_pow hp]
    simp only [ppow_apply (show 0 < 3 by norm_num), sigma_zero_apply_prime_pow hp]
    have h4 : 4 * ∑ j ∈ range (i + 1), (j + 1) ^ 3 = 4 * (∑ j ∈ range (i + 1), (j + 1)) ^ 2 := by
      rw [sum_cube, ← sum_lin]; ring
    exact Nat.eq_of_mul_eq_mul_left (by norm_num) h4
  have h1 := congrArg (fun f : ArithmeticFunction ℕ => f n) h
  simp only [zeta_mul_apply, ppow_apply (show 0 < 3 by norm_num),
    ppow_apply (show 0 < 2 by norm_num), S] at h1
  exact h1

end LeanClassics.DivisorCubeSum
