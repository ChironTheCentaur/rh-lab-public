import LeanClassics.CoprimeRootSumMul

/-!
# `∑_{d ∣ m} c(d, n) = m [m ∣ n]`

With `c q n = ∑_{0 ≤ k < q, gcd(k, q) = 1} exp(2πi kn/q)` (`CoprimeRootSumMul.c`):

`sum_divisors_c`: for all natural `m` and `n`, `∑_{d ∣ m} c(d, n) = m` if `m ∣ n` and `0`
otherwise.

Proof. `c(·, n) = μ * g_n` (`CoprimeRootSumMul.c_eq_mul_apply`), so summing over divisors gives
`ζ * μ * g_n = g_n` (Mathlib's `ArithmeticFunction.coe_zeta_mul_coe_moebius`).
-/

open Finset Complex ArithmeticFunction Real
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

noncomputable section

namespace LeanClassics.CoprimeRootSumDivisors

open LeanClassics.CoprimeRootSumMul (c g g_apply c_eq_mul_apply)

/-- `∑_{d ∣ m} c(d, n) = m [m ∣ n]`. -/
theorem sum_divisors_c (m n : ℕ) :
    ∑ d ∈ m.divisors, c d n = if m ∣ n then (m : ℂ) else 0 := by
  have h : ((ζ : ArithmeticFunction ℂ) * ((μ : ArithmeticFunction ℂ) * g n)) m = g n m := by
    rw [← mul_assoc, coe_zeta_mul_coe_moebius, one_mul]
  rw [coe_zeta_mul_apply, g_apply] at h
  rw [← h]
  exact sum_congr rfl fun d _ => c_eq_mul_apply d n

end LeanClassics.CoprimeRootSumDivisors
