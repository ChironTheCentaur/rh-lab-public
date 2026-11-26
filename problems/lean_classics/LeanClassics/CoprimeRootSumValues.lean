import LeanClassics.CoprimeRootSumMul

/-!
# `c(q, n) = μ(q)` for `gcd(n, q) = 1`, and `c(q, 0) = φ(q)`

With `c q n = ∑_{0 ≤ k < q, gcd(k, q) = 1} exp(2πi kn/q)` (`CoprimeRootSumMul.c`):

`c_of_coprime`: if `q ≠ 0` and `gcd(n, q) = 1`, then `c(q, n) = μ(q)`.

`c_zero`: `c(q, 0) = φ(q)` for every `q`, with `φ` Mathlib's `Nat.totient`.

Proof. `c(q, n) = ∑_{e ∣ q, e ∣ n} μ(q/e) e` (`CoprimeRootSum.sum_coprime_exp`), and the only
common divisor of coprime `q` and `n` is `1`. At `n = 0` every term is `exp 0 = 1`, and the number
of `0 ≤ k < q` with `gcd(k, q) = 1` is `φ(q)` (Mathlib's definition of `Nat.totient`).
-/

open Finset Complex ArithmeticFunction Real
open scoped ArithmeticFunction.Moebius

noncomputable section

namespace LeanClassics.CoprimeRootSumValues

open LeanClassics.CoprimeRootSumMul (c)

/-- `c(q, n) = μ(q)` when `q ≠ 0` and `gcd(n, q) = 1`. -/
theorem c_of_coprime {q n : ℕ} (hq : q ≠ 0) (h : n.Coprime q) : c q n = (μ q : ℂ) := by
  rw [c, LeanClassics.CoprimeRootSum.sum_coprime_exp hq n]
  have h1 : {e ∈ q.divisors | e ∣ n} = {1} := by
    ext e
    simp only [mem_filter, Nat.mem_divisors, mem_singleton]
    constructor
    · rintro ⟨⟨heq, -⟩, hen⟩
      exact Nat.eq_one_of_dvd_coprimes h hen heq
    · rintro rfl
      exact ⟨⟨one_dvd q, hq⟩, one_dvd n⟩
  rw [h1, sum_singleton, Nat.div_one, Nat.cast_one, mul_one]

/-- `c(q, 0) = φ(q)`. -/
theorem c_zero (q : ℕ) : c q 0 = (q.totient : ℂ) := by
  simp only [c, Nat.cast_zero, mul_zero, zero_div, Complex.exp_zero, sum_const, nsmul_eq_mul,
    mul_one, Nat.totient]
  congr 2
  ext k
  simp only [mem_filter, Nat.coprime_comm]

end LeanClassics.CoprimeRootSumValues
