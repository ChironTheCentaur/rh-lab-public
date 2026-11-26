import LeanClassics.CoprimeRootSumMul

/-!
# `c(p^k, n)` for a prime power

With `c q n = ∑_{0 ≤ k < q, gcd(k, q) = 1} exp(2πi kn/q)` (`CoprimeRootSumMul.c`):

`c_prime_pow`: for a prime `p`, `k ≥ 1` and every natural `n`,
`c(p^k, n) = p^k [p^k ∣ n] − p^{k − 1} [p^{k − 1} ∣ n]`.

So `c(p^k, n) = p^k − p^{k − 1}` if `p^k ∣ n`, `−p^{k − 1}` if `p^{k − 1} ∣ n` but `p^k ∤ n`, and
`0` otherwise.

Proof. `c(p^k, n) = ∑_{e ∣ p^k, e ∣ n} μ(p^k/e) e` (`CoprimeRootSum.sum_coprime_exp`), the divisors
of `p^k` are `p^i`, `i ≤ k` (Mathlib's `Nat.divisors_prime_pow`), and `μ(p^j) = 0` for `j ≥ 2`
(Mathlib's `ArithmeticFunction.moebius_apply_prime_pow`).
-/

open Finset Complex ArithmeticFunction Real
open scoped ArithmeticFunction.Moebius

noncomputable section

namespace LeanClassics.CoprimeRootSumPrimePow

open LeanClassics.CoprimeRootSumMul (c)

/-- `c(p^k, n) = p^k [p^k ∣ n] − p^{k − 1} [p^{k − 1} ∣ n]` for a prime `p` and `k ≥ 1`. -/
theorem c_prime_pow {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) (n : ℕ) :
    c (p ^ k) n = (if p ^ k ∣ n then ((p ^ k : ℕ) : ℂ) else 0) -
      (if p ^ (k - 1) ∣ n then ((p ^ (k - 1) : ℕ) : ℂ) else 0) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  rw [c, LeanClassics.CoprimeRootSum.sum_coprime_exp (pow_ne_zero _ hp.ne_zero) n, sum_filter,
    Nat.divisors_prime_pow hp, sum_map]
  simp only [Function.Embedding.coeFn_mk]
  rw [sum_range_succ, sum_range_succ]
  have h0 : ∑ i ∈ range m, (if p ^ i ∣ n then (μ (p ^ (m + 1) / p ^ i) : ℂ) * ((p ^ i : ℕ) : ℂ)
      else 0) = 0 := by
    refine sum_eq_zero fun i hi => ?_
    have hi' := mem_range.mp hi
    rw [Nat.pow_div (by omega) hp.pos, moebius_apply_prime_pow hp (by omega)]
    simp [show m + 1 - i ≠ 1 by omega]
  rw [h0, zero_add, Nat.pow_div (by omega) hp.pos, Nat.pow_div le_rfl hp.pos,
    show m + 1 - m = 1 by omega, Nat.sub_self, moebius_apply_prime_pow hp one_ne_zero, if_pos rfl,
    pow_zero, moebius_apply_one, show m + 1 - 1 = m by omega]
  split_ifs <;> push_cast <;> ring

end LeanClassics.CoprimeRootSumPrimePow
