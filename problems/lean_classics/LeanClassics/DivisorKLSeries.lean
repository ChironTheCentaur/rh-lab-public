import Mathlib

/-!
# `∑ d_k(n)/n^s = ζ(s)^k` for `Re s > 1`

Here `d_k = ζ^k`, the `k`-th power of Mathlib's `ArithmeticFunction.zeta` under Dirichlet
convolution.

`zeta_sq_eq_sigma_zero`: `d_2 = d`, the number of divisors (Mathlib's `ArithmeticFunction.sigma 0`).

`LSeries_zeta_pow`: for every natural `k` and `Re s > 1`, `∑_{n ≥ 1} d_k(n) n^{−s} = ζ(s)^k`, and
the series converges absolutely.

Proof. Induction on `k` with Mathlib's `LSeries_mul'` and `LSeriesSummable_mul`; `k = 0` is the
unit `δ`, whose series is `1` (Mathlib's `LSeries_delta`).
-/

open Complex ArithmeticFunction LSeries
open scoped LSeries.notation ArithmeticFunction.zeta ArithmeticFunction.sigma

noncomputable section

namespace LeanClassics.DivisorKLSeries

/-- `d_2 = d`. -/
theorem zeta_sq_eq_sigma_zero : (ζ : ArithmeticFunction ℕ) ^ 2 = σ 0 := by
  rw [sq, ← zeta_mul_pow_eq_sigma, pow_zero_eq_zeta]

/-- `∑ d_k(n) n^{−s} = ζ(s)^k` for `Re s > 1`, with the series absolutely convergent. -/
theorem LSeries_zeta_pow (k : ℕ) {s : ℂ} (hs : 1 < s.re) :
    LSeries (fun n => (((ζ : ArithmeticFunction ℕ) ^ k) n : ℂ)) s = riemannZeta s ^ k ∧
      LSeriesSummable (fun n => (((ζ : ArithmeticFunction ℕ) ^ k) n : ℂ)) s := by
  set Z : ArithmeticFunction ℂ := ((ζ : ArithmeticFunction ℕ) : ArithmeticFunction ℂ)
  have hZ : ⇑Z = fun n => ((ζ n : ℕ) : ℂ) := by funext n; simp [Z]
  have hsZ : LSeriesSummable ⇑Z s := by rw [hZ]; exact LSeriesSummable_zeta_iff.mpr hs
  have hLZ : LSeries ⇑Z s = riemannZeta s := by rw [hZ]; exact LSeries_zeta_eq_riemannZeta hs
  have hc : ∀ j : ℕ, (fun n => (((ζ : ArithmeticFunction ℕ) ^ j) n : ℂ)) = ⇑(Z ^ j) := by
    have hp : ∀ j : ℕ, (((ζ : ArithmeticFunction ℕ) ^ j : ArithmeticFunction ℕ) :
        ArithmeticFunction ℂ) = Z ^ j := by
      intro j
      induction j with
      | zero => rw [pow_zero, pow_zero, natCoe_one]
      | succ j ih => rw [pow_succ, pow_succ, natCoe_mul, ih]
    intro j
    funext n
    rw [← hp j, natCoe_apply]
  simp only [hc]
  induction k with
  | zero =>
    rw [pow_zero, pow_zero]
    have h1 : ⇑(1 : ArithmeticFunction ℂ) = δ := one_eq_delta
    rw [h1, LSeries_delta]
    refine ⟨rfl, ?_⟩
    unfold LSeriesSummable
    rw [show term δ s = fun n => if n = 1 then 1 else 0 from funext (term_delta s)]
    exact (hasSum_ite_eq 1 1).summable
  | succ k ih =>
    obtain ⟨ihL, ihS⟩ := ih
    rw [pow_succ, pow_succ]
    exact ⟨by rw [LSeries_mul' ihS hsZ, ihL, hLZ], LSeriesSummable_mul ihS hsZ⟩

end LeanClassics.DivisorKLSeries
