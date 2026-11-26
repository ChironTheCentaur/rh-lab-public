import LeanClassics.SigmaPowLSeries
import LeanClassics.SquarefreeLSeries

/-!
# `J_k = μ * n^k`: `∑_{d ∣ n} J_k(d) = n^k` and `∑ J_k(n)/n^s = ζ(s − k)/ζ(s)` for `Re s > k + 1`

Here `J_k(n) = ∑_{d ∣ n} μ(d) (n/d)^k` (`J`, defined in this file as the Dirichlet convolution
of Mathlib's `ArithmeticFunction.moebius` and `ArithmeticFunction.pow k`).

`sum_divisors_J`: for every natural `k` and `n ≥ 1`, `∑_{d ∣ n} J_k(d) = n^k`.

`LSeries_J`: for a natural `k` and `Re s > k + 1`, `∑_{n ≥ 1} J_k(n) n^{−s} = ζ(s − k)/ζ(s)`, and
the series converges absolutely. Only the range `Re s > k + 1` is proved here.

Proof. `ζ * μ = 1` (Mathlib's `coe_zeta_mul_moebius`). For the series, Mathlib's `LSeries_mul'`
with `SigmaPowLSeries.LSeries_pow` and `SquarefreeLSeries.LSeries_moebius`.
-/

open Complex ArithmeticFunction LSeries
open scoped LSeries.notation ArithmeticFunction.zeta ArithmeticFunction.Moebius

noncomputable section

namespace LeanClassics.MoebiusPowLSeries

/-- `J_k = μ * pow k`, so `J_k(n) = ∑_{d ∣ n} μ(d) (n/d)^k`. -/
def J (k : ℕ) : ArithmeticFunction ℤ := μ * ((pow k : ArithmeticFunction ℕ) : ArithmeticFunction ℤ)

lemma zeta_mul_J (k : ℕ) :
    (ζ : ArithmeticFunction ℤ) * J k = ((pow k : ArithmeticFunction ℕ) : ArithmeticFunction ℤ) := by
  rw [J, ← mul_assoc, coe_zeta_mul_moebius, one_mul]

/-- `∑_{d ∣ n} J_k(d) = n^k` for `n ≥ 1`. -/
theorem sum_divisors_J (k : ℕ) {n : ℕ} (hn : n ≠ 0) :
    ∑ d ∈ n.divisors, J k d = (n : ℤ) ^ k := by
  have h := congrArg (fun f : ArithmeticFunction ℤ => f n) (zeta_mul_J k)
  simp only [coe_zeta_mul_apply] at h
  rw [h, natCoe_apply, pow_apply, if_neg (by simp [hn])]
  push_cast
  rfl

/-- `∑ J_k(n) n^{−s} = ζ(s − k)/ζ(s)` for `Re s > k + 1`, with the series absolutely
convergent. -/
theorem LSeries_J {k : ℕ} {s : ℂ} (hs : k + 1 < s.re) :
    LSeries (fun n => (J k n : ℂ)) s = riemannZeta (s - k) / riemannZeta s ∧
      LSeriesSummable (fun n => (J k n : ℂ)) s := by
  set M : ArithmeticFunction ℂ := ((μ : ArithmeticFunction ℤ) : ArithmeticFunction ℂ)
  set P : ArithmeticFunction ℂ := ((pow k : ArithmeticFunction ℕ) : ArithmeticFunction ℂ)
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hs1 : 1 < s.re := by linarith
  have hM : ⇑M = fun n => (μ n : ℂ) := by funext n; simp [M]
  have hsM : LSeriesSummable ⇑M s := by
    rw [hM]
    exact LeanClassics.SquarefreeLSeries.lseriesSummable_of_abs_le_one
      (fun n => abs_moebius_le_one) hs1
  have hsP : LSeriesSummable ⇑P s :=
    (LSeriesSummable_congr s fun hn => SigmaPowLSeries.pow_coe_eq hn).mpr
      (SigmaPowLSeries.LSeriesSummable_pow hs)
  have hLP : LSeries ⇑P s = riemannZeta (s - k) := by
    rw [LSeries_congr (fun hn => SigmaPowLSeries.pow_coe_eq hn) s, SigmaPowLSeries.LSeries_pow hs]
  have h1 : (fun n => (J k n : ℂ)) = ⇑(M * P) := by
    have e : M * P = ((J k : ArithmeticFunction ℤ) : ArithmeticFunction ℂ) := by
      rw [J, intCoe_mul]
      congr 1
    funext n
    rw [e, intCoe_apply]
  refine ⟨?_, ?_⟩
  · rw [h1, LSeries_mul' hsM hsP, hM, LeanClassics.SquarefreeLSeries.LSeries_moebius hs1, hLP,
      div_eq_inv_mul]
  · rw [h1]; exact LSeriesSummable_mul hsM hsP

end LeanClassics.MoebiusPowLSeries
