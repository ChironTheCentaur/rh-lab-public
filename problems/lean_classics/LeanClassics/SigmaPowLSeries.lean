import Mathlib

/-!
# `∑ σ_k(n)/n^s = ζ(s) ζ(s − k)` for `Re s > k + 1`

`LSeries_sigma`: for a natural `k` and `Re s > k + 1`,
`∑_{n ≥ 1} σ_k(n) n^{−s} = ζ(s) ζ(s − k)`, where `σ_k(n) = ∑_{d ∣ n} d^k` is Mathlib's
`ArithmeticFunction.sigma k`, and the series converges absolutely.
Only the range `Re s > k + 1` is proved here.

`LSeries_pow`: for `Re s > k + 1`, `∑_{n ≥ 1} n^k n^{−s} = ζ(s − k)`.

Proof. `n^k n^{−s} = n^{−(s − k)}` termwise. `σ_k = ζ * pow k` (Mathlib's
`zeta_mul_pow_eq_sigma`), then Mathlib's `LSeries_mul'`.
-/

open Complex ArithmeticFunction LSeries
open scoped LSeries.notation ArithmeticFunction.zeta ArithmeticFunction.sigma

noncomputable section

namespace LeanClassics.SigmaPowLSeries

lemma term_pow_eq (k : ℕ) (s : ℂ) (n : ℕ) :
    term (fun n : ℕ => ((n ^ k : ℕ) : ℂ)) s n = term (fun n => ((ζ n : ℕ) : ℂ)) (s - k) n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  rw [term_of_ne_zero hn, term_of_ne_zero hn, zeta_apply_ne hn]
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn
  have e : (n : ℂ) ^ s = (n : ℂ) ^ (s - k) * (n : ℂ) ^ k := by
    conv_lhs => rw [show s = (s - k) + k by ring]
    rw [cpow_add _ _ hn', cpow_natCast]
  rw [e]
  push_cast
  field_simp

lemma LSeriesSummable_pow {k : ℕ} {s : ℂ} (hs : k + 1 < s.re) :
    LSeriesSummable (fun n : ℕ => ((n ^ k : ℕ) : ℂ)) s := by
  have h : 1 < (s - k).re := by simp; linarith
  have := LSeriesSummable_zeta_iff.mpr h
  unfold LSeriesSummable at this ⊢
  convert this using 1
  funext n
  exact term_pow_eq k s n

/-- `∑ n^k n^{−s} = ζ(s − k)` for `Re s > k + 1`. -/
theorem LSeries_pow {k : ℕ} {s : ℂ} (hs : k + 1 < s.re) :
    LSeries (fun n : ℕ => ((n ^ k : ℕ) : ℂ)) s = riemannZeta (s - k) := by
  have h : 1 < (s - k).re := by simp; linarith
  rw [← LSeries_zeta_eq_riemannZeta h, LSeries, LSeries]
  exact tsum_congr fun n => term_pow_eq k s n

lemma sigma_eq_mul (k : ℕ) :
    (fun n => ((σ k n : ℕ) : ℂ)) =
      ⇑(((ζ : ArithmeticFunction ℕ) : ArithmeticFunction ℂ) *
        ((pow k : ArithmeticFunction ℕ) : ArithmeticFunction ℂ)) := by
  rw [← zeta_mul_pow_eq_sigma]
  funext n; simp only [← natCoe_mul, natCoe_apply]

lemma pow_coe_eq {k n : ℕ} (hn : n ≠ 0) :
    ((pow k : ArithmeticFunction ℕ) : ArithmeticFunction ℂ) n = ((n ^ k : ℕ) : ℂ) := by
  simp [pow_apply, hn]

/-- `∑ σ_k(n) n^{−s} = ζ(s) ζ(s − k)` for `Re s > k + 1`, with the series absolutely
convergent. -/
theorem LSeries_sigma {k : ℕ} {s : ℂ} (hs : k + 1 < s.re) :
    LSeries (fun n => ((σ k n : ℕ) : ℂ)) s = riemannZeta s * riemannZeta (s - k) ∧
      LSeriesSummable (fun n => ((σ k n : ℕ) : ℂ)) s := by
  set Z : ArithmeticFunction ℂ := ((ζ : ArithmeticFunction ℕ) : ArithmeticFunction ℂ)
  set P : ArithmeticFunction ℂ := ((pow k : ArithmeticFunction ℕ) : ArithmeticFunction ℂ)
  have hZ : ⇑Z = fun n => ((ζ n : ℕ) : ℂ) := by funext n; simp [Z]
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hs1 : 1 < s.re := by linarith
  have hsZ : LSeriesSummable ⇑Z s := by rw [hZ]; exact LSeriesSummable_zeta_iff.mpr hs1
  have hsP : LSeriesSummable ⇑P s :=
    (LSeriesSummable_congr s fun hn => pow_coe_eq hn).mpr (LSeriesSummable_pow hs)
  have hLP : LSeries ⇑P s = riemannZeta (s - k) := by
    rw [LSeries_congr (fun hn => pow_coe_eq hn) s, LSeries_pow hs]
  refine ⟨?_, ?_⟩
  · rw [sigma_eq_mul, LSeries_mul' hsZ hsP, hZ, LSeries_zeta_eq_riemannZeta hs1, hLP]
  · rw [sigma_eq_mul]; exact LSeriesSummable_mul hsZ hsP

end LeanClassics.SigmaPowLSeries
