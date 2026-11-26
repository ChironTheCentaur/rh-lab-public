import Mathlib

/-!
# For `σ > 1`, `|ζ'/ζ(σ + it)| ≤ |ζ'/ζ(σ)|`

`norm_logDeriv_le`: for `σ > 1` and real `t`,
`|ζ'(σ + it)/ζ(σ + it)| ≤ |ζ'(σ)/ζ(σ)|`.

Proof. Mathlib's `LSeries_vonMangoldt_eq_deriv_riemannZeta_div` writes `−ζ'/ζ(s)` as
`∑ Λ(n) n^{−s}` for `Re s > 1`; take norms termwise, and note that at the real point `σ` every
term is the nonnegative real `Λ(n) n^{−σ}`.
-/

open Complex Real Set Filter Topology ArithmeticFunction LSeries
open scoped LSeries.notation

noncomputable section

namespace LeanClassics.ZetaLogDerivReal

/-- At a real point the von Mangoldt terms are the norms of the terms at `σ + it`. -/
lemma term_real {σ : ℝ} (t : ℝ) (n : ℕ) :
    term ↗Λ (σ : ℂ) n =
      ((‖term ↗Λ ((σ : ℂ) + t * I) n‖ : ℝ) : ℂ) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  rw [term_of_ne_zero hn, norm_term_eq, if_neg hn]
  have hre : ((σ : ℂ) + t * I).re = σ := by simp
  rw [hre, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg vonMangoldt_nonneg]
  rw [Complex.ofReal_div, Complex.ofReal_cpow (Nat.cast_nonneg n)]
  simp

/-- **`|ζ'/ζ(σ + it)| ≤ |ζ'/ζ(σ)|` for `σ > 1`.** -/
theorem norm_logDeriv_le {σ : ℝ} (hσ : 1 < σ) (t : ℝ) :
    ‖deriv riemannZeta ((σ : ℂ) + t * I) / riemannZeta ((σ : ℂ) + t * I)‖ ≤
      ‖deriv riemannZeta (σ : ℂ) / riemannZeta (σ : ℂ)‖ := by
  have hs : 1 < ((σ : ℂ) + t * I).re := by simpa using hσ
  have hs0 : 1 < (σ : ℂ).re := by simpa using hσ
  have e1 := LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs
  have e0 := LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs0
  rw [← norm_neg, neg_div', ← e1, ← norm_neg (deriv riemannZeta (σ : ℂ) / _), neg_div', ← e0]
  have hsum := (LSeriesSummable_vonMangoldt hs).norm
  have hL0 : LSeries ↗Λ (σ : ℂ) =
      ((∑' n, ‖term ↗Λ ((σ : ℂ) + t * I) n‖ : ℝ) : ℂ) := by
    rw [Complex.ofReal_tsum]
    exact tsum_congr fun n => term_real t n
  rw [hL0, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (tsum_nonneg fun _ => norm_nonneg _)]
  exact norm_tsum_le_tsum_norm hsum

end LeanClassics.ZetaLogDerivReal
