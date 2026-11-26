import LeanClassics.LogZetaSigmaRH
-- Control for LogZetaSigmaRH: every example before "Positive controls" MUST fail
-- (lines pinned in controls/plant_logzeta_sigma_rh.sh); the positive controls after it MUST NOT.
open Complex LeanClassics.SBound LeanClassics.LogZetaSigmaRH

-- 1. exponent 1 − 2σ instead of 2 − 2σ
example (hRH : RiemannHypothesis) {σ : ℝ} (h1 : 1 / 2 < σ) (h2 : σ < 1) : ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T →
    |Real.log ‖riemannZeta (σ + T * I)‖| ≤ C * (Real.log T ^ (1 - 2 * σ) / Real.log (Real.log T)) :=
  abs_log_norm_zeta_sigma_le hRH h1 h2
-- 2. unconditional (no RH hypothesis)
example {σ : ℝ} (h1 : 1 / 2 < σ) (h2 : σ < 1) : ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T →
    |Real.log ‖riemannZeta (σ + T * I)‖| ≤ C * (Real.log T ^ (2 - 2 * σ) / Real.log (Real.log T)) :=
  abs_log_norm_zeta_sigma_le h1 h2
-- 3. σ < 1 dropped
example (hRH : RiemannHypothesis) {σ : ℝ} (h1 : 1 / 2 < σ) : ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T →
    |Real.log ‖riemannZeta (σ + T * I)‖| ≤ C * (Real.log T ^ (2 - 2 * σ) / Real.log (Real.log T)) :=
  abs_log_norm_zeta_sigma_le hRH h1
-- 4. the explicit constant 3(M + 5) (it is 3(M + 6))
example (hRH : RiemannHypothesis) {M : ℝ}
    (hM : ∀ z : ℂ, 2 ≤ z.re → ‖logDeriv riemannZeta z‖ ≤ M) {y T σ : ℝ} (hy : 1 < y)
    (hxT : Real.exp 1 * y ≤ T) (hσ : 1 / 2 < σ) (hq : 8 * y ^ (1 / 2 - σ) ≤ σ - 1 / 2) :
    |Real.log ‖riemannZeta (pt T σ)‖|
      ≤ 2 + 3 * (M + 5) + 4 * h (Real.exp 1 * y) σ
        + 8 * (Real.log (T + 3) + 6) / (σ - 1 / 2) * (y ^ (1 / 2 - σ) / Real.log y) :=
  abs_log_norm_le_sigma hRH hM hy hxT hσ hq
-- 5. a retyped hypothesis: absorption condition 4 y^{1/2−σ} ≤ σ − 1/2 (what is proved needs 8)
example (hRH : RiemannHypothesis) {M : ℝ}
    (hM : ∀ z : ℂ, 2 ≤ z.re → ‖logDeriv riemannZeta z‖ ≤ M) {y T σ : ℝ} (hy : 1 < y)
    (hxT : Real.exp 1 * y ≤ T) (hσ : 1 / 2 < σ) (hσ4 : σ ≤ 4)
    (hq : 4 * y ^ (1 / 2 - σ) ≤ σ - 1 / 2) :
    ‖logDeriv riemannZeta (pt T σ)‖
      ≤ 2 * (M + 6 + 2 * g (Real.exp 1 * y) σ)
        + 8 * y ^ (1 / 2 - σ) / (σ - 1 / 2) * (Real.log (T + 3) + 6) :=
  norm_logDeriv_le hRH hM hy hxT hσ hσ4 hq
-- 6. ζ′/ζ with exponent 1 − σ
example (hRH : RiemannHypothesis) {σ : ℝ} (h1 : 1 / 2 < σ) (h2 : σ < 1) : ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T →
    ‖logDeriv riemannZeta (σ + T * I)‖ ≤ C * Real.log T ^ (1 - σ) :=
  norm_logDeriv_zeta_sigma_le hRH h1 h2
-- 7. Chebyshev with constant log 4 + 3
example {x σ : ℝ} (hx : 1 ≤ x) (h0 : 0 ≤ σ) (h1 : σ < 1) :
    g x σ ≤ (Real.log 4 + 3) * x ^ (1 - σ) / (1 - σ) := g_le hx h0 h1
-- 8. the split with 1 · g z (the proof needs 2, as 1/log 2 > 1)
example (x : ℝ) {z : ℝ} (hz : 1 < z) (σ : ℝ) : h x σ ≤ g z σ + g x σ / Real.log z := h_le x hz σ
-- 9. the 1/ζ big-O without the log log
example (hRH : RiemannHypothesis) {σ : ℝ} (h1 : 1 / 2 < σ) (h2 : σ < 1) :
    (fun T : ℝ => Real.log ‖(riemannZeta (σ + T * I))⁻¹‖) =O[Filter.atTop]
      fun T => Real.log T ^ (2 - 2 * σ) / Real.log (Real.log T) ^ 2 :=
  log_norm_inv_zeta_sigma_isBigO hRH h1 h2

-- Positive controls: the true statements, retyped, are accepted.
example (hRH : RiemannHypothesis) {σ : ℝ} (h1 : 1 / 2 < σ) (h2 : σ < 1) : ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T →
    |Real.log ‖riemannZeta (σ + T * I)‖| ≤ C * (Real.log T ^ (2 - 2 * σ) / Real.log (Real.log T)) :=
  abs_log_norm_zeta_sigma_le hRH h1 h2
example (hRH : RiemannHypothesis) :
    (fun T : ℝ => Real.log ‖(riemannZeta (((3 / 4 : ℝ) : ℂ) + T * I))⁻¹‖) =O[Filter.atTop]
      fun T => Real.log T ^ (2 - 2 * (3 / 4 : ℝ)) / Real.log (Real.log T) :=
  log_norm_inv_zeta_sigma_isBigO (σ := 3 / 4) hRH (by norm_num) (by norm_num)
example (hRH : RiemannHypothesis) {σ : ℝ} (h1 : 1 / 2 < σ) (h2 : σ < 1) : ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T →
    ‖logDeriv riemannZeta (σ + T * I)‖ ≤ C * Real.log T ^ (2 - 2 * σ) :=
  norm_logDeriv_zeta_sigma_le hRH h1 h2
example (hRH : RiemannHypothesis) {σ : ℝ} (h1 : 1 / 2 < σ) (h2 : σ < 1) : ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T →
      ‖riemannZeta (σ + T * I)‖
          ≤ Real.exp (C * (Real.log T ^ (2 - 2 * σ) / Real.log (Real.log T))) ∧
        ‖(riemannZeta (σ + T * I))⁻¹‖
          ≤ Real.exp (C * (Real.log T ^ (2 - 2 * σ) / Real.log (Real.log T))) :=
  norm_zeta_sigma_le_exp hRH h1 h2
example {x σ : ℝ} (hx : 1 ≤ x) (h0 : 0 ≤ σ) (h1 : σ < 1) :
    g x σ ≤ (Real.log 4 + 4) * x ^ (1 - σ) / (1 - σ) := g_le hx h0 h1
example (x : ℝ) {z : ℝ} (hz : 1 < z) (σ : ℝ) : h x σ ≤ 2 * g z σ + g x σ / Real.log z := h_le x hz σ
