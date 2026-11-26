import LeanClassics.LogZetaSigmaB
-- Control for LogZetaSigmaB: every example before "Positive controls" MUST fail
-- (lines pinned in controls/plant_logzeta_sigma_b.sh); the positive controls after it MUST NOT.
open Complex LeanClassics.SBound LeanClassics.LogZetaSigmaRH LeanClassics.LogZetaSigmaB
open LeanClassics.SBMGen (ZeroFreeRight)

-- 1. exponent (1 − σ)/(1 − b)² instead of (1 − σ)/(1 − b)
example {b : ℝ} (hH : ZeroFreeRight b) (hb : 0 < b) {σ : ℝ} (h1 : b < σ) (h2 : σ < 1) :
    ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T → |Real.log ‖riemannZeta (σ + T * I)‖|
      ≤ C * (Real.log T ^ ((1 - σ) / (1 - b) ^ 2) / Real.log (Real.log T)) :=
  abs_log_norm_zeta_le_b hH hb h1 h2
-- 2. no zero-free hypothesis
example {b : ℝ} (hb : 0 < b) {σ : ℝ} (h1 : b < σ) (h2 : σ < 1) :
    ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T → |Real.log ‖riemannZeta (σ + T * I)‖|
      ≤ C * (Real.log T ^ ((1 - σ) / (1 - b)) / Real.log (Real.log T)) :=
  abs_log_norm_zeta_le_b hb h1 h2
-- 3. σ = b allowed (b ≤ σ)
example {b : ℝ} (hH : ZeroFreeRight b) (hb : 0 < b) {σ : ℝ} (h1 : b ≤ σ) (h2 : σ < 1) :
    ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T → |Real.log ‖riemannZeta (σ + T * I)‖|
      ≤ C * (Real.log T ^ ((1 - σ) / (1 - b)) / Real.log (Real.log T)) :=
  abs_log_norm_zeta_le_b hH hb h1 h2
-- 4. Hadamard's real part with the wrong sign (ρ.re − s.re)
example {s : ℂ} (h0 : s ≠ 0) (hs1 : s ≠ 1) (hζ : riemannZeta s ≠ 0) :
    HasSum (fun ρ : LeanClassics.ZeroSum.StripZero => ‖mult ρ‖ * ((ρ.1.re - s.re) / ‖s - ρ.1‖ ^ 2))
      (logDeriv riemannZeta s + 1 / s + 1 / (s - 1) + logDeriv Gammaℝ s).re :=
  hasSum_P_gen h0 hs1 hζ
-- 5. absorption condition 4 y^{b−σ} ≤ σ − b (the proof needs 8)
example {b : ℝ} (hH : ZeroFreeRight b) (hb : 0 ≤ b) {M : ℝ}
    (hM : ∀ z : ℂ, 2 ≤ z.re → ‖logDeriv riemannZeta z‖ ≤ M) {y T σ : ℝ} (hy : 1 < y)
    (hxT : Real.exp 1 * y ≤ T) (hσ : b < σ) (hσ4 : σ ≤ 4) (hq : 4 * y ^ (b - σ) ≤ σ - b) :
    ‖logDeriv riemannZeta (pt T σ)‖
      ≤ 2 * (M + 6 + 2 * g (Real.exp 1 * y) σ)
        + 8 * y ^ (b - σ) / (σ - b) * (Real.log (T + 3) + 6) :=
  norm_logDeriv_le_b hH hb hM hy hxT hσ hσ4 hq
-- 6. explicit constant 3(M + 6) (b-form proves 4(M + 6), valid for every σ > b ≥ 0)
example {b : ℝ} (hH : ZeroFreeRight b) (hb : 0 ≤ b) {M : ℝ}
    (hM : ∀ z : ℂ, 2 ≤ z.re → ‖logDeriv riemannZeta z‖ ≤ M) {y T σ : ℝ} (hy : 1 < y)
    (hxT : Real.exp 1 * y ≤ T) (hσ : b < σ) (hq : 8 * y ^ (b - σ) ≤ σ - b) :
    |Real.log ‖riemannZeta (pt T σ)‖|
      ≤ 2 + 3 * (M + 6) + 4 * h (Real.exp 1 * y) σ
        + 8 * (Real.log (T + 3) + 6) / (σ - b) * (y ^ (b - σ) / Real.log y) :=
  abs_log_norm_le_b hH hb hM hy hxT hσ hq
-- 7. ζ′/ζ with exponent (1 − σ)/(1 − b) − 1/2
example {b : ℝ} (hH : ZeroFreeRight b) (hb : 0 < b) {σ : ℝ} (h1 : b < σ) (h2 : σ < 1) :
    ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T →
      ‖logDeriv riemannZeta (σ + T * I)‖ ≤ C * Real.log T ^ ((1 - σ) / (1 - b) - 1 / 2) :=
  norm_logDeriv_zeta_le_b hH hb h1 h2

-- Positive controls: the true statements, retyped, are accepted.
example {b : ℝ} (hH : ZeroFreeRight b) (hb : 0 < b) {σ : ℝ} (h1 : b < σ) (h2 : σ < 1) :
    ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T → |Real.log ‖riemannZeta (σ + T * I)‖|
      ≤ C * (Real.log T ^ ((1 - σ) / (1 - b)) / Real.log (Real.log T)) :=
  abs_log_norm_zeta_le_b hH hb h1 h2
example {b : ℝ} (hH : ZeroFreeRight b) (hb : 0 < b) {σ : ℝ} (h1 : b < σ) (h2 : σ < 1) :
    (fun T : ℝ => Real.log ‖(riemannZeta (σ + T * I))⁻¹‖) =O[Filter.atTop]
      fun T => Real.log T ^ ((1 - σ) / (1 - b)) / Real.log (Real.log T) :=
  log_norm_inv_zeta_isBigO_b hH hb h1 h2
example {b : ℝ} (hH : ZeroFreeRight b) (hb : 0 < b) {σ : ℝ} (h1 : b < σ) (h2 : σ < 1) :
    ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T →
      ‖logDeriv riemannZeta (σ + T * I)‖ ≤ C * Real.log T ^ ((1 - σ) / (1 - b)) :=
  norm_logDeriv_zeta_le_b hH hb h1 h2
example {s : ℂ} (h0 : s ≠ 0) (hs1 : s ≠ 1) (hζ : riemannZeta s ≠ 0) :
    HasSum (fun ρ : LeanClassics.ZeroSum.StripZero => ‖mult ρ‖ * ((s.re - ρ.1.re) / ‖s - ρ.1‖ ^ 2))
      (logDeriv riemannZeta s + 1 / s + 1 / (s - 1) + logDeriv Gammaℝ s).re :=
  hasSum_P_gen h0 hs1 hζ
