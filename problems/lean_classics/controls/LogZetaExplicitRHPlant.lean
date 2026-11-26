import LeanClassics.LogZetaExplicitRH
-- Control for LogZetaExplicitRH: every example before "Positive controls" MUST fail
-- (lines pinned in controls/plant_logzeta_explicit_rh.sh); the positive controls after it MUST NOT.
open Complex LeanClassics.LogZetaExplicitRH
open scoped ArithmeticFunction.vonMangoldt

-- 1. |ζ′/ζ| ≤ 1/2 on Re ≥ 2 (false: −ζ′/ζ(2) = ∑ Λ(n)/n² ≈ 0.570)
example {z : ℂ} (hz : 2 ≤ z.re) : ‖logDeriv riemannZeta z‖ ≤ 1 / 2 := norm_logDeriv_le_four hz
-- 2. on Re ≥ 1 (false: ζ′/ζ has a pole at 1)
example {z : ℂ} (hz : 1 ≤ z.re) : ‖logDeriv riemannZeta z‖ ≤ 4 := norm_logDeriv_le_four hz
-- 3. partial sums ≤ 1/2 (false for large N: they tend to ≈ 0.570)
example (N : ℕ) : ∑ n ∈ Finset.range N, ‖LSeries.term (fun n => (Λ n : ℂ)) 2 n‖ ≤ 1 / 2 := sum_range_le N
-- 4. the constant 2113 off the line (what is proved is 2114)
example (hRH : RiemannHypothesis) {T : ℝ} (hT : Real.exp (Real.exp 16) ≤ T) {σ : ℝ}
    (hσ : 1 / 2 + 16 / Real.log (Real.log T) ≤ σ) :
    |Real.log ‖riemannZeta (σ + T * I)‖| ≤ 2113 * (Real.log T / Real.log (Real.log T)) :=
  abs_log_norm_zeta_le_explicit hRH hT hσ
-- 5. the threshold exp 16 (what is proved needs exp(exp 16))
example (hRH : RiemannHypothesis) {T : ℝ} (hT : Real.exp 16 ≤ T) {σ : ℝ}
    (hσ : 1 / 2 + 16 / Real.log (Real.log T) ≤ σ) :
    |Real.log ‖riemannZeta (σ + T * I)‖| ≤ 2114 * (Real.log T / Real.log (Real.log T)) :=
  abs_log_norm_zeta_le_explicit hRH hT hσ
-- 6. the 1/ζ bound on the line (false: 1/ζ is unbounded near each zero)
example (hRH : RiemannHypothesis) {T : ℝ} (hT : Real.exp (Real.exp 16) ≤ T) {σ : ℝ}
    (hσ : 1 / 2 ≤ σ) :
    Real.log ‖(riemannZeta (σ + T * I))⁻¹‖ ≤ 2114 * (Real.log T / Real.log (Real.log T)) :=
  (log_norm_inv_zeta_le_explicit hRH hT hσ).1
-- 7. the constant 2112 on the line (what is proved is 2113)
example (hRH : RiemannHypothesis) {T : ℝ} (hT : Real.exp (Real.exp 16) ≤ T) :
    Real.log ‖riemannZeta (1 / 2 + T * I)‖ ≤ 2112 * (Real.log T / Real.log (Real.log T)) :=
  log_norm_zeta_half_le_explicit hRH hT
-- 8. unconditional (no RH hypothesis)
example {T : ℝ} (hT : Real.exp (Real.exp 16) ≤ T) :
    Real.log ‖riemannZeta (1 / 2 + T * I)‖ ≤ 2113 * (Real.log T / Real.log (Real.log T)) :=
  log_norm_zeta_half_le_explicit hT

-- Positive controls: the true statements, retyped, are accepted.
example {z : ℂ} (hz : 2 ≤ z.re) : ‖logDeriv riemannZeta z‖ ≤ 4 := norm_logDeriv_le_four hz
example (N : ℕ) : ∑ n ∈ Finset.range N, ‖LSeries.term (fun n => (Λ n : ℂ)) 2 n‖ ≤ 4 := sum_range_le N
example (hRH : RiemannHypothesis) {T : ℝ} (hT : Real.exp (Real.exp 16) ≤ T) {σ : ℝ}
    (hσ : 1 / 2 + 16 / Real.log (Real.log T) ≤ σ) :
    |Real.log ‖riemannZeta (σ + T * I)‖| ≤ 2114 * (Real.log T / Real.log (Real.log T)) :=
  abs_log_norm_zeta_le_explicit hRH hT hσ
example (hRH : RiemannHypothesis) {T : ℝ} (hT : Real.exp (Real.exp 16) ≤ T) {σ : ℝ}
    (hσ : 1 / 2 + 16 / Real.log (Real.log T) ≤ σ) :
    Real.log ‖(riemannZeta (σ + T * I))⁻¹‖ ≤ 2114 * (Real.log T / Real.log (Real.log T)) ∧
    ‖(riemannZeta (σ + T * I))⁻¹‖ ≤ Real.exp (2114 * (Real.log T / Real.log (Real.log T))) :=
  log_norm_inv_zeta_le_explicit hRH hT hσ
example (hRH : RiemannHypothesis) {T : ℝ} (hT : Real.exp (Real.exp 16) ≤ T) :
    Real.log ‖riemannZeta (1 / 2 + T * I)‖ ≤ 2113 * (Real.log T / Real.log (Real.log T)) :=
  log_norm_zeta_half_le_explicit hRH hT
