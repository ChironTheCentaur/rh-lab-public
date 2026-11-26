import DbnConverse
-- Control for HeatFlowNormalizer: the lines marked FAIL must each fail; nothing else may.
open DbnConverse.HeatFlow.Normalizer Complex

-- 1. B'/B with +i/2 (sign flipped)
example (t : ℝ) {z : ℂ} (hz : 1 < z.im) : logDeriv (Bt t) z = I / 2 * β t (wOf z) := logDeriv_Bt t hz -- FAIL
-- 2. (B'/B)' = -β'/2 (wrong factor)
example (t : ℝ) {z : ℂ} (hz : 1 < z.im) : deriv (logDeriv (Bt t)) z = -β₁ t (wOf z) / 2 := deriv_logDeriv_Bt t hz -- FAIL
-- 3. B'/B without Im z > 1
example (t : ℝ) {z : ℂ} : logDeriv (Bt t) z = -I / 2 * β t (wOf z) := logDeriv_Bt t -- FAIL
-- 4. Re α(w) ≥ L (missing the 1/2)
example {z : ℂ} (hz : 1 < z.im) (hx : 0 < z.re) : Real.log (z.re / (4 * Real.pi)) ≤ (α (wOf z)).re := re_α_wOf_ge hz hx -- FAIL
-- 5. s_B'' without the t
example (t : ℝ) {z : ℂ} (hz : 1 < z.im) : deriv (deriv (sB t)) z = -(1 / 8) * α₂ (wOf z) := (deriv_sB t hz).2 -- FAIL
-- 6. M0'/M0 = α at Re s ≤ 1 allowed
example {s : ℂ} : HasDerivAt M0 (α s * M0 s) s := hasDerivAt_M0 -- FAIL
-- 7. ‖α'‖ bound with 1/(4R) leading term
example {s : ℂ} {R : ℝ} (hR : 0 < R) (hs : R ≤ ‖s‖) (hs1 : R ≤ ‖s - 1‖) : ‖α₁ s‖ ≤ 1 / (4 * R) + 3 / (2 * R ^ 2) := norm_α₁_le hR hs hs1 -- FAIL
-- 8. normalizer bound without t ≥ 0
example {t : ℝ} {z : ℂ} (hz : 1 < z.im) : ‖deriv (deriv (sB t)) z‖ = t / 8 * ‖α₂ (wOf z)‖ := by refine (normalizer_bounds ?_ hz).2.2.2 -- FAIL
-- passing controls
example (t : ℝ) {z : ℂ} (hz : 1 < z.im) : logDeriv (Bt t) z = -I / 2 * β t (wOf z) := logDeriv_Bt t hz
example {t : ℝ} (ht : 0 ≤ t) {z : ℂ} (hz : 1 < z.im) : ‖deriv (deriv (sB t)) z‖ = t / 8 * ‖α₂ (wOf z)‖ := (normalizer_bounds ht hz).2.2.2
