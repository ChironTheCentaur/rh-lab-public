import DbnConverse
-- Control for HeatFlowReflect: the lines marked FAIL must each fail; nothing else may.
open DbnConverse.HeatFlow.Normalizer Complex Set ComplexConjugate

-- 1. |γ| ≤ e^{+my} (sign of the exponent flipped)
example (t : ℝ) {z : ℂ} {m : ℝ} (hx : z.re ≠ 0) (hy : 0 ≤ z.im) (hb : ∀ τ ∈ Icc 0 z.im, m ≤ (β t (wOf z - z.im + τ)).re) : ‖gam t z‖ ≤ Real.exp (m * z.im) := norm_gam_le t hx hy hb -- FAIL
-- 2. γ bound without Re z ≠ 0 (segment may meet the real axis)
example (t : ℝ) {z : ℂ} {m : ℝ} (hy : 0 ≤ z.im) (hb : ∀ τ ∈ Icc 0 z.im, m ≤ (β t (wOf z - z.im + τ)).re) : ‖gam t z‖ ≤ Real.exp (-(m * z.im)) := by refine norm_gam_le t ?_ hy hb -- FAIL
-- 3. conj v = w + y (wrong side)
example (z : ℂ) : conj (vOf z) = wOf z + z.im := conj_vOf z -- FAIL
-- 4. M_t reflection without Im s ≠ 0
example (t : ℝ) {s : ℂ} : Mt t (conj s) = conj (Mt t s) := by refine Mt_conj t ?_ -- FAIL
-- 5. norm growth with e^{2mh}
example {F b : ℝ → ℂ} {m h : ℝ} (hh : 0 ≤ h) (hF : ∀ τ, HasDerivAt F (b τ * F τ) τ) (hb : ∀ τ ∈ Icc 0 h, m ≤ (b τ).re) : ‖F 0‖ * Real.exp (2 * m * h) ≤ ‖F h‖ := norm_growth hh hF hb -- FAIL
-- 6. norm growth for h < 0 allowed
example {F b : ℝ → ℂ} {m h : ℝ} (hF : ∀ τ, HasDerivAt F (b τ * F τ) τ) (hb : ∀ τ ∈ Icc 0 h, m ≤ (b τ).re) : ‖F 0‖ * Real.exp (m * h) ≤ ‖F h‖ := by refine norm_growth ?_ hF hb -- FAIL
-- 7. Im v = −Re z / 2
example (z : ℂ) : (vOf z).im = -z.re / 2 := im_vOf z -- FAIL
-- 8. M0'/M0 = α with no condition on s
example {s : ℂ} : HasDerivAt M0 (α s * M0 s) s := by refine hasDerivAt_M0_im ?_ -- FAIL
-- passing controls
example (z : ℂ) : conj (vOf z) = wOf z - z.im := conj_vOf z
example (t : ℝ) {s : ℂ} (h : s.im ≠ 0) : Mt t (conj s) = conj (Mt t s) := Mt_conj t h
