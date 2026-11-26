import DbnConverse
-- Control for HeatFlowStirling: the lines marked FAIL must each fail; nothing else may.
open DbnConverse.HeatFlow.Stirling Complex

-- 1. HB's bound without the shift v₀ − 1
example {z : ℂ} (hz : 1 < |z.im|) : ‖theta z‖ < 1 / (12 * |z.im|) := norm_theta_lt hz -- FAIL
-- 2. the vertical bound claimed already from |Im z| > 1/2
example {z : ℂ} (hz : 1 / 2 < |z.im|) : ‖theta z‖ < 1 / (12 * (|z.im| - 1 / 2)) := norm_theta_lt hz -- FAIL
-- 3. the second-order term four times smaller
example {z : ℂ} (hz : z.im ≠ 0) : ‖theta z‖ ≤ 1 / (12 * |z.im|) + 1 / (96 * z.im ^ 2) := norm_theta_le hz -- FAIL
-- 4. Stirling with (z + 1/2) Log z
example {z : ℂ} (hz : z.im ≠ 0) : Gamma z = cexp ((z + 1 / 2) * log z - z + (Real.log (2 * Real.pi) / 2 : ℝ) + theta z) := Gamma_eq_exp hz -- FAIL
-- 5. Stirling with log(2π) in place of log(2π)/2
example {z : ℂ} (hz : z.im ≠ 0) : Gamma z = cexp ((z - 1 / 2) * log z - z + (Real.log (2 * Real.pi) : ℝ) + theta z) := Gamma_eq_exp hz -- FAIL
-- 6. Stirling on the real axis (hypothesis Im z ≠ 0 not available)
example (z : ℂ) : Gamma z = cexp ((z - 1 / 2) * log z - z + (Real.log (2 * Real.pi) / 2 : ℝ) + theta z) := Gamma_eq_exp (by simp) -- FAIL
-- 7. the B₃ sup bound 1/32 (true sup √3/36 ≈ 0.048)
example {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1) : |B3 u| ≤ 1 / 32 := abs_B3_le h0 h1 -- FAIL
-- 8. the integral formula with the wrong sign
example {w : ℂ} (hw : w.im ≠ 0) : hT w = (1 / 3) * ∫ u in (0 : ℝ)..1, (B3 u : ℂ) / (w + u) ^ 3 := hT_eq_integral hw -- FAIL
-- passing controls
example {z : ℂ} (hz : 1 < |z.im|) : ∃ θ : ℂ, ‖θ‖ < 1 / (12 * (|z.im| - 1)) ∧ Gamma z = cexp ((z - 1 / 2) * log z - z + (Real.log (2 * Real.pi) / 2 : ℝ) + θ) := vertical_stirling hz
example : ‖theta (2 * I)‖ < 1 / 12 := by
  have h := norm_theta_lt (z := 2 * I) (by simp)
  simp at h; norm_num at h; exact h
