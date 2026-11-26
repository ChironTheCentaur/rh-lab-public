import DbnConverse
-- Control for HeatFlowHeatKernel: the lines marked FAIL must each fail; nothing else may.
open DbnConverse.HeatFlow.HeatKernel DeBruijnNewman Complex MeasureTheory

-- 1. the weight e^{tu²} as a Gaussian average for t < 0
example (u : ℝ) : ((Real.exp ((-1) * u ^ 2) : ℝ) : ℂ) = ((Real.sqrt Real.pi : ℝ) : ℂ)⁻¹ * ∫ v : ℝ, cexp (-(v : ℂ) ^ 2) * cexp (((2 * Real.sqrt (-1) * u : ℝ) : ℂ) * v) := exp_sq_eq_average (by norm_num) u -- FAIL
-- 2. the heat-kernel representation at negative time
example (z : ℂ) : H (-1) z = ((Real.sqrt Real.pi : ℝ) : ℂ)⁻¹ * ∫ v : ℝ, cexp (-(v : ℂ) ^ 2) * H 0 (z - 2 * I * (Real.sqrt (-1) : ℂ) * v) := H_eq_heat_average (by norm_num) z -- FAIL
-- 3. Gaussian moment with e^{c²/2} instead of e^{c²/4}
example (c : ℂ) : ∫ v : ℝ, cexp (-(v : ℂ) ^ 2) * cexp (c * v) = ((Real.sqrt Real.pi : ℝ) : ℂ) * cexp (c ^ 2 / 2) := integral_gauss_exp c -- FAIL
-- 4. shift with the wrong sign
example {t : ℝ} (ht : 0 ≤ t) (z : ℂ) : H t z = ((Real.sqrt Real.pi : ℝ) : ℂ)⁻¹ * ∫ v : ℝ, cexp (-(v : ℂ) ^ 2) * H 0 (z + 2 * I * (Real.sqrt t : ℂ) * v) := H_eq_heat_average ht z -- FAIL
-- 5. normaliser 1/√π dropped
example {t : ℝ} (ht : 0 ≤ t) (z : ℂ) : H t z = ∫ v : ℝ, cexp (-(v : ℂ) ^ 2) * H 0 (z - 2 * I * (Real.sqrt t : ℂ) * v) := H_eq_heat_average ht z -- FAIL
-- 6. ξ form with an imaginary shift in s
example {t : ℝ} (ht : 0 ≤ t) (s : ℂ) : DbnConverse.Dobner.xiT t s = ((Real.sqrt Real.pi : ℝ) : ℂ)⁻¹ * ∫ v : ℝ, cexp (-(v : ℂ) ^ 2) * xi (s + I * (Real.sqrt t : ℂ) * v) := xiT_eq_heat_average ht s -- FAIL
-- 7. domination with e^{-v²} in place of e^{-v²/2}
example {t : ℝ} (ht : 0 ≤ t) (z : ℂ) (u v : ℝ) : ‖kern t z u v‖ ≤ (480 * Real.exp ((2 * t + 2) ^ 2 / 64 + |z.im| ^ 2 / 4) * Real.exp (-1 * u ^ 2)) * Real.exp (-1 * v ^ 2) := norm_kern_le ht z u v -- FAIL
-- 8. Fubini integrability at negative time
example (z : ℂ) : Integrable (Function.uncurry (kern (-1) z)) (volume.prod volume) := integrable_kern (by norm_num) z -- FAIL
-- passing controls
example (z : ℂ) : H (1 / 5) z = ((Real.sqrt Real.pi : ℝ) : ℂ)⁻¹ * ∫ v : ℝ, cexp (-(v : ℂ) ^ 2) * H 0 (z - 2 * I * (Real.sqrt (1 / 5) : ℂ) * v) := H_eq_heat_average (by norm_num) z
example (s : ℂ) : DbnConverse.Dobner.xiT (1 / 5) s = ((Real.sqrt Real.pi : ℝ) : ℂ)⁻¹ * ∫ v : ℝ, cexp (-(v : ℂ) ^ 2) * xi (s + (Real.sqrt (1 / 5) : ℂ) * v) := xiT_eq_heat_average (by norm_num) s
