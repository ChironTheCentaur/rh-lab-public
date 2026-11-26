import DbnConverse
-- Control for HeatFlowShift: the lines marked FAIL must each fail; nothing else may.
open DbnConverse.HeatFlow.Shift DbnConverse.HeatFlow.SubGaussian DbnConverse.HeatFlow.Approx
open DbnConverse.HeatFlow Real Complex Set MeasureTheory
-- 1. the shift with the wrong sign of the Gaussian factor e^{tπ²/64}
example {t : ℝ} (ht : 0 < t) (N : ℕ) (σ : ℝ) {x : ℝ} (hx : 4 ≤ x) : Rt t N (σ + (x / 2 : ℝ) * I) = (Real.exp (-(t * π ^ 2 / 64)) : ℂ) * (((Real.sqrt π : ℝ) : ℂ)⁻¹ * ∫ v : ℝ, cexp (-(v : ℂ) ^ 2) * cexp (-((Real.sqrt t * v * (π / 4) : ℝ) : ℂ) * I) * R0 N (((σ + Real.sqrt t * v : ℝ) : ℂ) + (Tp t x : ℂ) * I)) := Rt_shift_Tp ht N σ hx -- FAIL
-- 2. the shift with the wrong sign of the phase e^{−iπ√t v/4}
example {t : ℝ} (ht : 0 < t) (N : ℕ) (σ : ℝ) {x : ℝ} (hx : 4 ≤ x) : Rt t N (σ + (x / 2 : ℝ) * I) = (Real.exp (t * π ^ 2 / 64) : ℂ) * (((Real.sqrt π : ℝ) : ℂ)⁻¹ * ∫ v : ℝ, cexp (-(v : ℂ) ^ 2) * cexp (((Real.sqrt t * v * (π / 4) : ℝ) : ℂ) * I) * R0 N (((σ + Real.sqrt t * v : ℝ) : ℂ) + (Tp t x : ℂ) * I)) := Rt_shift_Tp ht N σ hx -- FAIL
-- 3. R₀_N holomorphic on all of ℂ (Γ has poles)
example (N : ℕ) : DifferentiableOn ℂ (R0 N) univ := differentiableOn_R0 N -- FAIL
-- 4. the kernel derivative with the wrong sign
example {w : ℂ} (hw : w ≠ 0) (s : ℂ) : HasDerivAt (fun s => rsKer s w) (Complex.log w * rsKer s w) s := hasDerivAt_rsKer hw s -- FAIL
-- 5. the strip bound from Im p ≥ 1
example (N : ℕ) {A B : ℝ} (hA : 1 ≤ A) {p : ℂ} (hp1 : A ≤ p.im) (hp2 : p.im ≤ B) : ‖R0 N p‖ ≤ Real.exp (Gs N B |p.re|) := norm_R0_strip N hA hp1 hp2 -- FAIL
-- 6. ‖log w‖ ≤ |log ‖w‖| + π/2
example (w : ℂ) : ‖Complex.log w‖ ≤ |Real.log ‖w‖| + π / 2 := norm_log_le w -- FAIL
-- 7. the profile step without the +1
example {c : ℝ} (hc : 0 ≤ c) (B τ : ℝ) : (c + 2 * |τ|) * prof B τ ≤ c * prof (B + 2) τ := lin_prof_le hc B τ -- FAIL
-- 8. the shift identity at T ≥ 1
example {t : ℝ} (ht : 0 < t) (N : ℕ) (σ : ℝ) {T : ℝ} (hT : 1 ≤ T) : Rt t N (σ + T * I) = cexp (-(t * (π / 4 * I) ^ 2 / 4)) * (((Real.sqrt π : ℝ) : ℂ)⁻¹ * ∫ v : ℝ, cexp (-(v : ℂ) ^ 2) * cexp (-((Real.sqrt t : ℂ) * v * (π / 4 * I))) * R0 N (σ + T * I + (Real.sqrt t : ℂ) * v + (π * t / 8 : ℝ) * I)) := Rt_shift ht N σ hT -- FAIL
-- passing controls
example (N : ℕ) : Differentiable ℂ (IN N) := differentiable_IN N
example {t : ℝ} (ht : 0 < t) (N : ℕ) (σ : ℝ) {x : ℝ} (hx : 4 ≤ x) : Rt t N (σ + (x / 2 : ℝ) * I) = (Real.exp (t * π ^ 2 / 64) : ℂ) * (((Real.sqrt π : ℝ) : ℂ)⁻¹ * ∫ v : ℝ, cexp (-(v : ℂ) ^ 2) * cexp (-((Real.sqrt t * v * (π / 4) : ℝ) : ℂ) * I) * R0 N (((σ + Real.sqrt t * v : ℝ) : ℂ) + (Tp t x : ℂ) * I)) := Rt_shift_Tp ht N σ hx
example (N : ℕ) : DifferentiableOn ℂ (R0 N) {p : ℂ | 0 < p.im} := differentiableOn_R0 N
