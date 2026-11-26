import DbnConverse
-- Control for HeatFlowSubGaussian: the lines marked FAIL must each fail; nothing else may.
open DbnConverse.HeatFlow.SubGaussian DbnConverse.HeatFlow.Approx DbnConverse.HeatFlow.Assembly DbnConverse.HeatFlow.PointBounds
open MeasureTheory Real
-- 1. |sin πw| ≥ 2 on the Riemann–Siegel line (true bound is 1, attained at τ = 0)
example (N : ℕ) (τ : ℝ) : 2 ≤ ‖Complex.sin (π * wL N τ)‖ := norm_sin_line N τ -- FAIL
-- 2. the line keeps distance 1/2 from 0 (true: ≥ (N+1/2)/√2, only ≥ 1/3 used)
example (N : ℕ) (τ : ℝ) : 1 / 2 ≤ ‖wL N τ‖ := norm_wL_ge N τ -- FAIL
-- 3. the denominator e^{iπw} − e^{−iπw} at least 3
example (N : ℕ) (τ : ℝ) : 3 ≤ ‖Complex.exp (π * Complex.I * wL N τ) - Complex.exp (-(π * Complex.I * wL N τ))‖ := norm_den_ge N τ -- FAIL
-- 4. cos²(π/4) = 1/3
example : hh ^ 2 = 1 / 3 := hh_sq -- FAIL
-- 5. r₀ₙ itself integrable along the line (no Gaussian factor)
example {t : ℝ} (ht : 0 < t) (s : ℂ) (hs : s.im ≠ 0) (n N : ℕ) : Integrable (fun v : ℝ => r0 n (s + (Real.sqrt t : ℂ) * v)) := (subGaussian t ht s hs n N).1 -- FAIL
-- 6. I_N bound with 1/4 in place of 1/2
example (N : ℕ) (p : ℂ) : ‖IN N p‖ ≤ 1 / 4 * Real.exp (Kp N p) * JN N := norm_IN_le N p -- FAIL
-- 7. ApproxDisk without the frozen-cutoff weights
example (hRS : RSFormula) (hRes : RSResidues) (hAr : AriasRS) (hRA : RemainderFromArias) (hNo : NormaliseR) (hS : SummandErr) (hW : MainWeights) : ApproxDisk X := approxDisk_of_props' hRS hRes hAr hRA hNo hS hW -- FAIL
-- 8. SubGaussian on the real axis (Im s = 0 is excluded: Γ(s/2) has poles there)
example {t : ℝ} (ht : 0 < t) (n N : ℕ) : Integrable (fun v : ℝ => Complex.exp (-(v : ℂ) ^ 2) * r0 n ((1 : ℂ) + (Real.sqrt t : ℂ) * v)) := (subGaussian t ht 1 (by simp) n N).1 -- FAIL
-- passing controls
example : SubGaussian := subGaussian
example (N : ℕ) (τ : ℝ) : 1 ≤ ‖Complex.sin (π * wL N τ)‖ := norm_sin_line N τ
example (hRS : RSFormula) (hRes : RSResidues) (hAr : AriasRS) (hRA : RemainderFromArias) (hNo : NormaliseR) (hS : SummandErr) (hW : MainWeights) (hF : FrozenWeights) : ApproxDisk X := approxDisk_of_props' hRS hRes hAr hRA hNo hS hW hF
