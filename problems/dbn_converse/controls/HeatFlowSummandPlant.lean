import DbnConverse
-- Control for HeatFlowSummand: the lines marked FAIL must each fail; nothing else may.
open DbnConverse.HeatFlow.Summand DbnConverse.HeatFlow.Approx DbnConverse.HeatFlow.Assembly DbnConverse.HeatFlow.PointBounds
open DbnConverse.HeatFlow.Perturb DbnConverse.HeatFlow.Normalizer DbnConverse.HeatFlow Real Complex
-- 1. core estimate with half the error
example {s0 : ℂ} {t x : ℝ} (ht : 0 < t) (ht5 : t ≤ 1 / 5) (hx : 6 * 10 ^ 10 ≤ x) (him : s0.im = x / 2) (hre : |s0.re| ≤ 3) {n : ℕ} (hn1 : 1 ≤ n) (hn : (n : ℝ) ≤ Real.sqrt (x / (4 * π) + t / 16) + 1) : ‖rt t n s0 - T0 t n s0‖ ≤ (Real.exp (dX x) - 1) / 2 * ‖T0 t n s0‖ := rt_err ht ht5 hx him hre hn1 hn -- FAIL
-- 2. core estimate for |Re s0| ≤ 4
example {s0 : ℂ} {t x : ℝ} (ht : 0 < t) (ht5 : t ≤ 1 / 5) (hx : 6 * 10 ^ 10 ≤ x) (him : s0.im = x / 2) (hre : |s0.re| ≤ 4) {n : ℕ} (hn1 : 1 ≤ n) (hn : (n : ℝ) ≤ Real.sqrt (x / (4 * π) + t / 16) + 1) : ‖rt t n s0 - T0 t n s0‖ ≤ (Real.exp (dX x) - 1) * ‖T0 t n s0‖ := rt_err ht ht5 hx him hre hn1 hn -- FAIL
-- 3. core estimate for t ≤ 1/2 (Polymath's range)
example {s0 : ℂ} {t x : ℝ} (ht : 0 < t) (ht5 : t ≤ 1 / 2) (hx : 6 * 10 ^ 10 ≤ x) (him : s0.im = x / 2) (hre : |s0.re| ≤ 3) {n : ℕ} (hn1 : 1 ≤ n) (hn : (n : ℝ) ≤ Real.sqrt (x / (4 * π) + t / 16) + 1) : ‖rt t n s0 - T0 t n s0‖ ≤ (Real.exp (dX x) - 1) * ‖T0 t n s0‖ := rt_err ht ht5 hx him hre hn1 hn -- FAIL
-- 4. Stirling part of the exponent error with 1/(4x)
example {s0 : ℂ} {x : ℝ} (hx : 0 < x) (him : s0.im = x / 2) (τ : ℝ) : ‖Φ s0 τ + Stirling.theta ((s0 + τ) / 2)‖ ≤ (1 / x + 6 / x ^ 2) * τ ^ 2 / 2 + (1 / (4 * x) + 2 / (3 * x ^ 2)) := norm_err_line hx him τ -- FAIL
-- 5. |Im α| ≤ 3/2 (π/2 > 3/2)
example {s : ℂ} {x : ℝ} (hx : 6 * 10 ^ 10 ≤ x) (him : s.im = x / 2) : |(α s).im| ≤ 3 / 2 := abs_im_α_le hx him -- FAIL
-- 6. ‖e^z − 1‖ ≤ e^{‖z‖} − 2
example (z : ℂ) : ‖cexp z - 1‖ ≤ Real.exp ‖z‖ - 2 := norm_cexp_sub_one_le z -- FAIL
-- 7. Taylor with CΔ²/3
example {φ φ' : ℝ → ℂ} {C : ℝ} (hd : ∀ τ, HasDerivAt φ (φ' τ) τ) (h0 : φ 0 = 0) (hb : ∀ τ, ‖φ' τ‖ ≤ C * |τ|) (Δ : ℝ) : ‖φ Δ‖ ≤ C * Δ ^ 2 / 3 := taylor2 hd h0 hb Δ -- FAIL
-- 8. ApproxDisk without NormaliseR
example (hRS : RSFormula) (hRes : RSResidues) (hAr : AriasRS) (hRA : RemainderFromArias) : ApproxDisk X := approxDisk_of_props''' hRS hRes hAr hRA -- FAIL
-- 9. 𝓜 = M₀ (dropping the Stirling factor)
example {s : ℂ} (h : s.im ≠ 0) : Mcal s = M0 s := Mcal_eq h -- FAIL
-- 10. Re-part bound with 1/10000 slack in place of 1/1000
example {s : ℂ} {t x : ℝ} (ht : 0 ≤ t) (ht5 : t ≤ 1 / 5) (hx : 6 * 10 ^ 10 ≤ x) (him : s.im = x / 2) (hre : |s.re| ≤ 3) {n : ℕ} (hn1 : 1 ≤ n) (hn : (n : ℝ) ≤ Real.sqrt (x / (4 * π) + t / 16) + 1) : |(α s).re - Real.log n| ≤ Lq x / 2 + 1 / 10000 := abs_re_αn_le ht ht5 hx him hre hn1 hn -- FAIL
-- passing controls
example : SummandErr := summandErr
example (hRS : RSFormula) (hRes : RSResidues) (hAr : AriasRS) (hRA : RemainderFromArias) (hNo : NormaliseR) : ApproxDisk X := approxDisk_of_props''' hRS hRes hAr hRA hNo
example {s0 : ℂ} {t x : ℝ} (ht : 0 < t) (ht5 : t ≤ 1 / 5) (hx : 6 * 10 ^ 10 ≤ x) (him : s0.im = x / 2) (hre : |s0.re| ≤ 3) {n : ℕ} (hn1 : 1 ≤ n) (hn : (n : ℝ) ≤ Real.sqrt (x / (4 * π) + t / 16) + 1) : ‖rt t n s0 - T0 t n s0‖ ≤ (Real.exp (dX x) - 1) * ‖T0 t n s0‖ := rt_err ht ht5 hx him hre hn1 hn
