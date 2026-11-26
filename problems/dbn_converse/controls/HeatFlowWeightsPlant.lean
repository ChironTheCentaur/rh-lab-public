import DbnConverse
-- Control for HeatFlowWeights: the lines marked FAIL must each fail; nothing else may.
open DbnConverse.HeatFlow.Weights DbnConverse.HeatFlow.Approx DbnConverse.HeatFlow.Assembly DbnConverse.HeatFlow.PointBounds
open DbnConverse.HeatFlow.Perturb DbnConverse.HeatFlow.Normalizer DbnConverse.HeatFlow Real
-- 1. part 1 with n^{-3} in place of n^{-2}
example {t : ℝ} (ht : 0 ≤ t) (ht5 : t ≤ 1 / 5) {z : ℂ} (hx : 6 * 10 ^ 10 ≤ z.re) (hy3 : 3 ≤ z.im) (hy5 : z.im ≤ 5) {n : ℕ} (hn1 : 1 ≤ n) (hn : (n : ℝ) ≤ Real.sqrt (z.re / (4 * π) + t / 16) + 1) : ‖(hw t n : ℂ) / (n : ℂ) ^ sB t z‖ ≤ 1 / (n : ℝ) ^ 3 := (weights ht ht5 hx hy3 hy5 hn1 hn).1 -- FAIL
-- 2. ratio 1.001 in place of 1.01
example {t : ℝ} (ht : 0 ≤ t) (ht5 : t ≤ 1 / 5) {z : ℂ} (hx : 6 * 10 ^ 10 ≤ z.re) (hy3 : 3 ≤ z.im) (hy5 : z.im ≤ 5) {n : ℕ} (hn1 : 1 ≤ n) (hn : (n : ℝ) ≤ Real.sqrt (z.re / (4 * π) + t / 16) + 1) : ‖gam t z * ((hw t n : ℂ) / (n : ℂ) ^ sA t z)‖ ≤ 1.001 * ‖(hw t n : ℂ) / (n : ℂ) ^ sB t z‖ := (weights ht ht5 hx hy3 hy5 hn1 hn).2 -- FAIL
-- 3. HB's full band y ≤ 6 (the γ bounds stop at 5)
example {t : ℝ} (ht : 0 ≤ t) (ht5 : t ≤ 1 / 5) {z : ℂ} (hx : 6 * 10 ^ 10 ≤ z.re) (hy3 : 3 ≤ z.im) (hy6 : z.im ≤ 6) {n : ℕ} (hn1 : 1 ≤ n) (hn : (n : ℝ) ≤ Real.sqrt (z.re / (4 * π) + t / 16) + 1) : ‖(hw t n : ℂ) / (n : ℂ) ^ sB t z‖ ≤ 1 / (n : ℝ) ^ 2 := (weights ht ht5 hx hy3 hy6 hn1 hn).1 -- FAIL
-- 4. log n ≤ L/2 + 1/100000 (true slack is 1/60000 + tiny)
example {t x : ℝ} (ht : 0 ≤ t) (ht5 : t ≤ 1 / 5) (hx : 6 * 10 ^ 10 ≤ x) {n : ℕ} (hn1 : 1 ≤ n) (hn : (n : ℝ) ≤ Real.sqrt (x / (4 * π) + t / 16) + 1) : Real.log n ≤ Lq x / 2 + 1 / 100000 := (log_n_le ht ht5 hx hn1 hn).1 -- FAIL
-- 5. Re α(w) − Re α(v) ≤ 8/x
example {z : ℂ} (hx : 4 * π ≤ z.re) (hy0 : -1 ≤ z.im) (hy5 : z.im ≤ 5) : (α (wOf z)).re - (α (vOf z)).re ≤ 8 / z.re := re_α_diff_le hx hy0 hy5 -- FAIL
-- 6. e^E ≤ 1.01 for E up to 1/50
example {E : ℝ} (hE : E ≤ 1 / 50) : Real.exp E ≤ 1.01 := exp_le_101 hE -- FAIL
-- 7. ApproxDisk without SummandErr
example (hRS : RSFormula) (hRes : RSResidues) (hAr : AriasRS) (hRA : RemainderFromArias) (hNo : NormaliseR) : ApproxDisk X := approxDisk_of_props'' hRS hRes hAr hRA hNo -- FAIL
-- 8. |α||α'| ≤ 30/x₀
example {x : ℝ} (hx : 6 * 10 ^ 10 ≤ x) : aU x * a1U x ≤ 30 / (6 * 10 ^ 10) := (aU_a1U_le hx).2 -- FAIL
-- passing controls
example : MainWeights := mainWeights
example : FrozenWeights := frozenWeights
example (hRS : RSFormula) (hRes : RSResidues) (hAr : AriasRS) (hRA : RemainderFromArias) (hNo : NormaliseR) (hS : SummandErr) : ApproxDisk X := approxDisk_of_props'' hRS hRes hAr hRA hNo hS
