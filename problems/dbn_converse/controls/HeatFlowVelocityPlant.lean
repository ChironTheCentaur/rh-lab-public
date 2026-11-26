import DbnConverse
-- Control for HeatFlowVelocity: the lines marked FAIL must each fail; nothing else may.
open DbnConverse DbnConverse.HeatFlow DbnConverse.HeatFlow.Velocity DbnConverse.HeatFlow.ZeroMotion DeBruijnNewman Complex.Hadamard Real

-- 1. velocity at a simple zero without the factor 2
example {t : ℝ} {w : ℂ} (hz : H t w = 0) (hd : deriv (H t) w ≠ 0) : deriv (deriv (H t)) w / deriv (H t) w = 1 / w + ∑' k : ZIdx t, offTerm w w k := deriv2_div_deriv_H hz hd -- FAIL
-- 2. velocity at a simple zero without the own compensator 1/w
example {t : ℝ} {w : ℂ} (hz : H t w = 0) (hd : deriv (H t) w ≠ 0) : deriv (deriv (H t)) w / deriv (H t) w = 2 * ∑' k : ZIdx t, offTerm w w k := deriv2_div_deriv_H hz hd -- FAIL
-- 3. HB's law with the own-conjugate term doubled (−2/h)
example {t : ℝ} {w : ℂ} (hz : H t w = 0) (hd : deriv (H t) w ≠ 0) (hh : 0 < w.im) (htop : ∀ k : ZIdx t, |(zv k).im| ≤ w.im) : (deriv (deriv (H t)) w / deriv (H t) w).im = -2 / w.im - 2 * ∑' k : Option (ZIdx t), (if k = none then 0 else famC w k * pairKernel w.im (famD w k) (famV w k)) := (im_deriv2_div_deriv_H hz hd hh htop).2 -- FAIL
-- 4. HB's law with S' weighted 1 instead of 2
example {t : ℝ} {w : ℂ} (hz : H t w = 0) (hd : deriv (H t) w ≠ 0) (hh : 0 < w.im) (htop : ∀ k : ZIdx t, |(zv k).im| ≤ w.im) : (deriv (deriv (H t)) w / deriv (H t) w).im = -1 / w.im - ∑' k : Option (ZIdx t), (if k = none then 0 else famC w k * pairKernel w.im (famD w k) (famV w k)) := (im_deriv2_div_deriv_H hz hd hh htop).2 -- FAIL
-- 5. HB's law without the height bound on the other zeros
example {t : ℝ} {w : ℂ} (hz : H t w = 0) (hd : deriv (H t) w ≠ 0) (hh : 0 < w.im) : (deriv (deriv (H t)) w / deriv (H t) w).im = -1 / w.im - 2 * ∑' k : Option (ZIdx t), (if k = none then 0 else famC w k * pairKernel w.im (famD w k) (famV w k)) := (im_deriv2_div_deriv_H hz hd hh).2 -- FAIL
-- 6. a simple zero claimed to have order 2
example {t : ℝ} {w : ℂ} (hz : H t w = 0) (hd : deriv (H t) w ≠ 0) : analyticOrderNatAt (H t) w = 2 := analyticOrderNatAt_eq_one hz hd -- FAIL
-- 7. the index permutation claimed to be negation, not conjugation
example (t : ℝ) (k : ZIdx t) : zv (conjIdx t k) = -zv k := zv_conjIdx t k -- FAIL
-- 8. the converse direction TopZeroKernel → TopZeroKernel'
example (i : ℕ) (h : TopZeroKernel i) : TopZeroKernel' i := topZeroKernel_of_topZeroKernel' h -- FAIL
-- passing controls
example {t : ℝ} {w : ℂ} (hz : H t w = 0) (hd : deriv (H t) w ≠ 0) : deriv (deriv (H t)) w / deriv (H t) w = 2 * (1 / w + ∑' k : ZIdx t, offTerm w w k) := deriv2_div_deriv_H hz hd
example (i : ℕ) (h : TopZeroKernel' i) : TopZeroKernel i := topZeroKernel_of_topZeroKernel' h
