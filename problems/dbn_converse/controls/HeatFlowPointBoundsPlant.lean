import DbnConverse
-- Control for HeatFlowPointBounds: the lines marked FAIL must each fail; nothing else may.
open DbnConverse.HeatFlow.PointBounds DbnConverse.HeatFlow.Normalizer DbnConverse.HeatFlow.Assembly Complex

-- 1. the floor L/4 ≥ 5.5717 (true L/4 at X is 5.571646...)
example : 4 * 5.5717 ≤ Lq X := Lq_X -- FAIL
-- 2. the cutoff N ≥ 69099
example {t x : ℝ} (ht : 0 ≤ t) (hx : X ≤ x) : 69099 ≤ Nz t x := Nz_ge ht hx -- FAIL
-- 3. Re α ≥ L/2 with no 3/x loss
example {s : ℂ} {x : ℝ} (hx : 4 * Real.pi ≤ x) (him : |s.im| = x / 2) (hre : |s.re| ≤ 3) : Lq x / 2 ≤ (α s).re := (alpha_bounds hx him hre).2.2.2 -- FAIL
-- 4. |γ| ≤ e^{+my}
example {t : ℝ} (ht : 0 ≤ t) {z : ℂ} (hx : 4 * Real.pi ≤ z.re) (hy : 0 ≤ z.im) (hy5 : z.im ≤ 5) : ‖gam t z‖ ≤ Real.exp (mγ t z.re * z.im) := (gam_bounds ht hx hy hy5).1 -- FAIL
-- 5. |α'| ≤ 10⁻¹¹ at x ≥ X (true bound is ~1.7e-11)
example {x : ℝ} (hx : X ≤ x) : a1U x ≤ 1 / 10 ^ 11 := (small_X hx).1 -- FAIL
-- 6. log n ≤ L/2 with no allowance
example {t x : ℝ} (ht : 0 ≤ t) (ht5 : t ≤ 1 / 5) (hx : X ≤ x) {n : ℕ} (hn1 : 1 ≤ n) (hn : n ≤ Nz t x) : Real.log n ≤ Lq x / 2 := log_le_of_le_Nz ht ht5 hx hn1 hn -- FAIL
-- 7. c₁ = 1/2 exactly
example : c1 = 1 / 2 := by norm_num [c1] -- FAIL
-- 8. X without the −1/2
example : X = 6 * 10 ^ 10 + 83952 := by norm_num [X] -- FAIL
-- passing controls
example : 4 * 5.5716 ≤ Lq X := Lq_X
example {t x : ℝ} (ht : 0 ≤ t) (hx : X ≤ x) : 69098 ≤ Nz t x := Nz_ge ht hx
