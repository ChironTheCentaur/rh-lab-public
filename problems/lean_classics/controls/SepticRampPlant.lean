import LeanClassics.SepticRamp
open LeanClassics.SepticRamp
-- Planted control for LeanClassics.SepticRamp: errors expected at exactly lines 5 and 7.
-- P1: the L1 norm of q''' stated as at most 30 (true 336 sqrt5/25 = 30.05...); P2: L1 norm of q'' as 15/4 (true 35/8).
theorem p1 : ∫ x, |q3 x| ≤ 30 := by rw [integral_abs_q3]; nlinarith [sqrt5_sq, sqrt5_bounds, Real.sqrt_nonneg 5]
-- (blank line kept so P2 sits on line 7)
theorem p2 : ∫ x, |q2 x| = 15 / 4 := by rw [integral_abs_q2]; norm_num
-- Controls (must be accepted): the true values.
theorem ok1 : ∫ x, |q3 x| ≤ 3006 / 100 := integral_abs_q3_le
theorem ok2 : ∫ x, |q2 x| = 35 / 8 := integral_abs_q2
