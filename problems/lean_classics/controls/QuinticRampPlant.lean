import LeanClassics.QuinticRamp
open LeanClassics.QuinticRamp
-- Planted control for LeanClassics.QuinticRamp: errors expected at exactly lines 5 and 7.
-- P1: the L1 norm of q'' stated as 4 (true 15/4) must be rejected; P2: q'(1/2) stated as 2 (true 15/8).
theorem p1 : ∫ x, |q2 x| = 4 := by rw [integral_abs_q2]; norm_num
-- (blank line kept so P2 sits on line 7)
theorem p2 : q1 (1 / 2) = 2 := by rw [q1_of_mem ⟨by norm_num, by norm_num⟩]; norm_num
-- Controls (must be accepted): the true values.
theorem ok1 : ∫ x, |q2 x| ≤ 4 := by rw [integral_abs_q2]; norm_num
theorem ok2 : q1 (1 / 2) = 15 / 8 := by rw [q1_of_mem ⟨by norm_num, by norm_num⟩]; norm_num
