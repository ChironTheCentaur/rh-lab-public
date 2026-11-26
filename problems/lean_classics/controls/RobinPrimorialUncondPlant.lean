import LeanClassics.RobinPrimorialUncond
open LeanClassics.RobinPrimorialUncond
-- Planted control for LeanClassics.RobinPrimorialUncond: errors expected at exactly lines 6 and 9.
-- P1: chunk 7 with its first table row (prime 1753) lowered by 1e-3 must be rejected by the step check.
set_option maxRecDepth 100000 in
theorem p1 : walk 250 1750 (st 7).1 (st 7).2.1 ((st 7).2.2.modifyHead fun x => (x.1 - 10 ^ 6, x.2)) = true := by decide +kernel
-- P2: the finite condition at q = 11 (k = 5, true ratio 2.3509) with the constant 2.30 in place of 11/4 must fail.
set_option maxRecDepth 100000 in
theorem p2 : decide (((tbl.getD 4 (0, 0)).1 : ℚ) / 10 ^ 9 ≤ (lg (23 / 10)).lo + (lg (wlo (((tbl.getD 4 (0, 0)).2 : ℚ) / 10 ^ 9))).lo) = true := by decide +kernel
-- Controls (must be accepted): the unmodified chunk, and the true constant 11/4 at q = 11.
set_option maxRecDepth 100000 in
theorem ok1 : walk 250 1750 (st 7).1 (st 7).2.1 (st 7).2.2 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem ok2 : decide (((tbl.getD 4 (0, 0)).1 : ℚ) / 10 ^ 9 ≤ (lg (11 / 4)).lo + (lg (wlo (((tbl.getD 4 (0, 0)).2 : ℚ) / 10 ^ 9))).lo) = true := by decide +kernel
