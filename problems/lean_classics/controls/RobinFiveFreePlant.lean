import LeanClassics.RobinFiveFree
open LeanClassics.RobinFiveFree LeanClassics.RobinPrimorialUncond
open ArithmeticFunction (sigma)
-- Planted control for LeanClassics.RobinFiveFree: errors expected at exactly lines 7, 9, 11, 13.
-- Each planted check is a true-to-life defect at the tightest point of its family; ok1..ok5 are the unmodified checks.
-- P1 (excOK, r = 5040): q0 = 9 in place of 11 (true lhs 4.2645 > rhs 4.2244) must be rejected.
theorem p1 : decide ((1 + 1 / (9 : ℚ)) * ((sigma 1 5040 : ℕ) : ℚ) / 5040 < 178095 / 100000 * (lg (wlo ((9 * 5040 : ℕ) : ℚ))).lo) = true := by decide +kernel
-- P2 (midOK, y = 113, margin 0.016): the constant 1.70 in place of 1.78095 must be rejected.
theorem p2 : decide (P5Q 113 < 17 / 10 * (lg 113).lo) = true := by decide +kernel
-- P3 (hrOK, tightest vector (4,2,1,1), m = 5040, constant branch): 2.150 in place of 2.158 must be rejected.
theorem p3 : decide (RQ 4 1 * RQ 2 2 * RQ 1 3 * RQ 1 4 < 178095 / 100000 * (2150 / 1000)) = true := by decide +kernel
-- P4 (hrOK, vector (5,2,1,1), m = 55440, threshold branch): LL off by one prime in the first layer must be rejected.
theorem p4 : decide (Atab (⌊(RQ 5 1 * RQ 2 2 * RQ 1 3 * RQ 1 4) * 64 / (178095 / 100000)⌋₊ + 1 - 64) ≤ LL 4 + LL 2 + LL 1 + LL 1) = true := by decide +kernel
-- Controls (must be accepted).
theorem ok1 : decide ((1 + 1 / (q0 5040 : ℚ)) * ((sigma 1 5040 : ℕ) : ℚ) / 5040 < 178095 / 100000 * (lg (wlo ((q0 5040 * 5040 : ℕ) : ℚ))).lo) = true := by decide +kernel
theorem ok2 : midOK 113 = true := by decide +kernel
theorem ok3 : hrOK 4 2 1 1 = true := by decide +kernel
theorem ok4 : hrOK 5 2 1 1 = true := by decide +kernel
theorem ok5 : decide (Atab (⌊(RQ 5 1 * RQ 2 2 * RQ 1 3 * RQ 1 4) * 64 / (178095 / 100000)⌋₊ + 1 - 64) ≤ LL 5 + LL 2 + LL 1 + LL 1) = true := by decide +kernel
