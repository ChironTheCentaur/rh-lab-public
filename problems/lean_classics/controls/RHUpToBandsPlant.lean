import LeanClassics.RHUpToBands
open LeanClassics.RHUpToBands
-- Planted control for RHUpToBands: errors at exactly lines 6 and 8 (bounds just below the true sums 0.94318... and
-- 4.38806e-7); ok3/ok4 use the same form with bounds just above, so the red is about the value.
def P1 : ℚ := 943 / 1000
set_option maxRecDepth 100000 in theorem p1 : bandQ 0 200 1 ≤ P1 := by decide +kernel
def P2 : ℚ := 4388 / 10000000000
set_option maxRecDepth 100000 in theorem p2 : bandQ 1000 100000 3 ≤ P2 := by decide +kernel
-- Controls (must be accepted).
theorem ok1 : bandQ 0 200 1 ≤ S1 := band1
theorem ok2 : bandQ 1000 100000 3 ≤ S3 := band3
def Q1 : ℚ := 944 / 1000
set_option maxRecDepth 100000 in theorem ok3 : bandQ 0 200 1 ≤ Q1 := by decide +kernel
def Q2 : ℚ := 4389 / 10000000000
set_option maxRecDepth 100000 in theorem ok4 : bandQ 1000 100000 3 ≤ Q2 := by decide +kernel
