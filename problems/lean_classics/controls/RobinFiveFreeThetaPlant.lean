import LeanClassics.RobinFiveFreeTheta
open LeanClassics.RobinFiveFreeTheta
-- Planted control for LeanClassics.RobinFiveFreeTheta: errors expected at exactly lines 6 and 8.
-- P1: chunk 0 with its end literal lowered by 1/1000 must be rejected by the chaining check.
-- P2: chunk 0 started 1% high (the per-prime check at y = 113 has ~0.2% margin) must be rejected.
theorem p1 : mwalk 250 0 (mst.getD 0 0) (mst.getD 1 0 - 1 / 1000) = true := by decide +kernel
-- (blank line kept so P2 sits on line 8)
theorem p2 : mwalk 250 0 (mst.getD 0 0 * 101 / 100) (mst.getD 1 0 * 2) = true := by decide +kernel
-- Controls (must be accepted): the unmodified chunk, and the same chunk with a looser end literal.
theorem ok1 : mwalk 250 0 (mst.getD 0 0) (mst.getD 1 0) = true := by decide +kernel
theorem ok2 : mwalk 250 0 (mst.getD 0 0) (mst.getD 1 0 * 2) = true := by decide +kernel
