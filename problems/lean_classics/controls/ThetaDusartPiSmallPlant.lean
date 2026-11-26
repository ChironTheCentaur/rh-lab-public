import LeanClassics.ThetaDusartPiSmall
open LeanClassics.ThetaDusartPiSmall Real
-- Planted control for LeanClassics.ThetaDusartPiSmall: errors expected at exactly lines 5, 7 and 10.
-- P1: chunk 0 with its end count raised by one must be rejected by the kernel walk.
example : pwalk (512 - 17) 17 6 0 98 = true := by decide +kernel
-- P2: the check at m = 16 (17 < pi(16) log 16 = 6 * 2.77..) is false and must be rejected.
example : pwalk 1 16 6 0 6 = true := by decide +kernel
-- P3: the unconditional range started at 16 must not follow from pi_gt_small.
example {x : ℝ} (h : 16 ≤ x) (hx : x < 4000) :
    x / log x < (Nat.primeCounting ⌊x⌋₊ : ℝ) := pi_gt_small h hx
-- Controls (must be accepted): the shipped chunk 0 walk and the glued statement.
example : pwalk (512 - 17) 17 6 0 97 = true := by decide +kernel
example {x : ℝ} (h : 17 ≤ x) (hx : x < 4000) :
    x / log x < (Nat.primeCounting ⌊x⌋₊ : ℝ) := pi_gt_small h hx
-- Discrimination (must be accepted): P1 and P2 fail because the walk evaluates to false, not because it is stuck.
example : pwalk (512 - 17) 17 6 0 98 = false := by decide +kernel
example : pwalk 1 16 6 0 6 = false := by decide +kernel
