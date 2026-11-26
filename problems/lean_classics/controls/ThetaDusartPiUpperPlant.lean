import LeanClassics.ThetaDusartPiUpper
open LeanClassics.ThetaDusartPiUpper Real LeanClassics.MertensThirdTheta
-- Planted control for LeanClassics.ThetaDusartPiUpper: errors expected at exactly lines 5, 7, 9 and 12.
-- P1: chunk 0 with its end count raised by one must be rejected by the kernel walk.
example : uwalk (2500 - 3) 3 1 (0, 0) 368 = true := by decide +kernel
-- P2: the tightest check (m = 113) started with one prime too many (31 log 113 > 1.25506 * 113) must be rejected.
example : uwalk 1 113 30 (0, 0) 31 = true := by decide +kernel
-- P3: trial division must reject 91 = 7 * 13.
example : PTd 91 = true := by decide +kernel
-- P4: the conditional range started at 24000 must not follow from primeCounting_lt_large.
example (hθ : ThetaDusart 3 2000) {x : ℝ} (h : 24000 ≤ x) :
    (Nat.primeCounting ⌊x⌋₊ : ℝ) < 1.25506 * (x / log x) := primeCounting_lt_large hθ h
-- Controls (must be accepted): the shipped tight check, a prime, and the glued statement.
example : uwalk 1 113 29 (0, 0) 30 = true := by decide +kernel
example : PTd 97 = true := by decide +kernel
example (hθ : ThetaDusart 3 2000) {x : ℝ} (h : 1 < x) :
    (Nat.primeCounting ⌊x⌋₊ : ℝ) < 1.25506 * (x / log x) := primeCounting_lt hθ h
-- Discrimination (must be accepted): P1-P3 fail because the computation evaluates to false, not because it is stuck.
example : uwalk 1 113 30 (0, 0) 31 = false := by decide +kernel
example : PTd 91 = false := by decide +kernel
