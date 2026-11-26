import LeanClassics.PNTPlusDusart
open LeanClassics.PNTPlusDusart
-- planted: each `bad` line must fail, each `ok` line must be accepted
example : Nat.nth Nat.Prime 3 = 11 := by have h : Nat.count Nat.Prime 11 = 3 := by decide; rw [← h]; exact Nat.nth_count (by norm_num)
example : ((2 : ℚ) : ℝ) ≤ Real.log ((7 : ℚ) : ℝ) := LeanClassics.ThetaDusartPiUpper.le_log_of_lo (q := 7) (r := 2) (by norm_num) (by decide +kernel)
example : Real.log ((3 : ℚ) : ℝ) ≤ ((109 / 100 : ℚ) : ℝ) := LeanClassics.ThetaDusartPiUpper.log_le_of_hi (q := 3) (r := 109 / 100) (by norm_num) (by decide +kernel)
example (h : HypGe) : (nth_prime' 3 : ℝ) ≤ 3 * Real.log (nth_prime' 3) := lemma_5_10a_of h (by norm_num)
example : Nat.nth Nat.Prime 3 = 7 := nth_prime_three
example : ((7 / 4 : ℚ) : ℝ) ≤ Real.log ((7 : ℚ) : ℝ) := LeanClassics.ThetaDusartPiUpper.le_log_of_lo (q := 7) (r := 7 / 4) (by norm_num) (by decide +kernel)
example (h : HypGe) : (nth_prime' 4 : ℝ) ≤ 4 * Real.log (nth_prime' 4) := lemma_5_10a_of h (by norm_num)
-- lines 5 and 6 fail as "failed to reduce" (a false Rat `≤` under `decide +kernel`); these accepted negations show
-- the kernel decides the same comparisons as false, so lines 5 and 6 are red for the planted reason
example : ¬ ((2 : ℚ) ≤ (LeanClassics.RobinPrimorialUncond.lg 7).lo) := by decide +kernel
example : ¬ ((LeanClassics.RobinPrimorialUncond.lg 3).hi ≤ (109 / 100 : ℚ)) := by decide +kernel
