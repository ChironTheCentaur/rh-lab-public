import LeanClassics.ThetaBudgetS
open LeanClassics.ThetaBudgetS
-- Planted control for ThetaBudgetS: errors expected at exactly lines 6 and 20 (p1 statement, p2 linarith). P1: the left block
-- with bound 9/10 (true max about 0.955); P2: the tail value Hmono 48 ≤ 8/10 (true 0.8288), with the shipped proof steps.
set_option maxHeartbeats 400000000 in
theorem p1 : ∀ l ∈ Set.Icc (403 / 25 : ℝ) (1637 / 100), Gs l ≤ 9 / 10 := by unfold Gs; certify_bound 20 (trust := kernel)
-- p2 below: same proof as Hmono_48 against 8/10
theorem p2 : Hmono 48 ≤ 8 / 10 := by
  have e0 : Real.exp (-(1 / 8) * 48) ≤ 2478753 / 1000000000 := by leancert
  have e1 : Real.exp (-(1 / 2) * 48) ≤ 755027 / 20000000000000000 := by leancert
  have e2 : Real.exp (-(5 / 8) * 48) ≤ 9357623 / 100000000000000000000 := by leancert
  have e3 : Real.exp (-(2 / 3) * 48) ≤ 1266417 / 100000000000000000000 := by leancert
  have e4 : Real.exp (-(3 / 4) * 48) ≤ 2319523 / 10000000000000000000000 := by leancert
  have e5 : Real.exp (-(4 / 5) * 48) ≤ 65757 / 3125000000000000000000 := by leancert
  have e6 : Real.exp (-(5 / 6) * 48) ≤ 849671 / 200000000000000000000000 := by leancert
  have e7 : Real.exp (-(9 / 10) * 48) ≤ 1731723 / 10000000000000000000000000 := by leancert
  have e8 : Real.exp (-(1) * 48) ≤ 285033 / 200000000000000000000000000 := by leancert
  unfold Hmono
  norm_num at *
  linarith
-- Controls (must be accepted).
theorem ok1 : ∀ l ∈ Set.Icc (403 / 25 : ℝ) (1637 / 100), Gs l ≤ 1 := fun l hl => Gs_le_one (by linarith [hl.1])
theorem ok2 : Hmono 48 ≤ 1 := Hmono_48
