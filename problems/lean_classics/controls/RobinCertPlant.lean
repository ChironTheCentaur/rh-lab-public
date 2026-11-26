import LeanClassics.Robin
-- Run: lake env lean controls/RobinCertPlant.lean ; it MUST fail (unsolved goal False at the sigma step).
open Real LeanClassics.Robin LeanClassics.EulerGammaBounds
-- control: 10080 = 2^5*3^2*5*7 satisfies Robin (margin 1.4%), so the certificate template must fail
lemma plant_10080 : ¬ RobinIneq 10080 := by
  have hl := log_smooth 5 2 1 1
  have hs := sigma_smooth 5 2 1 1
  norm_num [Finset.sum_range_succ] at hl hs
  refine not_robinIneq_of_bounds (U := (9219 / 1000 : ℝ)) (V := (2222 / 1000 : ℝ)) (by norm_num) ?_ ?_ ?_
  · push_cast; linarith [hl, log_two_lt_d9, log_three_lt_d9, log_five_lt_d9, log_seven_lt]
  · refine (log_le_log_add_series (c := 8) (by norm_num) (by norm_num) 6).trans ?_
    norm_num [Finset.sum_range_succ]
    linarith [log_two_lt_d9, log_eight_eq]
  · simp only [hs]; norm_num
