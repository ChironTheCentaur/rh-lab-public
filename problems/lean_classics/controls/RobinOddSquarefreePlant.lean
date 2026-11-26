import LeanClassics.RobinOddSquarefree
-- Planted control for LeanClassics.RobinOddSquarefree: each `plant_*` below is false or unprovable as
-- stated and must be rejected; the `ok_*` lines are true and must be accepted. Checked by
-- controls/plant_robin_odd_sqf.sh as a set of error lines.
open Real LeanClassics.Robin LeanClassics.RobinOddSquarefree

theorem plant_odd_nine (hRS : RSPrimorialBound) : RobinIneq 9 :=
  robinIneq_of_odd hRS (by decide) (by decide)
theorem plant_sqf_thirty (hRS : RSPrimorialBound) : RobinIneq 30 :=
  robinIneq_of_squarefree hRS (by decide +kernel) (by decide)
theorem plant_odd_fifteen_fails : ¬ RobinIneq 15 :=
  not_robinIneq_odd_exceptions (by decide)
theorem plant_odd_nohyp {n : ℕ} (hodd : Odd n) (hn : 5040 < n) : RobinIneq n :=
  robinIneq_of_odd_of_card_le hodd hn (by omega)
theorem plant_margin (e A : ℝ) (hE : 1.78095 < e) (hA : 2 ≤ A) :
    (1 / 2) * (e * A + 20 / A) ≤ e * (A - 1 / 10) := by
  have hinv : 20 / A ≤ 20 / 2 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hA
  nlinarith

theorem ok_odd_fifteen (hRS : RSPrimorialBound) : RobinIneq 15 :=
  robinIneq_of_odd hRS (by decide) (by decide)
theorem ok_sqf_fortytwo (hRS : RSPrimorialBound) : RobinIneq 42 :=
  robinIneq_of_squarefree hRS (by decide +kernel) (by decide)
theorem ok_odd_nine_fails : ¬ RobinIneq 9 := not_robinIneq_odd_exceptions (by decide)
theorem ok_margin (e A : ℝ) (hE : 1.78095 < e) (hA : 2 ≤ A) :
    (1 / 2) * (e * A + 2.51 / A) ≤ e * (A - 1 / 10) := by
  have hinv : 2.51 / A ≤ 2.51 / 2 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hA
  nlinarith
