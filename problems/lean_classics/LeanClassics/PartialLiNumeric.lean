import LeanClassics.PartialLiSums

/-!
Partial Li, rung L4 (problems/partial_li/LEAN_PLAN.md): the closed-form criterion of
`PartialLiZeta.liCoeff_pos_of_RH_upTo` holds at T = 3·10¹² with n* = 54·T² = 4.86·10²⁶ and
Y = n*/3.14159. Only crude, machine-checked bounds on π, e, log and exp are used:
3.141592 < π < 3.141593, 2.7182818283 < e < 2.7182818286, log T ≤ 29, 1 ≤ log 2π ≤ 2, 60 ≤ log Y ≤ 100.

n* = 54·T² is 1.88·T² log T (T² log T = 2.585·10²⁶). The interval-arithmetic optimum for this Lean
criterion is about 5.077·10²⁶ (problems/partial_li, recomputed 10-27); the gap is the price of the
crude bounds (e^{n*/(2T²)} must be bounded by e^{integer}).
-/

open Real

noncomputable section

namespace LeanClassics.PartialLi

/-- T = 3·10¹². -/
def Tpl : ℝ := 3 * 10 ^ 12

/-- n* = 54·T² = 486·10²⁴. -/
def nstarPl : ℕ := 486 * 10 ^ 24

/-- Y = n*/3.14159. -/
def Ypl : ℝ := 486 * 10 ^ 24 / 3.14159

lemma exp_le_pow {k : ℕ} : Real.exp k ≤ 2.7182818286 ^ k := by
  rw [← Real.exp_one_pow]
  exact pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_d9.le k

lemma pow_le_exp {k : ℕ} : (2.7182818283 : ℝ) ^ k ≤ Real.exp k := by
  rw [← Real.exp_one_pow]
  exact pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le k

lemma log_Tpl_le : Real.log Tpl ≤ 29 := by
  rw [Real.log_le_iff_le_exp (by unfold Tpl; norm_num)]
  refine le_trans ?_ (pow_le_exp (k := 29) |>.trans_eq (by norm_num))
  unfold Tpl; norm_num

lemma one_le_log_two_pi : 1 ≤ Real.log (2 * π) := by
  rw [Real.le_log_iff_exp_le (by positivity)]
  linarith [Real.exp_one_lt_d9, Real.pi_gt_d6]

lemma log_two_pi_le : Real.log (2 * π) ≤ 2 := by
  rw [Real.log_le_iff_le_exp (by positivity)]
  have := pow_le_exp (k := 2)
  norm_num at this
  linarith [Real.pi_lt_d6]

lemma le_log_Ypl : 60 ≤ Real.log Ypl := by
  rw [Real.le_log_iff_exp_le (by unfold Ypl; norm_num)]
  refine (exp_le_pow (k := 60) |>.trans_eq' (by norm_num)).trans ?_
  unfold Ypl; norm_num

lemma log_Ypl_le : Real.log Ypl ≤ 100 := by
  rw [Real.log_le_iff_le_exp (by unfold Ypl; norm_num)]
  refine le_trans ?_ (pow_le_exp (k := 100) |>.trans_eq (by norm_num))
  unfold Ypl; norm_num

lemma exp_Xpl : Real.exp ((nstarPl : ℝ) / (2 * Tpl ^ 2)) ≤ 2.7182818286 ^ 27 := by
  have : (nstarPl : ℝ) / (2 * Tpl ^ 2) = ((27 : ℕ) : ℝ) := by unfold nstarPl Tpl; norm_num
  rw [this]; exact exp_le_pow

theorem crit_pl : Real.exp ((nstarPl : ℝ) / (2 * Tpl ^ 2)) / 4 * S4two Tpl <
    4 / π ^ 2 * (Ypl ^ 2 / (1 + Ypl ^ 2)) * S2two Ypl := by
  have hpi0 := Real.pi_gt_d6
  have hpi1 := Real.pi_lt_d6
  have hT : (0 : ℝ) < Tpl := by unfold Tpl; norm_num
  have hY : (10 : ℝ) ^ 26 ≤ Ypl := by unfold Ypl; norm_num
  have hlT := log_Tpl_le
  have hl1 := one_le_log_two_pi
  have hl2 := log_two_pi_le
  have hlY := le_log_Ypl
  have hlY' := log_Ypl_le
  have hlT0 : 0 ≤ Real.log Tpl := Real.log_nonneg (by unfold Tpl; norm_num)
  -- upper bound for the loss side
  have hS4 : S4two Tpl ≤ ((29 - 1) / 3 + 1 / 9) / (3.141592 * Tpl ^ 3) + (8 / 5 * 29 + 221 / 5) / Tpl ^ 4 := by
    unfold S4two
    have hnum : 0 ≤ (Real.log Tpl - Real.log (2 * π)) / 3 + 1 / 9 := by
      have : Real.log (2 * π) ≤ Real.log Tpl :=
        Real.log_le_log (by positivity) (by unfold Tpl; linarith)
      linarith
    gcongr
  have hL : Real.exp ((nstarPl : ℝ) / (2 * Tpl ^ 2)) / 4 * S4two Tpl ≤
      2.7182818286 ^ 27 / 4 *
        (((29 - 1) / 3 + 1 / 9) / (3.141592 * Tpl ^ 3) + (8 / 5 * 29 + 221 / 5) / Tpl ^ 4) := by
    have h0 : 0 ≤ S4two Tpl := by
      unfold S4two
      have : Real.log (2 * π) ≤ Real.log Tpl :=
        Real.log_le_log (by positivity) (by unfold Tpl; linarith)
      have : 0 ≤ (Real.log Tpl - Real.log (2 * π)) / 3 + 1 / 9 := by linarith
      positivity
    gcongr
    exact exp_Xpl
  -- lower bound for the positivity side
  have hYp : 0 < Ypl := by linarith [show (0 : ℝ) < 10 ^ 26 by norm_num]
  have hS2 : (60 - 2 + 1) / (3.141593 * Ypl) - (8 / 5 * 100 + 222 / 5) / Ypl ^ 2 ≤ S2two Ypl := by
    unfold S2two
    have h1 : (60 - 2 + 1) / (3.141593 * Ypl) ≤ (Real.log Ypl - Real.log (2 * π) + 1) / (π * Ypl) := by
      gcongr
      linarith
    have h2 : (8 / 5 * Real.log Ypl + 222 / 5) / Ypl ^ 2 ≤ (8 / 5 * 100 + 222 / 5) / Ypl ^ 2 := by
      gcongr
    linarith
  have hfrac : (10 : ℝ) ^ 52 / (1 + 10 ^ 52) ≤ Ypl ^ 2 / (1 + Ypl ^ 2) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : (10 : ℝ) ^ 52 ≤ Ypl ^ 2 := by
      have := pow_le_pow_left₀ (by positivity) hY 2
      calc (10 : ℝ) ^ 52 = ((10 : ℝ) ^ 26) ^ 2 := by norm_num
        _ ≤ Ypl ^ 2 := this
    nlinarith
  have hpos2 : 0 ≤ (60 - 2 + 1) / (3.141593 * Ypl) - (8 / 5 * 100 + 222 / 5) / Ypl ^ 2 := by
    rw [sub_nonneg, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hR : 4 / 3.141593 ^ 2 * ((10 : ℝ) ^ 52 / (1 + 10 ^ 52)) *
      ((60 - 2 + 1) / (3.141593 * Ypl) - (8 / 5 * 100 + 222 / 5) / Ypl ^ 2) ≤
      4 / π ^ 2 * (Ypl ^ 2 / (1 + Ypl ^ 2)) * S2two Ypl := by
    gcongr
  refine lt_of_le_of_lt hL (lt_of_lt_of_le ?_ hR)
  unfold Tpl Ypl
  norm_num

end LeanClassics.PartialLi
