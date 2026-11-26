import LeanClassics.PartialLiNumeric

/-!
Partial Li, rung L4 sharpened: the criterion of `liCoeff_pos_of_RH_upTo` at T = 3·10¹² with
n* = 2T²·28.15 = 5.067·10²⁶ (1.96·T² log T) and Y = n*/3.14159. Compared with `PartialLiNumeric` (n* = 54·T²,
exponent 27), the exponential factor is bounded at the fractional exponent 28.15 by
e^{m+f} ≤ e^m·(1/(1 − f/k))^k, and the logarithms by two-sided versions of the same bounds:
log T ≤ 28.74, 1.8 ≤ log 2π ≤ 1.84, 60.3 ≤ log Y. The interval-arithmetic optimum of this criterion is
about 5.077·10²⁶ (n* = 2T²·28.2).
-/

open Real

noncomputable section

namespace LeanClassics.PartialLi

/-- e^{m+f} ≤ e_hi^m·(1/(1 − f/k))^k for 0 ≤ f < k. -/
lemma exp_le_split (m k : ℕ) {f : ℝ} (hf : 0 ≤ f) (hfk : f < k) :
    Real.exp (m + f) ≤ 2.7182818286 ^ m * (1 / (1 - f / k)) ^ k := by
  have hk : (0 : ℝ) < k := lt_of_le_of_lt hf hfk
  have hx : f / k < 1 := (div_lt_one hk).2 hfk
  have h1 : Real.exp (f / k) ≤ 1 / (1 - f / k) := by
    have := Real.add_one_le_exp (-(f / k))
    rw [le_div_iff₀ (by linarith)]
    calc Real.exp (f / k) * (1 - f / k) ≤ Real.exp (f / k) * Real.exp (-(f / k)) :=
          mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add]; simp
  have h2 : Real.exp f = Real.exp (f / k) ^ k := by
    rw [← Real.exp_nat_mul]; congr 1; field_simp
  rw [Real.exp_add, h2]
  exact mul_le_mul exp_le_pow (pow_le_pow_left₀ (Real.exp_pos _).le h1 k) (by positivity) (by positivity)

/-- e_lo^m·(1 + f/k + (f/k)²/2)^k ≤ e^{m+f} for 0 ≤ f. -/
lemma le_exp_split (m k : ℕ) {f : ℝ} (hf : 0 ≤ f) (hk : 0 < k) :
    2.7182818283 ^ m * (1 + f / k + (f / k) ^ 2 / 2) ^ k ≤ Real.exp (m + f) := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have h1 : 1 + f / k + (f / k) ^ 2 / 2 ≤ Real.exp (f / k) := Real.quadratic_le_exp_of_nonneg (by positivity)
  have h2 : Real.exp f = Real.exp (f / k) ^ k := by
    rw [← Real.exp_nat_mul]; congr 1; field_simp
  rw [Real.exp_add, h2]
  exact mul_le_mul pow_le_exp (pow_le_pow_left₀ (by positivity) h1 k) (by positivity) (by positivity)

/-- n* = 2T²·28.15 = 5067·10²³. -/
def nstarSh : ℕ := 5067 * 10 ^ 23

/-- Y = n*/3.14159. -/
def Ysh : ℝ := 5067 * 10 ^ 23 / 3.14159

lemma log_Tpl_le_sharp : Real.log Tpl ≤ 28.74 := by
  rw [Real.log_le_iff_le_exp (by unfold Tpl; norm_num)]
  have := le_exp_split 28 10 (f := 0.74) (by norm_num) (by norm_num)
  refine le_trans ?_ (this.trans_eq (by norm_num))
  unfold Tpl; norm_num

lemma log_two_pi_ge_sharp : 1.8 ≤ Real.log (2 * π) := by
  rw [Real.le_log_iff_exp_le (by positivity)]
  have := exp_le_split 1 10 (f := 0.8) (by norm_num) (by norm_num)
  refine (this.trans_eq' (by norm_num)).trans ?_
  norm_num; linarith [Real.pi_gt_d6]

lemma log_two_pi_le_sharp : Real.log (2 * π) ≤ 1.84 := by
  rw [Real.log_le_iff_le_exp (by positivity)]
  have := le_exp_split 1 10 (f := 0.84) (by norm_num) (by norm_num)
  refine le_trans ?_ (this.trans_eq (by norm_num))
  norm_num; linarith [Real.pi_lt_d6]

lemma le_log_Ysh : 60.3 ≤ Real.log Ysh := by
  rw [Real.le_log_iff_exp_le (by unfold Ysh; norm_num)]
  have := exp_le_split 60 10 (f := 0.3) (by norm_num) (by norm_num)
  refine (this.trans_eq' (by norm_num)).trans ?_
  unfold Ysh; norm_num

lemma log_Ysh_le : Real.log Ysh ≤ 100 := by
  rw [Real.log_le_iff_le_exp (by unfold Ysh; norm_num)]
  refine le_trans ?_ (pow_le_exp (k := 100) |>.trans_eq (by norm_num))
  unfold Ysh; norm_num

lemma exp_Xsh : Real.exp ((nstarSh : ℝ) / (2 * Tpl ^ 2)) ≤ 2.7182818286 ^ 28 * (1 / (1 - 0.15 / 10)) ^ 10 := by
  have h := exp_le_split 28 10 (f := 0.15) (by norm_num) (by norm_num)
  have : (nstarSh : ℝ) / (2 * Tpl ^ 2) = ((28 : ℕ) : ℝ) + 0.15 := by unfold nstarSh Tpl; norm_num
  rw [this]; exact h.trans_eq (by norm_num)

theorem crit_sh : Real.exp ((nstarSh : ℝ) / (2 * Tpl ^ 2)) / 4 * S4two Tpl <
    4 / π ^ 2 * (Ysh ^ 2 / (1 + Ysh ^ 2)) * S2two Ysh := by
  have hpi0 := Real.pi_gt_d6
  have hpi1 := Real.pi_lt_d6
  have hT : (0 : ℝ) < Tpl := by unfold Tpl; norm_num
  have hY : (10 : ℝ) ^ 26 ≤ Ysh := by unfold Ysh; norm_num
  have hlT := log_Tpl_le_sharp
  have hl1 := log_two_pi_ge_sharp
  have hl2 := log_two_pi_le_sharp
  have hlY := le_log_Ysh
  have hlY' := log_Ysh_le
  have hlogle : Real.log (2 * π) ≤ Real.log Tpl :=
    Real.log_le_log (by positivity) (by unfold Tpl; linarith)
  have hS4 : S4two Tpl ≤ ((28.74 - 1.8) / 3 + 1 / 9) / (3.141592 * Tpl ^ 3) +
      (8 / 5 * 28.74 + 221 / 5) / Tpl ^ 4 := by
    unfold S4two
    have hnum : 0 ≤ (Real.log Tpl - Real.log (2 * π)) / 3 + 1 / 9 := by linarith
    have hl0 : 0 ≤ Real.log Tpl := by linarith
    gcongr
  have h0 : 0 ≤ S4two Tpl := by
    unfold S4two
    have : 0 ≤ (Real.log Tpl - Real.log (2 * π)) / 3 + 1 / 9 := by linarith
    have hl0 : 0 ≤ Real.log Tpl := by linarith
    positivity
  have hL : Real.exp ((nstarSh : ℝ) / (2 * Tpl ^ 2)) / 4 * S4two Tpl ≤
      2.7182818286 ^ 28 * (1 / (1 - 0.15 / 10)) ^ 10 / 4 *
        (((28.74 - 1.8) / 3 + 1 / 9) / (3.141592 * Tpl ^ 3) + (8 / 5 * 28.74 + 221 / 5) / Tpl ^ 4) := by
    gcongr
    exact exp_Xsh
  have hYp : 0 < Ysh := by linarith [show (0 : ℝ) < 10 ^ 26 by norm_num]
  have hS2 : (60.3 - 1.84 + 1) / (3.141593 * Ysh) - (8 / 5 * 100 + 222 / 5) / Ysh ^ 2 ≤ S2two Ysh := by
    unfold S2two
    have h1 : (60.3 - 1.84 + 1) / (3.141593 * Ysh) ≤ (Real.log Ysh - Real.log (2 * π) + 1) / (π * Ysh) := by
      gcongr
      linarith
    have h2 : (8 / 5 * Real.log Ysh + 222 / 5) / Ysh ^ 2 ≤ (8 / 5 * 100 + 222 / 5) / Ysh ^ 2 := by
      gcongr
    linarith
  have hfrac : (10 : ℝ) ^ 52 / (1 + 10 ^ 52) ≤ Ysh ^ 2 / (1 + Ysh ^ 2) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : (10 : ℝ) ^ 52 ≤ Ysh ^ 2 := by
      calc (10 : ℝ) ^ 52 = ((10 : ℝ) ^ 26) ^ 2 := by norm_num
        _ ≤ Ysh ^ 2 := pow_le_pow_left₀ (by positivity) hY 2
    nlinarith
  have hpos2 : 0 ≤ (60.3 - 1.84 + 1) / (3.141593 * Ysh) - (8 / 5 * 100 + 222 / 5) / Ysh ^ 2 := by
    rw [sub_nonneg, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hR : 4 / 3.141593 ^ 2 * ((10 : ℝ) ^ 52 / (1 + 10 ^ 52)) *
      ((60.3 - 1.84 + 1) / (3.141593 * Ysh) - (8 / 5 * 100 + 222 / 5) / Ysh ^ 2) ≤
      4 / π ^ 2 * (Ysh ^ 2 / (1 + Ysh ^ 2)) * S2two Ysh := by
    gcongr
  refine lt_of_le_of_lt hL (lt_of_lt_of_le ?_ hR)
  unfold Tpl Ysh
  norm_num

end LeanClassics.PartialLi
