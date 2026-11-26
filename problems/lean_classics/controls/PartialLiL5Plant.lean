import LeanClassics.PartialLiSharpNumeric
-- Control for PartialLiSharpLoss / PartialLiSharpZeta / PartialLiSharpNumeric: every line marked FAIL must fail
-- (pinned in controls/plant_partial_li_l5.sh); the positive controls after them must not.
open LeanClassics.Li LeanClassics.ZeroSum LeanClassics.PartialLi

-- 1. one index past n* = 685·10²⁴
example (hRH : ∀ ρ : StripZero, |ρ.1.im| ≤ 3 * 10 ^ 12 → ρ.1.re = 1 / 2) (hN : ∀ t, Real.exp 1 ≤ t → |zcount t - 2 * Mf t| ≤ 2 * Ef t) : 0 < liCoeff (685 * 10 ^ 24 + 1) := liCoeff_pos_of_RH_3e12_L5 hRH hN (by norm_num) (by norm_num) -- FAIL
-- 2. the numeric step must discriminate: the same bounds with N² for N = 590·10²⁴ on the right (criterion ratio 0.93) must fail
example : 2.7182818286 ^ 38 * (1 / (1 - (1 / 18 : ℝ) / 10)) ^ 10 * (4 * (2 / 5 * 28.74 + 11)) + BL5 < ((590 * 10 ^ 24 : ℝ)) ^ 2 * (4 / 3.141593 ^ 2 * ((10 : ℝ) ^ 52 / (1 + 10 ^ 52)) * ((60.6 - 1.84 + 1) / (3.141593 * YL5) - (8 / 5 * 100 + 222 / 5) / YL5 ^ 2)) := by unfold BL5 nstarL5 Tpl YL5; norm_num -- FAIL
-- 3. a cell exponent split too tight: e^{31 + 0.4509} ≤ e_hi^31·(1/0.96)^10 is false
example : Real.exp ((nstarL5 : ℝ) / (2 * (11/10 * Tpl) ^ 2)) ≤ 2.7182818286 ^ 31 * (1 / (1 - (0.4 : ℝ) / 10)) ^ 10 := by have e : (nstarL5 : ℝ) / (2 * (11/10 * Tpl) ^ 2) = ((31 : ℕ) : ℝ) + 0.4 := (by unfold nstarL5 Tpl; norm_num); rw [e]; exact (exp_le_split 31 10 (f := 0.4) (by norm_num) (by norm_num)).trans_eq (by norm_num) -- FAIL
-- 4. the sinh scaling is only for s ≤ 1
example : phi (2 * 1) ≤ 2 ^ 2 * phi 1 := phi_scale (by norm_num) (by norm_num) (by norm_num) -- FAIL
-- 5. 60.7 ≤ log Y (false: log Y = 60.6467)
example : 60.7 ≤ Real.log YL5 := by rw [Real.le_log_iff_exp_le (by unfold YL5; norm_num)]; refine ((exp_le_split 60 10 (f := 0.7) (by norm_num) (by norm_num)).trans_eq' (by norm_num)).trans ?_; unfold YL5; norm_num -- FAIL

-- Positive controls: the true statements, retyped
example (hRH : ∀ ρ : StripZero, |ρ.1.im| ≤ 3 * 10 ^ 12 → ρ.1.re = 1 / 2) (hN : ∀ t, Real.exp 1 ≤ t → |zcount t - 2 * Mf t| ≤ 2 * Ef t) : 0 < liCoeff (685 * 10 ^ 24) := liCoeff_pos_of_RH_3e12_L5 hRH hN (by norm_num) le_rfl
example : 2.7182818286 ^ 38 * (1 / (1 - (1 / 18 : ℝ) / 10)) ^ 10 * (4 * (2 / 5 * 28.74 + 11)) + BL5 < ((685 * 10 ^ 24 : ℝ)) ^ 2 * (4 / 3.141593 ^ 2 * ((10 : ℝ) ^ 52 / (1 + 10 ^ 52)) * ((60.6 - 1.84 + 1) / (3.141593 * YL5) - (8 / 5 * 100 + 222 / 5) / YL5 ^ 2)) := by unfold BL5 nstarL5 Tpl YL5; norm_num
example : 60.6 ≤ Real.log YL5 := le_log_YL5
