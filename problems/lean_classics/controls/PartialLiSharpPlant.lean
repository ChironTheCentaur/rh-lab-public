import LeanClassics.PartialLiZetaSharp
-- Control for PartialLiNumericSharp / PartialLiZetaSharp: every line marked FAIL must fail (pinned in
-- controls/plant_partial_li_sharp.sh); the positive controls after them must not.
open LeanClassics.Li LeanClassics.ZeroSum LeanClassics.PartialLi

-- 1. one index past n* = 5067·10²³
example (hRH : ∀ ρ : StripZero, |ρ.1.im| ≤ 3 * 10 ^ 12 → ρ.1.re = 1 / 2) (hN : ∀ t, Real.exp 1 ≤ t → |zcount t - 2 * Mf t| ≤ 2 * Ef t) : 0 < liCoeff (5067 * 10 ^ 23 + 1) := liCoeff_pos_of_RH_3e12_sharp hRH hN (by norm_num) (by norm_num) -- FAIL
-- 2. the numeric step must discriminate: exponent 28.25 (n* = 5.085·10²⁶, past the optimum 5.077·10²⁶) must fail
example : (2.7182818286 : ℝ) ^ 28 * (1 / (1 - 0.25 / 10)) ^ 10 / 4 * (((28.74 - 1.8) / 3 + 1 / 9) / (3.141592 * Tpl ^ 3) + (8 / 5 * 28.74 + 221 / 5) / Tpl ^ 4) < 4 / 3.141593 ^ 2 * ((10 : ℝ) ^ 52 / (1 + 10 ^ 52)) * ((60.3 - 1.84 + 1) / (3.141593 * Ysh) - (8 / 5 * 100 + 222 / 5) / Ysh ^ 2) := by unfold Tpl Ysh; norm_num -- FAIL
-- 3. log T ≤ 28.72 (false: log 3·10¹² = 28.7297) from the split lower bound
example : Real.log Tpl ≤ 28.72 := by rw [Real.log_le_iff_le_exp (by unfold Tpl; norm_num)]; refine le_trans ?_ ((le_exp_split 28 10 (f := 0.72) (by norm_num) (by norm_num)).trans_eq (by norm_num)); unfold Tpl; norm_num -- FAIL
-- 4. the exp upper split with f = k (division by zero)
example : Real.exp (1 + 10) ≤ 2.7182818286 ^ 1 * (1 / (1 - 10 / 10)) ^ 10 := exp_le_split 1 10 (f := 10) (by norm_num) (by norm_num) -- FAIL
-- 5. 60.4 ≤ log Y (false: log Y = 60.36)
example : 60.4 ≤ Real.log Ysh := by rw [Real.le_log_iff_exp_le (by unfold Ysh; norm_num)]; refine ((exp_le_split 60 10 (f := 0.4) (by norm_num) (by norm_num)).trans_eq' (by norm_num)).trans ?_; unfold Ysh; norm_num -- FAIL

-- Positive controls: the true statements, retyped
example (hRH : ∀ ρ : StripZero, |ρ.1.im| ≤ 3 * 10 ^ 12 → ρ.1.re = 1 / 2) (hN : ∀ t, Real.exp 1 ≤ t → |zcount t - 2 * Mf t| ≤ 2 * Ef t) : 0 < liCoeff (5067 * 10 ^ 23) := liCoeff_pos_of_RH_3e12_sharp hRH hN (by norm_num) le_rfl
example : Real.log Tpl ≤ 28.74 := log_Tpl_le_sharp
example : 60.3 ≤ Real.log Ysh := le_log_Ysh
