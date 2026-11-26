import LeanClassics.PartialLiQRH
-- Control for PartialLiQRH: every line marked FAIL must fail (pinned in controls/plant_partial_li_qrh.sh); the
-- positive controls after them must not.
open LeanClassics.Li LeanClassics.ZeroSum LeanClassics.PartialLi

-- 1. one index past n* = 912·10²⁴
example (hRH : ∀ ρ : StripZero, |ρ.1.im| ≤ 3 * 10 ^ 12 → ρ.1.re = 1 / 2) (hQ : ∀ ρ : StripZero, ρ.1.re ≤ 7 / 8) : 0 < liCoeff (912 * 10 ^ 24 + 1) := liCoeff_pos_of_RH_3e12_qrh hRH hQ (by norm_num) (by norm_num) -- FAIL
-- 2. the reuse of L5's integral needs κN ≤ 685·10²⁴: N = 914·10²⁴ gives 685.5·10²⁴
example : (3 / 4 : ℝ) * ((914 * 10 ^ 24 : ℕ) : ℝ) ≤ nstarL5 := by unfold nstarL5; push_cast; norm_num -- FAIL
-- 3. a weaker half-plane (Re ρ ≤ 15/16) does not give κ = 3/4 (exact counterexample β = 0.9, γ = 1)
example : |2 * (0.9 : ℝ) - 1| ≤ 3 / 4 := by norm_num [abs_of_pos] -- FAIL
-- 4. the reflection lemma is bound to 7/8: a 15/16 half-plane must not discharge it
example (hQ : ∀ ρ : StripZero, ρ.1.re ≤ 15 / 16) (ρ : StripZero) : |2 * ρ.1.re - 1| ≤ 3 / 4 := abs_two_re_sub_one_le_of_seven_eighths hQ ρ -- FAIL
-- 5. the numeric step must discriminate: the same bounds with N = 500·10²⁴ on the right (ratio 0.918) must fail
example : 2.7182818286 ^ 38 * (1 / (1 - (1 / 18 : ℝ) / 10)) ^ 10 * (4 * (110 * 28.74 + 1)) + (1 + kCount) * BL5 < ((500 * 10 ^ 24 : ℝ)) ^ 2 * (4 / 3.141593 ^ 2 * ((10 : ℝ) ^ 52 / (1 + 10 ^ 52)) * ((60.6 - 1.84 + 1) / (3.141593 * (500 * 10 ^ 24 / 3.14159)) - (4 * 110 * 100 + 4 * 1 + 110) / (500 * 10 ^ 24 / 3.14159) ^ 2)) := by unfold BL5 kCount nstarL5 Tpl; norm_num -- FAIL

-- Positive controls: the true statements, retyped
example (hRH : ∀ ρ : StripZero, |ρ.1.im| ≤ 3 * 10 ^ 12 → ρ.1.re = 1 / 2) (hQ : ∀ ρ : StripZero, ρ.1.re ≤ 7 / 8) : 0 < liCoeff (912 * 10 ^ 24) := liCoeff_pos_of_RH_3e12_qrh hRH hQ (by norm_num) le_rfl
example : (3 / 4 : ℝ) * ((912 * 10 ^ 24 : ℕ) : ℝ) ≤ nstarL5 := by unfold nstarL5; push_cast; norm_num
example : 2.7182818286 ^ 38 * (1 / (1 - (1 / 18 : ℝ) / 10)) ^ 10 * (4 * (110 * 28.74 + 1)) + (1 + kCount) * BL5 < ((912 * 10 ^ 24 : ℝ)) ^ 2 * (4 / 3.141593 ^ 2 * ((10 : ℝ) ^ 52 / (1 + 10 ^ 52)) * ((60.6 - 1.84 + 1) / (3.141593 * YQ) - (4 * 110 * 100 + 4 * 1 + 110) / YQ ^ 2)) := by unfold BL5 kCount nstarL5 Tpl YQ; norm_num
