import LeanClassics.PartialLiCountNumeric
-- Control for RvMExplicit / PartialLiCount / PartialLiGen / PartialLiCountNumeric: every line marked FAIL must fail
-- (pinned in controls/plant_partial_li_count.sh); the positive controls after them must not.
open LeanClassics.Li LeanClassics.ZeroSum LeanClassics.PartialLi Zeta23

-- 1. one index past n* = 685·10²⁴
example (hRH : ∀ ρ : StripZero, |ρ.1.im| ≤ 3 * 10 ^ 12 → ρ.1.re = 1 / 2) : 0 < liCoeff (685 * 10 ^ 24 + 1) := liCoeff_pos_of_RH_3e12_count hRH (by norm_num) (by norm_num) -- FAIL
-- 2. the two-sided count is 2N, not N: the bridge's own proof must not give N
example {t₁ t₂ : ℝ} (h0 : 0 ≤ t₁) (h12 : t₁ ≤ t₂) (h : 0 < Ncount t₁ t₂) : zcount t₂ - zcount t₁ = (Ncount t₁ t₂ : ℝ) := by rw [zcount_sub_eq h0 h12]; ring -- FAIL
-- 3. the numeric step must see the error E: crit_count's last step with E = 10¹² log t + 1 fails (LHS ≈ 3.7·10³⁰ > RHS ≈ 1.7·10²⁸)
example : 2.7182818286 ^ 38 * (1 / (1 - (1 / 18 : ℝ) / 10)) ^ 10 * (4 * (10 ^ 12 * 28.74 + 1)) + (1 + kCount) * BL5 < ((685 * 10 ^ 24 : ℝ)) ^ 2 * (4 / 3.141593 ^ 2 * ((10 : ℝ) ^ 52 / (1 + 10 ^ 52)) * ((60.6 - 1.84 + 1) / (3.141593 * YL5) - (4 * 10 ^ 12 * 100 + 4 * 1 + 10 ^ 12) / YL5 ^ 2)) := by unfold BL5 kCount nstarL5 Tpl YL5; norm_num -- FAIL
-- 4. Backlund's constant: log 40 = 3.6889 > 3.6
example : Real.log 40 ≤ 3.6 := by rw [Real.log_le_iff_le_exp (by norm_num)]; have he := Real.exp_one_gt_d9; have h : (2.7 : ℝ) ^ 4 ≤ Real.exp 1 ^ 4 := pow_le_pow_left₀ (by norm_num) (by linarith) 4; rw [← Real.exp_nat_mul] at h; norm_num at h ⊢; linarith -- FAIL
-- 5. log(9/8) = 0.1178 < 1/8
example : (1 / 8 : ℝ) ≤ Real.log ((0.9 : ℝ) / 0.8) := by have h := Real.one_sub_inv_le_log_of_pos (show (0:ℝ) < 0.9 / 0.8 by norm_num); norm_num at h ⊢; linarith -- FAIL
-- 6. the explicit count needs t₁ ≥ 4 (the Backlund and Stirling inputs): t₁ = 1 is not covered
example {t₂ : ℝ} (h12 : 1 ≤ t₂) := LeanClassics.RvMExplicit.Ncount_sub_F (t₁ := 1) (by norm_num) h12 -- FAIL

-- Positive controls: the true statements, retyped
example (hRH : ∀ ρ : StripZero, |ρ.1.im| ≤ 3 * 10 ^ 12 → ρ.1.re = 1 / 2) : 0 < liCoeff (685 * 10 ^ 24) := liCoeff_pos_of_RH_3e12_count hRH (by norm_num) le_rfl
example {t₁ t₂ : ℝ} (h0 : 0 ≤ t₁) (h12 : t₁ ≤ t₂) : zcount t₂ - zcount t₁ = 2 * (Ncount t₁ t₂ : ℝ) := zcount_sub_eq h0 h12
example : Real.log 40 ≤ 4 := LeanClassics.RvMExplicit.log_forty_le
example {t₁ t₂ : ℝ} (h4 : 4 ≤ t₁) (h12 : t₁ ≤ t₂) : |zcount t₂ - zcount t₁ - 2 * (Mf t₂ - Mf t₁)| ≤ 2 * (Ex t₁ + Ex t₂) := zcount_sub_le h4 h12
example : 2.7182818286 ^ 38 * (1 / (1 - (1 / 18 : ℝ) / 10)) ^ 10 * (4 * (110 * 28.74 + 1)) + (1 + kCount) * BL5 < ((685 * 10 ^ 24 : ℝ)) ^ 2 * (4 / 3.141593 ^ 2 * ((10 : ℝ) ^ 52 / (1 + 10 ^ 52)) * ((60.6 - 1.84 + 1) / (3.141593 * YL5) - (4 * 110 * 100 + 4 * 1 + 110) / YL5 ^ 2)) := by unfold BL5 kCount nstarL5 Tpl YL5; norm_num
