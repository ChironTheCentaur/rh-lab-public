import LeanClassics.LiLineHalfPlane
-- Control for LiLineHalfPlane: every example before "Positive controls" MUST fail (lines are pinned in
-- controls/plant_lilinehalfplane.sh); the positive controls after it MUST NOT.
open LeanClassics.SBMGen LeanClassics.QuasiRH LeanClassics.SekatskiiLine LeanClassics.LiLineHalfPlane

-- 1. masterRowsPlus has 31 rows
example (b : ℝ) : (masterRowsPlus b).length = 31 := rfl
-- 2. Li positivity at bLiu on the wrong side of the diagonal (a > bLiu)
example (H : LiuHalfPlane) {a : ℝ} (ha : bLiu < a) (n : ℕ) : 0 ≤ liCoeffLine bLiu a n := liCoeffLine_nonneg_of_liu H ha n
-- 3. all 32 rows at an exponent below bLiu
example (H : LiuHalfPlane) : ∀ p ∈ masterRowsPlus (bLiu - 1 / 100), p := master_rows_plus_of_liu H
-- 4. all 32 rows at bLiu with no half-plane assumed
example : ∀ p ∈ masterRowsPlus bLiu, p := master_rows_plus_of_zeroFreeRight (b := bLiu) (by assumption)
-- 5. the SBM row without its b < 1 guard
example (b : ℝ) : List.TFAE (LeanClassics.UnifyLiu.masterRows b ++ [liLineRow b, 1 / 2 ≤ b ∧ ∀ a : ℝ, 0 < a → sbmEq b a]) := master_tfae_plus b
-- 6. SBM equality at 7/8 for a = 0
example (H : OAIQuasiRH) : sbmEq (7 / 8) 0 := sbm_mul_of_oai H (a := 0) (by norm_num)
-- 7. OAI's 7/8 instance used at b = 3/4
example (H : OAIQuasiRH) {a : ℝ} (ha : a < 3 / 4) (n : ℕ) : 0 ≤ liCoeffLine (3 / 4) a n := liCoeffLine_nonneg_of_oai H ha n
-- 8. reflected side at 1 − bLiu with a below 1 − bLiu
example (H : LiuHalfPlane) {a : ℝ} (ha : a < 1 - bLiu) (n : ℕ) (hn : 1 ≤ n) : 0 ≤ liCoeffLine (1 - bLiu) a n := liCoeffLine_reflect_nonneg_of_liu H ha n hn

-- Positive controls: the true statements, retyped, are accepted.
example (b : ℝ) : (masterRowsPlus b).length = 32 := rfl
example (b : ℝ) : List.TFAE (masterRowsPlus b) := master_tfae_plus b
example (H : LiuHalfPlane) : ∀ p ∈ masterRowsPlus bLiu, p := master_rows_plus_of_liu H
example (H : LiuHalfPlane) {a : ℝ} (ha : a < bLiu) (n : ℕ) : 0 ≤ liCoeffLine bLiu a n := liCoeffLine_nonneg_of_liu H ha n
example (H : LiuHalfPlane) {a : ℝ} (ha : 0 < a) : sbmEq bLiu a := sbm_mul_of_liu H ha
example (H : OAIQuasiRH) : ∀ p ∈ masterRowsPlus (7 / 8), p := master_rows_plus_of_oai H
example (H : LiuHalfPlane) : ∀ p ∈ masterRowsPlus (7 / 8), p := master_rows_plus_seven_eighths_of_liu H
example (H : LiuHalfPlane) : liLineRow bLiu ∈ masterRowsPlus bLiu := by simp [masterRowsPlus]
