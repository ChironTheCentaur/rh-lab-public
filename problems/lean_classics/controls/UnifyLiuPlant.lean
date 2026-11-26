import LeanClassics.UnifyLiu
-- Control for UnifyLiu: every example before "Positive controls" MUST fail (lines are pinned in
-- controls/plant_unifyliu.sh); the positive controls after it MUST NOT.
open Filter LeanClassics.SBMGen LeanClassics.QuasiRH LeanClassics.UnifyLiu

-- 1. masterRows has 29 rows
example (b : ℝ) : (masterRows b).length = 29 := rfl
-- 2. masterRows with its first row replaced by Θ < b
example (b : ℝ) : List.TFAE (LeanClassics.Abscissa.zeroAbscissa < b :: (masterRows b).tail) := master_tfae_rows b
-- 3. all rows at an exponent below bLiu
example (H : LiuHalfPlane) : ∀ p ∈ masterRows (bLiu - 1 / 100), p := master_rows_of_liu H
-- 4. prime gap at bLiu without the log² factor
example (H : LiuHalfPlane) :
    ∃ C : ℝ, ∀ᶠ x : ℝ in atTop, ∃ p : ℕ, p.Prime ∧ x < p ∧ (p : ℝ) ≤ x + C * x ^ bLiu :=
  prime_gap_of_liu H
-- 5. all rows hold with no half-plane assumed
example : ∀ p ∈ masterRows bLiu, p := master_rows_of_zeroFreeRight (b := bLiu) (by assumption)

-- Positive controls: the true statements, retyped, are accepted.
example (b : ℝ) : (masterRows b).length = 30 := rfl
example (b : ℝ) : List.TFAE (masterRows b) := master_tfae_rows b
example (H : LiuHalfPlane) : ∀ p ∈ masterRows bLiu, p := master_rows_of_liu H
example (H : LiuHalfPlane) :
    ∃ C : ℝ, ∀ᶠ x : ℝ in atTop,
      ∃ p : ℕ, p.Prime ∧ x < p ∧ (p : ℝ) ≤ x + C * (x ^ bLiu * Real.log x ^ 2) :=
  prime_gap_of_liu H
example (H : LiuHalfPlane) : ZeroFreeRight bLiu ∈ masterRows bLiu := List.mem_cons_self
