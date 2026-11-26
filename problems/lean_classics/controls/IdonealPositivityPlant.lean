import LeanClassics.IdonealPositivity
-- Control for IdonealPositivity: every example before "Positive controls" MUST fail (lines are pinned in
-- controls/plant_idoneal_positivity.sh); the positive controls after it MUST NOT. Each is a near miss restated with
-- the same proof term.
open LeanClassics.IdonealL1

variable {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (hχ1 : χ ≠ 1) (hχ2 : χ ^ 2 = 1)

-- 1. Re L(1, χ) < 0
example : (DirichletCharacter.LFunction χ 1).re < 0 := LFunction_one_re_pos hχ1 hχ2
-- 2. Im L(1, χ) > 0
example : 0 < (DirichletCharacter.LFunction χ 1).im := LFunction_one_im_eq_zero hχ1 hχ2
-- 3. positivity at σ = 1 from the σ > 1 lemma
example : ∃ r : ℝ, 0 < r ∧ DirichletCharacter.LFunction χ ((1 : ℝ) : ℂ) = (r : ℂ) :=
  LFunction_ofReal_pos_of_one_lt hχ2 (le_refl (1 : ℝ))
-- 4. ‖L(1, χ)‖ = −Re L(1, χ)
example : ‖DirichletCharacter.LFunction χ 1‖ = -(DirichletCharacter.LFunction χ 1).re :=
  norm_LFunction_one_eq_re hχ1 hχ2

-- Positive controls
example : 0 < (DirichletCharacter.LFunction χ 1).re := LFunction_one_re_pos hχ1 hχ2
example : (DirichletCharacter.LFunction χ 1).im = 0 := LFunction_one_im_eq_zero hχ1 hχ2
example : ‖DirichletCharacter.LFunction χ 1‖ = (DirichletCharacter.LFunction χ 1).re :=
  norm_LFunction_one_eq_re hχ1 hχ2
