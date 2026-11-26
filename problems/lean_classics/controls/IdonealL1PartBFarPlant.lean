import LeanClassics.IdonealL1PartBFar
-- Control for IdonealL1PartBFar: every example before "Positive controls" MUST fail (lines are pinned in
-- controls/plant_idoneal_l1_partb_far.sh); the positive controls after it MUST NOT. Each is a near miss restated with
-- the same proof term.
open LeanClassics.IdonealL1 Zeta23.ThmE

variable {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (hq : 1 < q) (hχ1 : χ ≠ 1) (hodd : χ.Odd)

-- 1. the half-plane Re w ≥ 1 instead of 3/2
example : ∃ C : ℝ, 0 < C ∧ ∀ w : ℂ, 1 ≤ w.re →
    ‖logDeriv (completedLSym χ) w‖ ≤ C * Real.log (2 + ‖w‖) := norm_logDeriv_completedLSym_le_far hq hχ1 hodd
-- 2. a bound with no logarithm
example : ∃ C : ℝ, 0 < C ∧ ∀ w : ℂ, 3 / 2 ≤ w.re →
    ‖logDeriv (completedLSym χ) w‖ ≤ C := norm_logDeriv_completedLSym_le_far hq hχ1 hodd
-- 3. an even character
example (heven : χ.Even) : ∃ C : ℝ, 0 < C ∧ ∀ w : ℂ, 3 / 2 ≤ w.re →
    ‖logDeriv (completedLSym χ) w‖ ≤ C * Real.log (2 + ‖w‖) := norm_logDeriv_completedLSym_le_far hq hχ1 heven
-- 4. ‖L′/L‖ bounded on Re w ≥ 1
example : ∃ M : ℝ, 0 ≤ M ∧ ∀ w : ℂ, 1 ≤ w.re → ‖logDeriv (DirichletCharacter.LFunction χ) w‖ ≤ M :=
  norm_logDeriv_LFunction_le_far χ

-- Positive controls
example : ∃ C : ℝ, 0 < C ∧ ∀ w : ℂ, 3 / 2 ≤ w.re →
    ‖logDeriv (completedLSym χ) w‖ ≤ C * Real.log (2 + ‖w‖) := norm_logDeriv_completedLSym_le_far hq hχ1 hodd
example : ∃ M : ℝ, 0 ≤ M ∧ ∀ w : ℂ, 3 / 2 ≤ w.re → ‖logDeriv (DirichletCharacter.LFunction χ) w‖ ≤ M :=
  norm_logDeriv_LFunction_le_far χ
