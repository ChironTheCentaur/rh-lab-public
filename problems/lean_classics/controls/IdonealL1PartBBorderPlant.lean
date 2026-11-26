import LeanClassics.IdonealL1PartBBorder
-- Control for IdonealL1PartBBorder: every example before "Positive controls" MUST fail (lines are pinned in
-- controls/plant_idoneal_l1_partb_border.sh); the positive controls after it MUST NOT. Each is a near miss restated
-- with the same proof term.
open LeanClassics.IdonealL1 Zeta23.ThmE Zeta23.XiPrime.ZeroFree

variable {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (hq : 1 < q) (hprim : χ.IsPrimitive) (hodd : χ.Odd)

-- 1. good heights only on 1 ≤ Re ≤ 2 (the hypothesis must reach down to Re = 1/2)
example : ∃ C : ℝ, 0 < C ∧ ∀ (B R : ℝ), 1 ≤ B → 2 ≤ R →
      (∀ p : ℂ, (p.im = R ∨ p.im = -R) → 1 ≤ p.re → p.re ≤ 2 →
        DirichletCharacter.LFunction χ p ≠ 0 ∧ ‖logDeriv (DirichletCharacter.LFunction χ) p‖ ≤ B) →
      ∀ p ∈ RectangleBorder (zc R) (wc R),
        ‖logDeriv (completedLSym χ) p‖ ≤ C * (B + Real.log (2 + R)) := norm_logDeriv_completedLSym_le_border hq hprim hodd
-- 2. the bound C · B without the log term
example : ∃ C : ℝ, 0 < C ∧ ∀ (B R : ℝ), 1 ≤ B → 2 ≤ R →
      (∀ p : ℂ, (p.im = R ∨ p.im = -R) → 1 / 2 ≤ p.re → p.re ≤ 2 →
        DirichletCharacter.LFunction χ p ≠ 0 ∧ ‖logDeriv (DirichletCharacter.LFunction χ) p‖ ≤ B) →
      ∀ p ∈ RectangleBorder (zc R) (wc R),
        ‖logDeriv (completedLSym χ) p‖ ≤ C * B := norm_logDeriv_completedLSym_le_border hq hprim hodd
-- 3. an even character
example (heven : χ.Even) : ∃ C : ℝ, 0 < C ∧ ∀ (B R : ℝ), 1 ≤ B → 2 ≤ R →
      (∀ p : ℂ, (p.im = R ∨ p.im = -R) → 1 / 2 ≤ p.re → p.re ≤ 2 →
        DirichletCharacter.LFunction χ p ≠ 0 ∧ ‖logDeriv (DirichletCharacter.LFunction χ) p‖ ≤ B) →
      ∀ p ∈ RectangleBorder (zc R) (wc R),
        ‖logDeriv (completedLSym χ) p‖ ≤ C * (B + Real.log (2 + R)) := norm_logDeriv_completedLSym_le_border hq hprim heven
-- 4. the good-height bound on −1 ≤ Re ≤ 3/2 (the fold only covers Re ≥ −1/2)
example : ∃ C : ℝ, 0 < C ∧ ∀ (B R : ℝ), 1 ≤ B → 1 ≤ R →
      (∀ p : ℂ, (p.im = R ∨ p.im = -R) → 1 / 2 ≤ p.re → p.re ≤ 2 →
        DirichletCharacter.LFunction χ p ≠ 0 ∧ ‖logDeriv (DirichletCharacter.LFunction χ) p‖ ≤ B) →
      ∀ w : ℂ, (w.im = R ∨ w.im = -R) → -1 ≤ w.re → w.re ≤ 3 / 2 →
        ‖logDeriv (completedLSym χ) w‖ ≤ C * (B + Real.log (2 + R)) := norm_logDeriv_completedLSym_le_goodHeight hq hprim hodd

-- Positive controls
example : ∃ C : ℝ, 0 < C ∧ ∀ (B R : ℝ), 1 ≤ B → 2 ≤ R →
      (∀ p : ℂ, (p.im = R ∨ p.im = -R) → 1 / 2 ≤ p.re → p.re ≤ 2 →
        DirichletCharacter.LFunction χ p ≠ 0 ∧ ‖logDeriv (DirichletCharacter.LFunction χ) p‖ ≤ B) →
      ∀ p ∈ RectangleBorder (zc R) (wc R),
        ‖logDeriv (completedLSym χ) p‖ ≤ C * (B + Real.log (2 + R)) := norm_logDeriv_completedLSym_le_border hq hprim hodd
example : ∃ C : ℝ, 0 < C ∧ ∀ (B R : ℝ), 1 ≤ B → 1 ≤ R →
      (∀ p : ℂ, (p.im = R ∨ p.im = -R) → 1 / 2 ≤ p.re → p.re ≤ 2 →
        DirichletCharacter.LFunction χ p ≠ 0 ∧ ‖logDeriv (DirichletCharacter.LFunction χ) p‖ ≤ B) →
      ∀ w : ℂ, (w.im = R ∨ w.im = -R) → -1 / 2 ≤ w.re → w.re ≤ 3 / 2 →
        ‖logDeriv (completedLSym χ) w‖ ≤ C * (B + Real.log (2 + R)) := norm_logDeriv_completedLSym_le_goodHeight hq hprim hodd
