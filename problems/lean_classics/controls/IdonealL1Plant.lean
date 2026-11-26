import LeanClassics.IdonealL1
-- Control for IdonealL1: every example before "Positive controls" MUST fail (lines are pinned in
-- controls/plant_idoneal_l1.sh); the positive controls after it MUST NOT. Each is a near miss of `log_L_one_ge`
-- restated with the same proof term.
open LeanClassics.IdonealL1

variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ1 : χ ≠ 1) (hχ2 : χ ^ 2 = 1)
  (hH : HadamardReChi χ) {g : ℝ} (hg : 0 < g) (hg1 : g ≤ 1)
  (hzf : ∀ s : ℂ, DirichletCharacter.LFunction χ s = 0 → 0 < s.re → s.re ≤ 1 - g) {δ : ℝ} (hδ : 0 < δ)

-- 1. 2g instead of 4g in the conductor term
example : Real.log ((riemannZeta ((2 * (1 + δ) : ℝ) : ℂ)).re / (riemannZeta ((1 + δ : ℝ) : ℂ)).re)
    - (δ + δ ^ 2 / (2 * g)) * (-(logDeriv riemannZeta ((1 + δ : ℝ) : ℂ)).re + digamma (1 + δ / 2) / 2)
    - Real.eulerMascheroniConstant * δ / 2 - δ ^ 2 * Real.log (q / Real.pi) / (2 * g)
    ≤ Real.log ‖DirichletCharacter.LFunction χ 1‖ := log_L_one_ge χ hχ1 hχ2 hH hg hg1 hzf hδ
-- 2. the γδ/2 term dropped
example : Real.log ((riemannZeta ((2 * (1 + δ) : ℝ) : ℂ)).re / (riemannZeta ((1 + δ : ℝ) : ℂ)).re)
    - (δ + δ ^ 2 / (2 * g)) * (-(logDeriv riemannZeta ((1 + δ : ℝ) : ℂ)).re + digamma (1 + δ / 2) / 2)
    - δ ^ 2 * Real.log (q / Real.pi) / (4 * g)
    ≤ Real.log ‖DirichletCharacter.LFunction χ 1‖ := log_L_one_ge χ hχ1 hχ2 hH hg hg1 hzf hδ
-- 3. δ²/g instead of δ²/(2g) in the coefficient
example : Real.log ((riemannZeta ((2 * (1 + δ) : ℝ) : ℂ)).re / (riemannZeta ((1 + δ : ℝ) : ℂ)).re)
    - (δ + δ ^ 2 / g) * (-(logDeriv riemannZeta ((1 + δ : ℝ) : ℂ)).re + digamma (1 + δ / 2) / 2)
    - Real.eulerMascheroniConstant * δ / 2 - δ ^ 2 * Real.log (q / Real.pi) / (4 * g)
    ≤ Real.log ‖DirichletCharacter.LFunction χ 1‖ := log_L_one_ge χ hχ1 hχ2 hH hg hg1 hzf hδ
-- 4. ψ with the sign flipped
example : Real.log ((riemannZeta ((2 * (1 + δ) : ℝ) : ℂ)).re / (riemannZeta ((1 + δ : ℝ) : ℂ)).re)
    - (δ + δ ^ 2 / (2 * g)) * (-(logDeriv riemannZeta ((1 + δ : ℝ) : ℂ)).re - digamma (1 + δ / 2) / 2)
    - Real.eulerMascheroniConstant * δ / 2 - δ ^ 2 * Real.log (q / Real.pi) / (4 * g)
    ≤ Real.log ‖DirichletCharacter.LFunction χ 1‖ := log_L_one_ge χ hχ1 hχ2 hH hg hg1 hzf hδ
-- 5. +γδ/2 instead of −γδ/2 (a ζ-ratio swap here fails only by heartbeat timeout, so it is not used)
example : Real.log ((riemannZeta ((2 * (1 + δ) : ℝ) : ℂ)).re / (riemannZeta ((1 + δ : ℝ) : ℂ)).re)
    - (δ + δ ^ 2 / (2 * g)) * (-(logDeriv riemannZeta ((1 + δ : ℝ) : ℂ)).re + digamma (1 + δ / 2) / 2)
    + Real.eulerMascheroniConstant * δ / 2 - δ ^ 2 * Real.log (q / Real.pi) / (4 * g)
    ≤ Real.log ‖DirichletCharacter.LFunction χ 1‖ := log_L_one_ge χ hχ1 hχ2 hH hg hg1 hzf hδ
-- 6. the OAI instance at g = 1/4 (the half-plane gives only g = 1/8)
example (H : LeanClassics.SiegelExplicit.OAIDirichletSevenEighths) :
    Real.log ((riemannZeta ((2 * (1 + δ) : ℝ) : ℂ)).re / (riemannZeta ((1 + δ : ℝ) : ℂ)).re)
    - (δ + δ ^ 2 / (2 * (1 / 4))) * (-(logDeriv riemannZeta ((1 + δ : ℝ) : ℂ)).re + digamma (1 + δ / 2) / 2)
    - Real.eulerMascheroniConstant * δ / 2 - δ ^ 2 * Real.log (q / Real.pi) / (4 * (1 / 4))
    ≤ Real.log ‖DirichletCharacter.LFunction χ 1‖ := log_L_one_ge_of_oai H χ hχ1 hχ2 hH hδ

-- Positive controls
example : Real.log ((riemannZeta ((2 * (1 + δ) : ℝ) : ℂ)).re / (riemannZeta ((1 + δ : ℝ) : ℂ)).re)
    - (δ + δ ^ 2 / (2 * g)) * (-(logDeriv riemannZeta ((1 + δ : ℝ) : ℂ)).re + digamma (1 + δ / 2) / 2)
    - Real.eulerMascheroniConstant * δ / 2 - δ ^ 2 * Real.log (q / Real.pi) / (4 * g)
    ≤ Real.log ‖DirichletCharacter.LFunction χ 1‖ := log_L_one_ge χ hχ1 hχ2 hH hg hg1 hzf hδ
example (H : LeanClassics.SiegelExplicit.OAIDirichletSevenEighths) :
    Real.log ((riemannZeta ((2 * (1 + δ) : ℝ) : ℂ)).re / (riemannZeta ((1 + δ : ℝ) : ℂ)).re)
    - (δ + δ ^ 2 / (2 * (1 / 8))) * (-(logDeriv riemannZeta ((1 + δ : ℝ) : ℂ)).re + digamma (1 + δ / 2) / 2)
    - Real.eulerMascheroniConstant * δ / 2 - δ ^ 2 * Real.log (q / Real.pi) / (4 * (1 / 8))
    ≤ Real.log ‖DirichletCharacter.LFunction χ 1‖ := log_L_one_ge_of_oai H χ hχ1 hχ2 hH hδ
