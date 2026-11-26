import LeanClassics.GRH
-- Control for GRH.lean: every example before "Positive controls" MUST fail
-- (lines pinned in controls/plant_grh.sh); the positive controls after it MUST NOT.
open Complex LeanClassics.GRH

-- 1. trivial zeros not excluded (RH's hypotheses dropped)
example (h : GRHDirichlet) : ∀ s : ℂ, riemannZeta s = 0 → s.re = 1 / 2 := riemannHypothesis_of_grhDirichlet h
-- 2. zero-free right of 1/4 (GRH gives Re s > 1/2 only)
example (h : GRHDirichlet) {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 1 / 4 < s.re)
    (hpole : ¬ (χ = 1 ∧ s = 1)) : DirichletCharacter.LFunction χ s ≠ 0 := LFunction_ne_zero_of_grhDirichlet h χ hs hpole
-- 3. the pole of the principal character not excluded
example (h : GRHDirichlet) {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 1 / 2 < s.re) :
    DirichletCharacter.LFunction χ s ≠ 0 := LFunction_ne_zero_of_grhDirichlet h χ hs
-- 4. an Euler factor with coefficient of norm up to 2
example {a : ℂ} (ha : ‖a‖ ≤ 2) {p : ℕ} (hp : 2 ≤ p) {s : ℂ} (hs : 0 < s.re) :
    1 - a * (p : ℂ) ^ (-s) ≠ 0 := one_sub_mul_cpow_ne_zero ha hp hs

-- Positive controls: the true statements, retyped
example (h : GRHDirichlet) : RiemannHypothesis := riemannHypothesis_of_grhDirichlet h
example (h : GRHDirichlet) {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 1 / 2 < s.re)
    (hpole : ¬ (χ = 1 ∧ s = 1)) : DirichletCharacter.LFunction χ s ≠ 0 := LFunction_ne_zero_of_grhDirichlet h χ hs hpole
example (h : GRHDirichlet) {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : (7 / 8 : ℝ) < s.re)
    (hpole : ¬ (χ = 1 ∧ s = 1)) : DirichletCharacter.LFunction χ s ≠ 0 :=
  LFunction_ne_zero_of_seven_eighths_of_grhDirichlet h χ hs hpole
example {a : ℂ} (ha : ‖a‖ ≤ 1) {p : ℕ} (hp : 2 ≤ p) {s : ℂ} (hs : 0 < s.re) :
    1 - a * (p : ℂ) ^ (-s) ≠ 0 := one_sub_mul_cpow_ne_zero ha hp hs
