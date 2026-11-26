import LeanClassics.DVPExplicit
-- Control for DVPExplicit: every example before "Positive controls" MUST fail
-- (lines pinned in controls/plant_dvp_explicit.sh); the positive controls after it MUST NOT.
open Complex LeanClassics.DVPExplicit Zeta23

-- 1. constant 1/100 instead of 1/150
example (s : ℂ) (hγ : 1 ≤ |s.im|) (hσ : 1 - 1 / (100 * Real.log (|s.im| + 2)) ≤ s.re) :
    riemannZeta s ≠ 0 := riemannZeta_ne_zero_of_explicit_region s hγ hσ
-- 2. |Im s| ≥ 1/2 instead of ≥ 1
example (s : ℂ) (hγ : 1 / 2 ≤ |s.im|) (hσ : 1 - 1 / (150 * Real.log (|s.im| + 2)) ≤ s.re) :
    riemannZeta s ≠ 0 := riemannZeta_ne_zero_of_explicit_region s hγ hσ
-- 3. log(|t| + 1) instead of log(|t| + 2)
example (s : ℂ) (hγ : 1 ≤ |s.im|) (hσ : 1 - 1 / (150 * Real.log (|s.im| + 1)) ≤ s.re) :
    riemannZeta s ≠ 0 := riemannZeta_ne_zero_of_explicit_region s hγ hσ
-- 4. large-|t| form with 1/30 instead of 1/40
example (s : ℂ) (hγ : Real.exp 16 ≤ |s.im|) (hσ : 1 - 1 / (30 * Real.log |s.im|) ≤ s.re) :
    riemannZeta s ≠ 0 := riemannZeta_ne_zero_of_explicit_region_large s hγ hσ
-- 5. large-|t| form from |t| ≥ e^15
example (s : ℂ) (hγ : Real.exp 15 ≤ |s.im|) (hσ : 1 - 1 / (40 * Real.log |s.im|) ≤ s.re) :
    riemannZeta s ≠ 0 := riemannZeta_ne_zero_of_explicit_region_large s hγ hσ
-- 6. the 3-4-1 inequality with constant 4 instead of 19/4
example (ρ₀ : ℂ) (hρ₀ : IsNontrivialZero ρ₀) (hγ : 1 ≤ |ρ₀.im|) {σ : ℝ} (hσ1 : 1 < σ)
    (hσ2 : σ ≤ 1 + 1 / 20) :
    4 / (σ - ρ₀.re) ≤ 3 / (σ - 1) + 2 * Real.log (|ρ₀.im| + 6)
      + Real.log (2 * |ρ₀.im| + 6) / 2 + 4 := four_div_le ρ₀ hρ₀ hγ hσ1 hσ2
-- 7. the 3-4-1 inequality for σ ≤ 1 + 1/10
example (ρ₀ : ℂ) (hρ₀ : IsNontrivialZero ρ₀) (hγ : 1 ≤ |ρ₀.im|) {σ : ℝ} (hσ1 : 1 < σ)
    (hσ2 : σ ≤ 1 + 1 / 10) :
    4 / (σ - ρ₀.re) ≤ 3 / (σ - 1) + 2 * Real.log (|ρ₀.im| + 6)
      + Real.log (2 * |ρ₀.im| + 6) / 2 + 19 / 4 := four_div_le ρ₀ hρ₀ hγ hσ1 hσ2
-- 8. digamma input with − 1 instead of − 1/2
example {s : ℂ} (hs : 1 ≤ s.re) :
    (logDeriv Complex.Gammaℝ s).re ≤ Real.log (‖s‖ + 4) / 2 - 1 := re_logDeriv_Gammaℝ_le hs
-- 9. digamma input on Re s > 0
example {s : ℂ} (hs : 0 < s.re) :
    (logDeriv Complex.Gammaℝ s).re ≤ Real.log (‖s‖ + 4) / 2 - 1 / 2 := re_logDeriv_Gammaℝ_le hs

-- Positive controls: the true statements, retyped, are accepted.
example (s : ℂ) (hγ : 1 ≤ |s.im|) (hσ : 1 - 1 / (150 * Real.log (|s.im| + 2)) ≤ s.re) :
    riemannZeta s ≠ 0 := riemannZeta_ne_zero_of_explicit_region s hγ hσ
example (s : ℂ) (hγ : Real.exp 16 ≤ |s.im|) (hσ : 1 - 1 / (40 * Real.log |s.im|) ≤ s.re) :
    riemannZeta s ≠ 0 := riemannZeta_ne_zero_of_explicit_region_large s hγ hσ
example (ρ₀ : ℂ) (hρ₀ : IsNontrivialZero ρ₀) (hγ : 1 ≤ |ρ₀.im|) {σ : ℝ} (hσ1 : 1 < σ)
    (hσ2 : σ ≤ 1 + 1 / 20) :
    4 / (σ - ρ₀.re) ≤ 3 / (σ - 1) + 2 * Real.log (|ρ₀.im| + 6)
      + Real.log (2 * |ρ₀.im| + 6) / 2 + 19 / 4 := four_div_le ρ₀ hρ₀ hγ hσ1 hσ2
example {s : ℂ} (hs : 1 ≤ s.re) :
    (logDeriv Complex.Gammaℝ s).re ≤ Real.log (‖s‖ + 4) / 2 - 1 / 2 := re_logDeriv_Gammaℝ_le hs
