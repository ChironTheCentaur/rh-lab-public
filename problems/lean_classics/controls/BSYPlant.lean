import LeanClassics.BSYIff
-- Control for the BSY modules: every example before "Positive controls" MUST fail (lines are pinned in
-- controls/plant_bsy.sh); the positive controls after it MUST NOT. Each failing example is a near miss.
open Complex MeasureTheory LeanClassics.BSY

-- 1. The weight 1/(1 + t^2) in place of 1/(1/4 + t^2)
example : RiemannHypothesis ↔ ∫ t : ℝ, Real.log ‖riemannZeta (1 / 2 + (t : ℂ) * I)‖ / (1 + t ^ 2) = 0 :=
  riemannHypothesis_iff_bsy
-- 2. The line Re s = 1/4 in place of 1/2
example : RiemannHypothesis ↔ ∫ t : ℝ, Real.log ‖riemannZeta (1 / 4 + (t : ℂ) * I)‖ / (1 / 4 + t ^ 2) = 0 :=
  riemannHypothesis_iff_bsy
-- 3. The zero sum with the ratio inverted
example (S : Finset ℂ) (hS : ∀ ρ ∈ S, riemannZeta ρ = 0 ∧ 1 / 2 < ρ.re) :
    ∑ ρ ∈ S, Real.log (‖ρ - 1‖ / ‖ρ‖) ≤ (2 * Real.pi)⁻¹ * ∫ t, bsyIntegrand t :=
  sum_le_bsy S hS
-- 4. The Jensen form with r = 1 allowed
example : RiemannHypothesis ↔
    ∀ r : ℝ, 0 < r → r ≤ 1 → Real.circleAverage (fun z => Real.log ‖g z‖) 0 r = 0 :=
  riemannHypothesis_iff_circleAverage_eq_zero
-- 5. The integral is 0 claimed without RH
example : ∫ t, bsyIntegrand t = 0 := bsy_eq_zero_of_riemannHypothesis
-- 6. The map is s = 1/(1 + z)
example (z : ℂ) : toS z = (1 + z)⁻¹ := rfl
-- 7. The monotonicity bound with the sign of the correction flipped
example (hRH : RiemannHypothesis) {t : ℝ} (ht : riemannZeta (1 / 2 + (t : ℂ) * I) ≠ 0) {σ : ℝ}
    (h1 : 1 / 2 ≤ σ) (h2 : σ ≤ 3 / 4) :
    Real.log ‖riemannZeta (1 / 2 + (t : ℂ) * I)‖ + (σ - 1 / 2) * B t
      ≤ Real.log ‖riemannZeta ((σ : ℂ) + t * I)‖ :=
  log_norm_zeta_ge hRH ht h1 h2

-- Positive controls: the true statements and definitions, retyped, are accepted.
example : RiemannHypothesis ↔ ∫ t : ℝ, Real.log ‖riemannZeta (1 / 2 + (t : ℂ) * I)‖ / (1 / 4 + t ^ 2) = 0 :=
  riemannHypothesis_iff_bsy
example (S : Finset ℂ) (hS : ∀ ρ ∈ S, riemannZeta ρ = 0 ∧ 1 / 2 < ρ.re) :
    ∑ ρ ∈ S, Real.log (‖ρ‖ / ‖ρ - 1‖) ≤ (2 * Real.pi)⁻¹ * ∫ t, bsyIntegrand t :=
  sum_le_bsy S hS
example : RiemannHypothesis ↔
    ∀ r : ℝ, 0 < r → r < 1 → Real.circleAverage (fun z => Real.log ‖g z‖) 0 r = 0 :=
  riemannHypothesis_iff_circleAverage_eq_zero
example (hRH : RiemannHypothesis) : ∫ t, bsyIntegrand t = 0 := bsy_eq_zero_of_riemannHypothesis hRH
example (z : ℂ) : toS z = (1 - z)⁻¹ := rfl
example (hRH : RiemannHypothesis) {t : ℝ} (ht : riemannZeta (1 / 2 + (t : ℂ) * I) ≠ 0) {σ : ℝ}
    (h1 : 1 / 2 ≤ σ) (h2 : σ ≤ 3 / 4) :
    Real.log ‖riemannZeta (1 / 2 + (t : ℂ) * I)‖ - (σ - 1 / 2) * B t
      ≤ Real.log ‖riemannZeta ((σ : ℂ) + t * I)‖ :=
  log_norm_zeta_ge hRH ht h1 h2
example (t : ℝ) : bsyIntegrand t = Real.log ‖riemannZeta (1 / 2 + (t : ℂ) * I)‖ / (1 / 4 + t ^ 2) := rfl
