import LeanClassics.SBM
-- Control for SBMDisc.lean / SBM.lean: the near misses numbered 1-8 below MUST each fail (at the line of their
-- proof term, listed in controls/plant_sbm.sh); the positive controls after them MUST NOT.
open Complex MeasureTheory LeanClassics.BSY LeanClassics.SBM

-- 1. Theorem 2 with the factor a/(2π) in place of a/π
example {a : ℝ} (ha : 0 < a) : RiemannHypothesis ↔
    a / (2 * Real.pi) * ∫ t : ℝ, Real.log ‖riemannZeta (1 / 2 + (t : ℂ) * I)‖ / (a ^ 2 + t ^ 2)
      = Real.log ‖riemannZeta ((a : ℂ) + 1 / 2) * ((a : ℂ) - 1 / 2) / ((a : ℂ) + 1 / 2)‖ :=
  riemannHypothesis_iff_sbm ha
-- 2. Theorem 2 without the division by a + 1/2 (that is Theorem 3's right side)
example {a : ℝ} (ha : 0 < a) : RiemannHypothesis ↔
    a / Real.pi * ∫ t : ℝ, Real.log ‖riemannZeta (1 / 2 + (t : ℂ) * I)‖ / (a ^ 2 + t ^ 2)
      = Real.log ‖riemannZeta ((a : ℂ) + 1 / 2) * ((a : ℂ) - 1 / 2)‖ :=
  riemannHypothesis_iff_sbm ha
-- 3. Theorem 3 with Theorem 2's right side
example {a : ℝ} (ha : 0 < a) : RiemannHypothesis ↔
    a / Real.pi * ∫ t : ℝ,
        Real.log ‖riemannZeta (1 / 2 + (t : ℂ) * I) * (-1 / 2 + (t : ℂ) * I)‖ / (a ^ 2 + t ^ 2)
      = Real.log ‖riemannZeta ((a : ℂ) + 1 / 2) * ((a : ℂ) - 1 / 2) / ((a : ℂ) + 1 / 2)‖ :=
  riemannHypothesis_iff_sbm_mul ha
-- 4. The weight 1/(a + t²) in place of 1/(a² + t²)
example {a : ℝ} (ha : 0 < a) : RiemannHypothesis ↔
    a / Real.pi * ∫ t : ℝ, Real.log ‖riemannZeta (1 / 2 + (t : ℂ) * I)‖ / (a + t ^ 2)
      = Real.log ‖riemannZeta ((a : ℂ) + 1 / 2) * ((a : ℂ) - 1 / 2) / ((a : ℂ) + 1 / 2)‖ :=
  riemannHypothesis_iff_sbm ha
-- 5. Theorem 2 claimed for a ≥ 0 (a = 0 is not covered)
example {a : ℝ} (ha : 0 ≤ a) : RiemannHypothesis ↔
    a / Real.pi * ∫ t : ℝ, Real.log ‖riemannZeta (1 / 2 + (t : ℂ) * I)‖ / (a ^ 2 + t ^ 2)
      = Real.log ‖riemannZeta ((a : ℂ) + 1 / 2) * ((a : ℂ) - 1 / 2) / ((a : ℂ) + 1 / 2)‖ :=
  riemannHypothesis_iff_sbm ha
-- 6. An off-line zero lowering the integral instead of raising it
example {c : ℝ} (hc : 0 < c) {ρ : ℂ} (hz : riemannZeta ρ = 0) (hρ : 1 / 2 < ρ.re) :
    ∫ t : ℝ, Real.log ‖riemannZeta₁ (1 / 2 + ((c * t : ℝ) : ℂ) * I)‖ / (1 / 4 + t ^ 2)
      < 2 * Real.pi * Real.log ‖riemannZeta₁ ((1 / 2 + c / 2 : ℝ) : ℂ)‖ :=
  lt_integral_R_line hc hz hρ
-- 7. The average of log‖A(toS w) − 1‖ as log(1 + c)
example {c : ℝ} (hc : 0 < c) :
    Real.circleAverage (fun w => Real.log ‖A c 0 (toS w) - 1‖) 0 1 = Real.log (1 + c) :=
  circleAverage_log_norm_A_sub_one hc
-- 8. The line identity claimed without RH
example {c : ℝ} (hc : 0 < c) :
    ∫ t : ℝ, Real.log ‖riemannZeta₁ (1 / 2 + ((c * t : ℝ) : ℂ) * I)‖ / (1 / 4 + t ^ 2)
      = 2 * Real.pi * Real.log ‖riemannZeta₁ ((1 / 2 + c / 2 : ℝ) : ℂ)‖ :=
  integral_R_line_of_RH hc

-- Positive controls: the true statements, retyped, are accepted.
example {a : ℝ} (ha : 0 < a) : RiemannHypothesis ↔
    a / Real.pi * ∫ t : ℝ, Real.log ‖riemannZeta (1 / 2 + (t : ℂ) * I)‖ / (a ^ 2 + t ^ 2)
      = Real.log ‖riemannZeta ((a : ℂ) + 1 / 2) * ((a : ℂ) - 1 / 2) / ((a : ℂ) + 1 / 2)‖ :=
  riemannHypothesis_iff_sbm ha
example {a : ℝ} (ha : 0 < a) : RiemannHypothesis ↔
    a / Real.pi * ∫ t : ℝ,
        Real.log ‖riemannZeta (1 / 2 + (t : ℂ) * I) * (-1 / 2 + (t : ℂ) * I)‖ / (a ^ 2 + t ^ 2)
      = Real.log ‖riemannZeta ((a : ℂ) + 1 / 2) * ((a : ℂ) - 1 / 2)‖ :=
  riemannHypothesis_iff_sbm_mul ha
example {c : ℝ} (hc : 0 < c) :
    Real.circleAverage (fun w => Real.log ‖A c 0 (toS w) - 1‖) 0 1 = Real.log ((1 + c) / 2) :=
  circleAverage_log_norm_A_sub_one hc
example {a : ℝ} (ha : 0 < a) :
    Integrable (fun t : ℝ => Real.log ‖riemannZeta (1 / 2 + (t : ℂ) * I)‖ / (a ^ 2 + t ^ 2)) :=
  integrable_sbm ha
-- Independent cross-check: at a = 1/2, Theorem 2 gives back the Balazard–Saias–Yor criterion as it was proved
-- separately in BSYIff.lean (both sides are statements about the same integral).
example : (RiemannHypothesis ↔
    ∫ t : ℝ, Real.log ‖riemannZeta (1 / 2 + (t : ℂ) * I)‖ / (1 / 4 + t ^ 2) = 0) := by
  have h := riemannHypothesis_iff_sbm (a := 1 / 2) (by norm_num)
  norm_num at h
  exact h
-- and, consistently, the separately proved BSY criterion agrees with it
example : (RiemannHypothesis ↔
    ∫ t : ℝ, Real.log ‖riemannZeta (1 / 2 + (t : ℂ) * I)‖ / (1 / 4 + t ^ 2) = 0) :=
  riemannHypothesis_iff_bsy
