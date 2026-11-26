import LeanClassics.VolchkovRH
-- Control for the Volchkov modules: every example before "Positive controls" MUST fail (lines are pinned
-- in controls/plant_volchkov.sh); the positive controls after it MUST NOT. Each failing example is a near miss.
open Complex Real MeasureTheory LeanClassics.Volchkov

-- 1. The constant π(3 + γ)/32
example (hRH : RiemannHypothesis) : volchkovIntegral = π * (3 + Real.eulerMascheroniConstant) / 32 :=
  volchkovIntegral_of_riemannHypothesis hRH
-- 2. The kernel with (1 + 4t²)² in the denominator
example (t : ℝ) : volK t = (1 - 12 * t ^ 2) / (1 + 4 * t ^ 2) ^ 2 := rfl
-- 3. The line identity with π/8
example (hRH : RiemannHypothesis) {c : ℝ} (hc : 1 / 2 < c) :
    ∫ t : ℝ, volK t * Real.log ‖riemannZeta₁ ((c : ℂ) + t * I)‖
      = π / 8 * (deriv (logDeriv riemannZeta₁) (((c + 1 / 2 : ℝ) : ℂ))).re :=
  (integral_volK_log_norm_R hRH hc).2
-- 4. The elementary integral with the sign flipped
example {x : ℝ} (hx : x ≠ 0) (hd : 4 * x ^ 2 - 1 ≠ 0) :
    ∫ t : ℝ, volK t * Real.log ‖(x : ℂ) + t * I‖ = π / (4 * (2 * |x| + 1) ^ 2) :=
  integral_volK_log_norm hx hd
-- 5. The equality claimed without RH
example : volchkovIntegral = π * (3 - Real.eulerMascheroniConstant) / 32 :=
  volchkovIntegral_of_riemannHypothesis
-- 6. The integral is Volchkov's over σ > 0 instead of σ > 1/2
example : volchkovIntegral = ∫ t in Set.Ioi (0 : ℝ), ∫ σ in Set.Ioi (0 : ℝ),
    volK t * Real.log ‖riemannZeta ((σ : ℂ) + t * I)‖ := rfl

-- Positive controls: the true statements and definitions, retyped, are accepted.
example (hRH : RiemannHypothesis) : volchkovIntegral = π * (3 - Real.eulerMascheroniConstant) / 32 :=
  volchkovIntegral_of_riemannHypothesis hRH
example (t : ℝ) : volK t = (1 - 12 * t ^ 2) / (1 + 4 * t ^ 2) ^ 3 := rfl
example (hRH : RiemannHypothesis) {c : ℝ} (hc : 1 / 2 < c) :
    ∫ t : ℝ, volK t * Real.log ‖riemannZeta₁ ((c : ℂ) + t * I)‖
      = π / 16 * (deriv (logDeriv riemannZeta₁) (((c + 1 / 2 : ℝ) : ℂ))).re :=
  (integral_volK_log_norm_R hRH hc).2
example {x : ℝ} (hx : x ≠ 0) (hd : 4 * x ^ 2 - 1 ≠ 0) :
    ∫ t : ℝ, volK t * Real.log ‖(x : ℂ) + t * I‖ = -π / (4 * (2 * |x| + 1) ^ 2) :=
  integral_volK_log_norm hx hd
example : volchkovIntegral = ∫ t in Set.Ioi (0 : ℝ), ∫ σ in Set.Ioi (1 / 2 : ℝ),
    volK t * Real.log ‖riemannZeta ((σ : ℂ) + t * I)‖ := rfl
