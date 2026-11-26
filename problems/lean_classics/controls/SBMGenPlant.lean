import LeanClassics.SBMGen
-- Control for SBMGenBase.lean / SBMGenDisc.lean / SBMGen.lean: the near misses numbered 1-9 below MUST each
-- fail (at the line of their proof term, listed in controls/plant_sbm_gen.sh); the positive controls after
-- them MUST NOT.
open Complex MeasureTheory LeanClassics.BSY LeanClassics.SBM LeanClassics.SBMGen

-- 1. Theorem 3 claimed on a line left of 1/2 (b = 1/4 is not covered)
example {a : ℝ} (ha : 0 < a) : ZeroFreeRight (1 / 4) ↔
    a / Real.pi * ∫ t : ℝ,
        Real.log ‖riemannZeta (((1 / 4 : ℝ) : ℂ) + (t : ℂ) * I) * (((1 / 4 : ℝ) : ℂ) - 1 + (t : ℂ) * I)‖
          / (a ^ 2 + t ^ 2)
      = Real.log ‖riemannZeta ((a : ℂ) + ((1 / 4 : ℝ) : ℂ)) * ((a : ℂ) + ((1 / 4 : ℝ) : ℂ) - 1)‖ :=
  zeroFreeRight_iff_sbm_mul ha (by norm_num) (by norm_num)
-- 2. Theorem 2 without the hypothesis a + b ≠ 1 (false in Lean at a + b = 1, where log 0 = 0)
example {a b : ℝ} (ha : 0 < a) (hb : 1 / 2 ≤ b) (hb1 : b < 1) : ZeroFreeRight b ↔
    a / Real.pi * ∫ t : ℝ, Real.log ‖riemannZeta ((b : ℂ) + (t : ℂ) * I)‖ / (a ^ 2 + t ^ 2)
      = Real.log ‖riemannZeta ((a : ℂ) + b) * ((a : ℂ) + b - 1) / ((a : ℂ) - b + 1)‖ :=
  zeroFreeRight_iff_sbm ha hb hb1
-- 3. Theorem 2 dividing by a + b + 1 in place of a − b + 1
example {a b : ℝ} (ha : 0 < a) (hb : 1 / 2 ≤ b) (hb1 : b < 1) (hab : a + b ≠ 1) : ZeroFreeRight b ↔
    a / Real.pi * ∫ t : ℝ, Real.log ‖riemannZeta ((b : ℂ) + (t : ℂ) * I)‖ / (a ^ 2 + t ^ 2)
      = Real.log ‖riemannZeta ((a : ℂ) + b) * ((a : ℂ) + b - 1) / ((a : ℂ) + b + 1)‖ :=
  zeroFreeRight_iff_sbm ha hb hb1 hab
-- 4. Theorem 3 with the factor a/(2π) in place of a/π
example {a b : ℝ} (ha : 0 < a) (hb : 1 / 2 ≤ b) (hb1 : b < 1) : ZeroFreeRight b ↔
    a / (2 * Real.pi) * ∫ t : ℝ,
        Real.log ‖riemannZeta ((b : ℂ) + (t : ℂ) * I) * ((b : ℂ) - 1 + (t : ℂ) * I)‖ / (a ^ 2 + t ^ 2)
      = Real.log ‖riemannZeta ((a : ℂ) + b) * ((a : ℂ) + b - 1)‖ :=
  zeroFreeRight_iff_sbm_mul ha hb hb1
-- 5. Theorem 4 claimed at α = 1/2 (the line Re s = 1 is not covered)
example {α : ℝ} (hα0 : 0 ≤ α) (hα : α ≤ 1 / 2) : ZeroFreeRight (1 / 2 + α) ↔
    ∫ t : ℝ, Real.log ‖riemannZeta (1 / 2 + (α : ℂ) + (t : ℂ) * I)
        * (-1 / 2 + (α : ℂ) + (t : ℂ) * I)‖ / ((1 / 2 - α) ^ 2 + t ^ 2) = 0 :=
  zeroFreeRight_iff_sbm_four hα0 hα
-- 6. Theorem 3 with the factor (a + b − 1) dropped from the right side
example {a b : ℝ} (ha : 0 < a) (hb : 1 / 2 ≤ b) (hb1 : b < 1) : ZeroFreeRight b ↔
    a / Real.pi * ∫ t : ℝ,
        Real.log ‖riemannZeta ((b : ℂ) + (t : ℂ) * I) * ((b : ℂ) - 1 + (t : ℂ) * I)‖ / (a ^ 2 + t ^ 2)
      = Real.log ‖riemannZeta ((a : ℂ) + b)‖ :=
  zeroFreeRight_iff_sbm_mul ha hb hb1
-- 7. "No zeros right of 3/4" passed off as RH
example : RiemannHypothesis ↔ ZeroFreeRight (3 / 4) :=
  riemannHypothesis_iff_zeroFreeRight_half
-- 8. The line identity on Re s = b claimed without the zero-free hypothesis
example {b c : ℝ} (hb : 1 / 2 ≤ b) (hb1 : b < 1) (hc : 0 < c) :
    ∫ t : ℝ, Real.log ‖riemannZeta₁ ((b : ℂ) + ((c * t : ℝ) : ℂ) * I)‖ / (1 / 4 + t ^ 2)
      = 2 * Real.pi * Real.log ‖riemannZeta₁ ((b + c / 2 : ℝ) : ℂ)‖ :=
  LeanClassics.SBMGen.integral_R_line hb hb1 hc
-- 9. A zero right of b lowering the line integral instead of raising it
example {b c : ℝ} (hb : 1 / 2 ≤ b) (hc : 0 < c) {ρ : ℂ} (hz : riemannZeta ρ = 0) (hρ : b < ρ.re) :
    ∫ t : ℝ, Real.log ‖riemannZeta₁ ((b : ℂ) + ((c * t : ℝ) : ℂ) * I)‖ / (1 / 4 + t ^ 2)
      < 2 * Real.pi * Real.log ‖riemannZeta₁ ((b + c / 2 : ℝ) : ℂ)‖ :=
  LeanClassics.SBMGen.lt_integral_R_line hb hc hz hρ

-- Positive controls: the true statements, retyped, are accepted.
example {a b : ℝ} (ha : 0 < a) (hb : 1 / 2 ≤ b) (hb1 : b < 1) (hab : a + b ≠ 1) : ZeroFreeRight b ↔
    a / Real.pi * ∫ t : ℝ, Real.log ‖riemannZeta ((b : ℂ) + (t : ℂ) * I)‖ / (a ^ 2 + t ^ 2)
      = Real.log ‖riemannZeta ((a : ℂ) + b) * ((a : ℂ) + b - 1) / ((a : ℂ) - b + 1)‖ :=
  zeroFreeRight_iff_sbm ha hb hb1 hab
example {a b : ℝ} (ha : 0 < a) (hb : 1 / 2 ≤ b) (hb1 : b < 1) : ZeroFreeRight b ↔
    a / Real.pi * ∫ t : ℝ,
        Real.log ‖riemannZeta ((b : ℂ) + (t : ℂ) * I) * ((b : ℂ) - 1 + (t : ℂ) * I)‖ / (a ^ 2 + t ^ 2)
      = Real.log ‖riemannZeta ((a : ℂ) + b) * ((a : ℂ) + b - 1)‖ :=
  zeroFreeRight_iff_sbm_mul ha hb hb1
example {α : ℝ} (hα0 : 0 ≤ α) (hα : α < 1 / 2) : ZeroFreeRight (1 / 2 + α) ↔
    ∫ t : ℝ, Real.log ‖riemannZeta (1 / 2 + (α : ℂ) + (t : ℂ) * I)
        * (-1 / 2 + (α : ℂ) + (t : ℂ) * I)‖ / ((1 / 2 - α) ^ 2 + t ^ 2) = 0 :=
  zeroFreeRight_iff_sbm_four hα0 hα
example {b c : ℝ} (hH : ZeroFreeRight b) (hb : 1 / 2 ≤ b) (hb1 : b < 1) (hc : 0 < c) :
    ∫ t : ℝ, Real.log ‖riemannZeta₁ ((b : ℂ) + ((c * t : ℝ) : ℂ) * I)‖ / (1 / 4 + t ^ 2)
      = 2 * Real.pi * Real.log ‖riemannZeta₁ ((b + c / 2 : ℝ) : ℂ)‖ :=
  LeanClassics.SBMGen.integral_R_line hH hb hb1 hc
-- Independent checks: ZeroFreeRight 1 holds by Mathlib's zero-free half-plane (not by this file), and
-- ZeroFreeRight (1/2) is literally RH by unfolding both definitions.
example : ZeroFreeRight 1 := fun s hs => by
  by_contra h
  exact riemannZeta_ne_zero_of_one_lt_re (not_le.mp h) hs
-- At b = 1/2 the general Theorem 3 gives back `LeanClassics.SBM`'s statement verbatim (b = 1/2 sub-case).
example {a : ℝ} (ha : 0 < a) : RiemannHypothesis ↔
    a / Real.pi * ∫ t : ℝ,
        Real.log ‖riemannZeta (1 / 2 + (t : ℂ) * I) * (-1 / 2 + (t : ℂ) * I)‖ / (a ^ 2 + t ^ 2)
      = Real.log ‖riemannZeta ((a : ℂ) + 1 / 2) * ((a : ℂ) - 1 / 2)‖ := by
  have h := riemannHypothesis_iff_sbm_mul_b ha
  have e1 : ∀ t : ℝ, (((1 / 2 : ℝ)) : ℂ) - 1 + (t : ℂ) * I = -1 / 2 + (t : ℂ) * I := by
    intro t; push_cast; ring
  have e2 : (a : ℂ) + ((1 / 2 : ℝ) : ℂ) - 1 = (a : ℂ) - 1 / 2 := by push_cast; ring
  simp only [e1, e2] at h
  push_cast at h
  exact h
