import LeanClassics.PsiExplicit
open LeanClassics.PsiExplicit LeanClassics.RampExplicit LeanClassics.QuasiRH LeanClassics.SBMGen
-- Control for PsiExplicit / RampExplicit: every example before "Positive controls" MUST fail
-- (lines pinned in controls/plant_psi_explicit.sh); the positive controls after it MUST NOT.
-- 1. the named constant one smaller
example : Cpsi = 6019743872817561603 := by norm_num [Cpsi, Kg, Cd, K₀e, A₀, rampC]
-- 2. half the constant
example {b : ℝ} (hb : ZeroFreeRight b) (hb1 : b ≤ 1) : ∀ x : ℝ, 16 ≤ x →
    |Chebyshev.psi x - x| ≤ 3009871936408780802 * (x ^ b * Real.log x ^ 2) := by
  rw [show (3009871936408780802 : ℝ) = Cpsi / 2 by norm_num [Cpsi_eq]]; exact psi_explicit hb hb1
-- 3. no zero-free hypothesis
example {b : ℝ} (hb1 : b ≤ 1) : ∀ x : ℝ, 16 ≤ x →
    |Chebyshev.psi x - x| ≤ Cpsi * (x ^ b * Real.log x ^ 2) := psi_explicit hb1
-- 4. Liu's exponent lowered to 0.87
example (H : LiuHalfPlane) : ∀ x : ℝ, 16 ≤ x →
    |Chebyshev.psi x - x| ≤ Cpsi * (x ^ (87 / 100 : ℝ) * Real.log x ^ 2) := psi_explicit_liu H
-- 5. ramp constant 900 in place of 960
example : ∀ u : ℝ, |deriv Real.smoothTransition u| ≤ 900 := by
  intro u; have := (ramp_bound_explicit.2 u).1; rw [rampC] at this; linarith
-- 6. digamma constant 12 in place of 13
example (r : ℝ) : |Zeta23.EF.gammaBracket r| ≤ 12 * Real.log (2 + |r|) := by
  have := gammaBracket_le r; rw [Cd] at this; linarith
-- 7. zero-sum constant 71·A₀ in place of 72·A₀
example {θ : ℝ} (h0 : 0 < θ) (h1 : θ ≤ 1) :
    ∑' ρ : Zeta23.zetaZeroConfig.carrier, (Zeta23.zeroMult (ρ : ℂ) : ℝ) / |(ρ : ℂ).im| ^ (1 + θ)
      ≤ 71 * 540000000 / θ ^ 2 := by
  have := carrier_le_explicit h0 h1; rw [K₀e, A₀] at this; linarith

-- Positive controls: the true statements, retyped with the numeral, are accepted.
example : Cpsi = 6019743872817561604 := by norm_num [Cpsi, Kg, Cd, K₀e, A₀, rampC]
example {b : ℝ} (hb : ZeroFreeRight b) (hb1 : b ≤ 1) : ∀ x : ℝ, 16 ≤ x →
    |Chebyshev.psi x - x| ≤ 6019743872817561604 * (x ^ b * Real.log x ^ 2) := by
  rw [← Cpsi_eq]; exact psi_explicit hb hb1
example (H : LiuHalfPlane) : ∀ x : ℝ, 16 ≤ x →
    |Chebyshev.psi x - x| ≤ 6019743872817561604 * (x ^ (874957019420098947 / 10 ^ 18 : ℝ) * Real.log x ^ 2) := by
  rw [← Cpsi_eq]; exact psi_explicit_liu H
example : ∀ u : ℝ, |deriv Real.smoothTransition u| ≤ 960 ∧ |deriv (deriv Real.smoothTransition) u| ≤ 960 :=
  ramp_bound_explicit.2
example (r : ℝ) : |Zeta23.EF.gammaBracket r| ≤ 13 * Real.log (2 + |r|) := gammaBracket_le r
