import LeanClassics.PsiSharpConst
open LeanClassics.PsiSharpConst LeanClassics.PsiExplicit LeanClassics.RampExplicit LeanClassics.QuasiRH LeanClassics.SBMGen
-- Control for PsiSharpConst: every example before "Positive controls" MUST fail
-- (lines pinned in controls/plant_psi_sharp_const.sh); the positive controls after it MUST NOT.
-- 1. the named constant one smaller
example : Cpsi2 = 173098598403 := by norm_num [Cpsi2, Kg, Cd, K₀s, rampC]
-- 2. half the constant
example {b : ℝ} (hb : ZeroFreeRight b) (hb1 : b ≤ 1) (hlow : NoLowZeros) : ∀ x : ℝ, 16 ≤ x →
    |Chebyshev.psi x - x| ≤ 86549299202 * (x ^ b * Real.log x ^ 2) := by
  rw [show (86549299202 : ℝ) = Cpsi2 / 2 by norm_num [Cpsi2_eq]]; exact psi_explicit_sharp hb hb1 hlow
-- 3. no low-zero hypothesis
example {b : ℝ} (hb : ZeroFreeRight b) (hb1 : b ≤ 1) : ∀ x : ℝ, 16 ≤ x →
    |Chebyshev.psi x - x| ≤ Cpsi2 * (x ^ b * Real.log x ^ 2) := psi_explicit_sharp hb hb1
-- 4. low-zero hypothesis weakened to height 11
example {b : ℝ} (hb : ZeroFreeRight b) (hb1 : b ≤ 1)
    (hlow : ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → 0 < ρ.im → 11 < ρ.im) : ∀ x : ℝ, 16 ≤ x →
    |Chebyshev.psi x - x| ≤ Cpsi2 * (x ^ b * Real.log x ^ 2) := psi_explicit_sharp hb hb1 hlow
-- 5. zero-sum constant 285 in place of 286
example (hlow : NoLowZeros) {θ : ℝ} (h0 : 0 < θ) (h1 : θ ≤ 1) :
    ∑' ρ : Zeta23.zetaZeroConfig.carrier, (Zeta23.zeroMult (ρ : ℂ) : ℝ) / |(ρ : ℂ).im| ^ (1 + θ)
      ≤ 285 / θ ^ 2 := by
  have := carrier_le_sharp hlow h0 h1; rw [K₀s] at this; linarith
-- 6. dyadic sum 1/θ² in place of 143/θ² (false: the j = 0 term alone exceeds 52 at θ = 1)
example {θ : ℝ} (h0 : 0 < θ) (h1 : θ ≤ 1) (n : ℕ) :
    ∑ j ∈ Finset.range n, (Zeta23.ell1 (Tj j) / (2 * Real.pi) * (((2 : ℝ) ^ θ)⁻¹) ^ j
      + (220 * Real.log (Tj j) + 110 * Real.log 2 + 2) / Tj j) ≤ 1 / θ ^ 2 := by
  have := sum_dyadic_le h0 h1 n; linarith
-- 7. window count error 219 log T in place of 220 log T
example (j : ℕ) : (Zeta23.Ncount (Tj j) (Tj (j + 1)) : ℝ) ≤ Tj j * Zeta23.ell1 (Tj j) / (2 * Real.pi)
      + (219 * Real.log (Tj j) + 110 * Real.log 2 + 2) := by
  have := count_window j; linarith

-- Positive controls: the true statements, retyped with the numeral, are accepted.
example : Cpsi2 = 173098598404 := by norm_num [Cpsi2, Kg, Cd, K₀s, rampC]
example (H : LiuHalfPlane) (hlow : NoLowZeros) : ∀ x : ℝ, 16 ≤ x →
    |Chebyshev.psi x - x| ≤ 173098598404 * (x ^ (874957019420098947 / 10 ^ 18 : ℝ) * Real.log x ^ 2) := by
  rw [← Cpsi2_eq]; exact psi_explicit_sharp_liu H hlow
example (hlow : NoLowZeros) {θ : ℝ} (h0 : 0 < θ) (h1 : θ ≤ 1) :
    ∑' ρ : Zeta23.zetaZeroConfig.carrier, (Zeta23.zeroMult (ρ : ℂ) : ℝ) / |(ρ : ℂ).im| ^ (1 + θ)
      ≤ 286 / θ ^ 2 := by
  have := carrier_le_sharp hlow h0 h1; rw [K₀s] at this; exact this
example (j : ℕ) : (Zeta23.Ncount (Tj j) (Tj (j + 1)) : ℝ) ≤ Tj j * Zeta23.ell1 (Tj j) / (2 * Real.pi)
      + (220 * Real.log (Tj j) + 110 * Real.log 2 + 2) := count_window j
