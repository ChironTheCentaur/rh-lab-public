import LeanClassics.MontgomeryEF
-- Control for MontgomeryEF: every example before "Positive controls" MUST fail
-- (lines pinned in controls/plant_montgomery_ef.sh); the positive controls after it MUST NOT.
open Complex LeanClassics.MontgomeryEF Zeta23 Zeta23.XiPrime Zeta23.XiPrime.ZeroFree
open scoped ArithmeticFunction

-- 1. L = a allowed (the mirror term and k(0) need L > a)
example {g : ℝ → ℂ} {a L : ℝ} (hg : ContDiff ℝ 2 g) (ha : 0 ≤ a) (hs : ∀ v, g v ≠ 0 → |v| ≤ a) (hL : a ≤ L) (t : ℝ) :
    ‖(∑' ρ : zetaZeroConfig.carrier, (zeroMult (ρ : ℂ) : ℂ) * (cexp (I * (gammaOf ρ - t) * L) * paperFT g (gammaOf ρ - t)))
      + ∑' n : ℕ, ((ArithmeticFunction.vonMangoldt n / Real.sqrt n : ℝ) : ℂ) * (g (Real.log n - L) * cexp (-(I * t * Real.log n)))‖
      ≤ Ng g * (KG + 2 * Real.exp a * (Real.exp (L / 2) + Real.exp (-(L / 2))) / (1 + t ^ 2)) :=
  montgomery_explicit hg ha hs hL t
-- 2. the Γ-term constant KG dropped
example {g : ℝ → ℂ} {a L : ℝ} (hg : ContDiff ℝ 2 g) (ha : 0 ≤ a) (hs : ∀ v, g v ≠ 0 → |v| ≤ a) (hL : a < L) (t : ℝ) :
    ‖(∑' ρ : zetaZeroConfig.carrier, (zeroMult (ρ : ℂ) : ℂ) * (cexp (I * (gammaOf ρ - t) * L) * paperFT g (gammaOf ρ - t)))
      + ∑' n : ℕ, ((ArithmeticFunction.vonMangoldt n / Real.sqrt n : ℝ) : ℂ) * (g (Real.log n - L) * cexp (-(I * t * Real.log n)))‖
      ≤ Ng g * (2 * Real.exp a * (Real.exp (L / 2) + Real.exp (-(L / 2))) / (1 + t ^ 2)) :=
  montgomery_explicit hg ha hs hL t
-- 3. the prime twist n^{+it} instead of n^{−it}
example {g : ℝ → ℂ} {a L : ℝ} (hg : ContDiff ℝ 2 g) (ha : 0 ≤ a) (hs : ∀ v, g v ≠ 0 → |v| ≤ a) (hL : a < L) (t : ℝ) :
    ‖(∑' ρ : zetaZeroConfig.carrier, (zeroMult (ρ : ℂ) : ℂ) * (cexp (I * (gammaOf ρ - t) * L) * paperFT g (gammaOf ρ - t)))
      + ∑' n : ℕ, ((ArithmeticFunction.vonMangoldt n / Real.sqrt n : ℝ) : ℂ) * (g (Real.log n - L) * cexp (I * t * Real.log n))‖
      ≤ Ng g * (KG + 2 * Real.exp a * (Real.exp (L / 2) + Real.exp (-(L / 2))) / (1 + t ^ 2)) :=
  montgomery_explicit hg ha hs hL t
-- 4. the pole term e^{L/4} instead of e^{L/2}
example {g : ℝ → ℂ} {a L : ℝ} (hg : ContDiff ℝ 2 g) (ha : 0 ≤ a) (hs : ∀ v, g v ≠ 0 → |v| ≤ a) (hL : a < L) (t : ℝ) :
    ‖(∑' ρ : zetaZeroConfig.carrier, (zeroMult (ρ : ℂ) : ℂ) * (cexp (I * (gammaOf ρ - t) * L) * paperFT g (gammaOf ρ - t)))
      + ∑' n : ℕ, ((ArithmeticFunction.vonMangoldt n / Real.sqrt n : ℝ) : ℂ) * (g (Real.log n - L) * cexp (-(I * t * Real.log n)))‖
      ≤ Ng g * (KG + 2 * Real.exp a * (Real.exp (L / 4) + Real.exp (-(L / 2))) / (1 + t ^ 2)) :=
  montgomery_explicit hg ha hs hL t
-- 5. the RH form without RH
example {g : ℝ → ℂ} {a L : ℝ} (hg : ContDiff ℝ 2 g) (ha : 0 ≤ a) (hs : ∀ v, g v ≠ 0 → |v| ≤ a) (hL : a < L) (t : ℝ) :
    ‖(∑' ρ : zetaZeroConfig.carrier, (zeroMult (ρ : ℂ) : ℂ) *
        (cexp (I * (((ρ : ℂ).im - t : ℝ) : ℂ) * L) * paperFT g (((ρ : ℂ).im - t : ℝ) : ℂ)))
      + ∑' n : ℕ, ((ArithmeticFunction.vonMangoldt n / Real.sqrt n : ℝ) : ℂ) * (g (Real.log n - L) * cexp (-(I * t * Real.log n)))‖
      ≤ Ng g * (KG + 2 * Real.exp a * (Real.exp (L / 2) + Real.exp (-(L / 2))) / (1 + t ^ 2)) :=
  montgomery_explicit_rh hg ha hs hL t
-- 6. the Γ-bracket within 1 of log(2 + |r|)
example (r : ℝ) : |Zeta23.EF.gammaBracket r - Real.log (2 + |r|)| ≤ 1 := abs_gammaBracket_sub_log_le r

-- Positive controls: the true statements, retyped, are accepted.
example {g : ℝ → ℂ} {a L : ℝ} (hg : ContDiff ℝ 2 g) (ha : 0 ≤ a) (hs : ∀ v, g v ≠ 0 → |v| ≤ a) (hL : a < L) (t : ℝ) :
    ‖(∑' ρ : zetaZeroConfig.carrier, (zeroMult (ρ : ℂ) : ℂ) * (cexp (I * (gammaOf ρ - t) * L) * paperFT g (gammaOf ρ - t)))
      + ∑' n : ℕ, ((ArithmeticFunction.vonMangoldt n / Real.sqrt n : ℝ) : ℂ) * (g (Real.log n - L) * cexp (-(I * t * Real.log n)))‖
      ≤ Ng g * (KG + 2 * Real.exp a * (Real.exp (L / 2) + Real.exp (-(L / 2))) / (1 + t ^ 2)) :=
  montgomery_explicit hg ha hs hL t
example (hRH : RiemannHypothesis) {g : ℝ → ℂ} {a L : ℝ} (hg : ContDiff ℝ 2 g) (ha : 0 ≤ a)
    (hs : ∀ v, g v ≠ 0 → |v| ≤ a) (hL : a < L) (t : ℝ) :
    ‖(∑' ρ : zetaZeroConfig.carrier, (zeroMult (ρ : ℂ) : ℂ) *
        (cexp (I * (((ρ : ℂ).im - t : ℝ) : ℂ) * L) * paperFT g (((ρ : ℂ).im - t : ℝ) : ℂ)))
      + ∑' n : ℕ, ((ArithmeticFunction.vonMangoldt n / Real.sqrt n : ℝ) : ℂ) * (g (Real.log n - L) * cexp (-(I * t * Real.log n)))‖
      ≤ Ng g * (KG + 2 * Real.exp a * (Real.exp (L / 2) + Real.exp (-(L / 2))) / (1 + t ^ 2)) :=
  montgomery_explicit_rh hRH hg ha hs hL t
example (r : ℝ) : |Zeta23.EF.gammaBracket r - Real.log (2 + |r|)| ≤ 12 := abs_gammaBracket_sub_log_le r
example : 0 ≤ KG := KG_nonneg
