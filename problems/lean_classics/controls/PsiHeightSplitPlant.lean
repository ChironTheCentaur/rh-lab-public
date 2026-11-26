import LeanClassics.PsiHeightSplit
open LeanClassics.VonKochQ LeanClassics.PsiHeightSplit Zeta23 LeanClassics.SBMGen
-- Planted control for LeanClassics.PsiHeightSplit: errors expected at exactly lines 9 and 15.
-- P1: dropping the high-zero term; P2: the growth exponent (b - 1/2) lowered to (b - 1). Neither follows.
theorem p1 {b T a η : ℝ} (hb : ZeroFreeRight b) (hT : RHUpToC T) (hT0 : 0 ≤ T) (hη : 0 < η) (ha : 0 ≤ a) :
    ‖∑' ρ : zetaZeroConfig.carrier, (zeroMult (ρ : ℂ) : ℂ) * paperFT (k a η) (gammaOf ρ)‖ ≤
      (∫ u, ‖deriv (k a η) u‖) * ∑' ρ : zetaZeroConfig.carrier, lowTerm T ρ := by
  have := zero_sum_split hb hT hT0 hη ha
  linarith
theorem p2 {b T a η : ℝ} (hb : ZeroFreeRight b) (hT : RHUpToC T) (hT0 : 0 ≤ T) (hη : 0 < η) (ha : 0 ≤ a) :
    ‖∑' ρ : zetaZeroConfig.carrier, (zeroMult (ρ : ℂ) : ℂ) * paperFT (k a η) (gammaOf ρ)‖ ≤
      (∫ u, ‖deriv (k a η) u‖) * ∑' ρ : zetaZeroConfig.carrier, lowTerm T ρ
        + Real.exp ((b - 1) * (a + η)) * (∫ u, ‖deriv (deriv (k a η)) u‖) * ∑' ρ : zetaZeroConfig.carrier, highTerm T ρ := by
  have := zero_sum_split hb hT hT0 hη ha
  linarith
-- Control (must be accepted): the proved bound plus 1.
theorem ok1 {b T a η : ℝ} (hb : ZeroFreeRight b) (hT : RHUpToC T) (hT0 : 0 ≤ T) (hη : 0 < η) (ha : 0 ≤ a) :
    ‖∑' ρ : zetaZeroConfig.carrier, (zeroMult (ρ : ℂ) : ℂ) * paperFT (k a η) (gammaOf ρ)‖ ≤
      (∫ u, ‖deriv (k a η) u‖) * ∑' ρ : zetaZeroConfig.carrier, lowTerm T ρ
        + Real.exp ((b - 1 / 2) * (a + η)) * (∫ u, ‖deriv (deriv (k a η)) u‖) * ∑' ρ : zetaZeroConfig.carrier, highTerm T ρ + 1 := by
  have := zero_sum_split hb hT hT0 hη ha
  linarith
