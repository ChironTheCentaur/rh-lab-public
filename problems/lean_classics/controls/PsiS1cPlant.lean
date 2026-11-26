import LeanClassics.PsiHighTailS
import LeanClassics.PsiLowSumS
open LeanClassics Zeta23 Zeta23.XiPrime Zeta23.XiPrime.ZeroFree LeanClassics.SBMGen LeanClassics.Abscissa
-- Planted control for S1c (PsiHighTailS, PsiLowSumS): errors expected at exactly lines 5 and 7 (conjugation factor 2 dropped).
theorem p1 {T : ℝ} (hT : 12 ≤ T) : ∑' ρ : zetaZeroConfig.carrier, PsiHeightSplitS.highTerm3 T ρ ≤ PsiHighTailS.tailB3 T := by have := PsiHighTailS.tsum_highTerm3_le hT; linarith
-- (blank line kept so P2 sits on line 7)
theorem p2 {I1 I2 I3 : ℝ} (h1 : 0 ≤ I1) (h2 : 0 ≤ I2) (h3 : 0 ≤ I3) {T : ℝ} (hT0 : 0 ≤ T) : ∑' ρ : zetaZeroConfig.carrier, PsiHeightSplitS.lowW I1 I2 I3 T ρ ≤ LeanClassics.RvM.W (PsiLowSumS.wz I1 I2 I3) 0 T := by have := PsiLowSumS.tsum_lowW_le h1 h2 h3 hT0; linarith
-- Controls (must be accepted): the true statements.
theorem ok1 {T : ℝ} (hT : 12 ≤ T) : ∑' ρ : zetaZeroConfig.carrier, PsiHeightSplitS.highTerm3 T ρ ≤ 2 * PsiHighTailS.tailB3 T := PsiHighTailS.tsum_highTerm3_le hT
theorem ok2 {I1 I2 I3 : ℝ} (h1 : 0 ≤ I1) (h2 : 0 ≤ I2) (h3 : 0 ≤ I3) {T : ℝ} (hT0 : 0 ≤ T) : ∑' ρ : zetaZeroConfig.carrier, PsiHeightSplitS.lowW I1 I2 I3 T ρ ≤ 2 * LeanClassics.RvM.W (PsiLowSumS.wz I1 I2 I3) 0 T := PsiLowSumS.tsum_lowW_le h1 h2 h3 hT0
