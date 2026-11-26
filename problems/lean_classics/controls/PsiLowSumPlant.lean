import LeanClassics.RHUpToTable
open LeanClassics.PsiLowSum LeanClassics.RHUpToTable LeanClassics.PsiHeightSplit Zeta23
-- Planted control for PsiLowSum + RHUpToTable: errors expected at exactly lines 8, 12 and 15.
-- P1: the conjugation factor 2 dropped; P2: RH to height 100 claimed to give RH to 200;
-- P3: the table sum claimed below 4.646 (it is 4.64669..., so the kernel decision must refuse).
theorem p1 (h : CertLowTable) : ∑' ρ : zetaZeroConfig.carrier, lowTerm 12800 ρ ≤ (S0 : ℝ) := by
  have := lowSum_le h
  linarith
theorem p2 (h : RHUpTo 100) : RHUpToC 200 := by
  have := rhUpToC_of h
  intro ρ hρ
  exact this ρ hρ
set_option maxRecDepth 100000 in
theorem p3 : (∑ i ∈ Finset.range nTab, ((cTab.getD i 0 : ℚ) / (tTab.getD i 0 : ℚ))) ≤ 4646 / 1000 := by
  decide +kernel
-- Controls (must be accepted): the proved bound plus 1; the conjugation bridge at the same height.
theorem ok1 (h : CertLowTable) : ∑' ρ : zetaZeroConfig.carrier, lowTerm 12800 ρ ≤ 2 * (S0 : ℝ) + 1 := by
  have := lowSum_le h
  linarith
theorem ok2 (h : RHUpTo 12800) : RHUpToC 12800 := rhUpToC_of h
-- ok3: the kernel proves the NEGATION of P3, so P3's refusal is the decision saying false (a false Rat `≤` is
-- reported as "failed to reduce"; the negation reducing to true is the discriminating evidence).
set_option maxRecDepth 100000 in
theorem ok3 : ¬ (∑ i ∈ Finset.range nTab, ((cTab.getD i 0 : ℚ) / (tTab.getD i 0 : ℚ))) ≤ 4646 / 1000 := by
  decide +kernel
