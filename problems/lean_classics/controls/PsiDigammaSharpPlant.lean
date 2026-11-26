import LeanClassics.PsiDigammaSharp
open LeanClassics.PsiDigammaSharp
-- planted: the sharp constant 19/4 cannot be swapped for 47/10, nor the sum bound shaved below the true sum.
-- ok1: the sharp bound implies the repository's 13 log(2+|r|) bound.
example (r : ℝ) : |Zeta23.EF.gammaBracket r| ≤ 13 * Real.log (2 + |r|) :=
  (gammaBracket_le_sharp r).trans (sharp_le_Cd r)
-- PLANT (error expected, line 8): a smaller constant is not what was proved.
example (r : ℝ) : |Zeta23.EF.gammaBracket r| ≤ 1 * Real.log (2 + |r|) + 47 / 10 := gammaBracket_le_sharp r
-- PLANT (error expected, line 10): the reciprocal sum is 6.98446174..., so 6.98446 is false.
example : (∑ k ∈ Finset.range 16, (1 : ℝ) / ((k : ℝ) + 1 / 4)) ≤ 698446 / 100000 := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
-- ok2: its negation is accepted (the bound in sum_inv_le is within 1e-5 of the truth).
example : ¬ (∑ k ∈ Finset.range 16, (1 : ℝ) / ((k : ℝ) + 1 / 4)) ≤ 698446 / 100000 := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
