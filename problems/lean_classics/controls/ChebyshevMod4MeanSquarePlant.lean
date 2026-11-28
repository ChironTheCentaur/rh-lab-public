import LeanClassics.ChebyshevMod4MeanSquare
open LeanClassics.ChebyshevMod4
-- Planted: lines 8, 10, 12, 14 are FALSE as stated and must fail; lines 16-30 are TRUE and must be accepted.
-- Line 8: the GRH hypothesis cannot be dropped; 10: the bound K X² cannot be sharpened to K X;
-- 12: the window constant cannot be negative; 14: the short-difference form needs δ ≤ 1.
-- Lines 16-30: the three statements of rung R2, each with the hypothesis GRHchi4.

example : ∃ K : ℝ, 0 ≤ K ∧ ∀ X : ℝ, 1 ≤ X → ∫ x in X..2 * X, psiChi4 x ^ 2 ≤ K * X ^ 2 := integral_sq_psiChi4_le

example (h : GRHchi4) : ∃ K : ℝ, 0 ≤ K ∧ ∀ X : ℝ, 1 ≤ X → ∫ x in X..2 * X, psiChi4 x ^ 2 ≤ K * X := integral_sq_psiChi4_le h

example (h : GRHchi4) : ∃ K : ℝ, K < 0 ∧ ∀ Y : ℝ, 8 ≤ Y → ∫ y in Y..2 * Y, Dchi y ^ 2 ≤ K * Y ^ 2 := integral_sq_Dchi_le h

example (h : GRHchi4) : ∃ K : ℝ, 0 ≤ K ∧ ∀ X δ : ℝ, 1 ≤ X → 0 < δ → ∫ x in X..2 * X, (psiChi4 (x + δ * x) - psiChi4 x) ^ 2 ≤ K * X ^ 2 := integral_sq_psiChi4_shift_sub_le h

example (h : GRHchi4) : ∃ K : ℝ, 0 ≤ K ∧ ∀ X : ℝ, 1 ≤ X → ∫ x in X..2 * X, psiChi4 x ^ 2 ≤ K * X ^ 2 := integral_sq_psiChi4_le h

example (h : GRHchi4) : ∃ K : ℝ, 0 ≤ K ∧ ∀ Y : ℝ, 8 ≤ Y → ∫ y in Y..2 * Y, Dchi y ^ 2 ≤ K * Y ^ 2 := integral_sq_Dchi_le h

example (h : GRHchi4) : ∃ K : ℝ, 0 ≤ K ∧ ∀ X δ : ℝ, 1 ≤ X → 0 < δ → δ ≤ 1 →
    ∫ x in X..2 * X, (psiChi4 (x + δ * x) - psiChi4 x) ^ 2 ≤ K * X ^ 2 := integral_sq_psiChi4_shift_sub_le h

example (x : ℝ) : psiChi4 x = ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, c4 n * ArithmeticFunction.vonMangoldt n := rfl

example (x : ℝ) : |psiChi4 x| ≤ Chebyshev.psi x := abs_psiChi4_le_psi x

example : GRHchi4 = ∀ s : ℂ, 0 < s.re → s.re < 1 → DirichletCharacter.LFunction chi4 s = 0 → s.re = 1 / 2 := rfl
