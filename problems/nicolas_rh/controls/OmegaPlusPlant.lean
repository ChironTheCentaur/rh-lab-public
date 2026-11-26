import NicolasRH.Transfer
open Filter NicolasRH.OmegaPlus NicolasRH.Transfer Robin1984
-- PLANTED: each example below states a mutated claim and must FAIL; errors expected at lines {6, 9, 13, 17}.
-- 1. the prime-power tail bound with the exponent −1/2 replaced by −1
example : ∀ x : ℝ, 3 ≤ x → nicolasJ x - nicolasK x ≤ 8 * x ^ (-(1 : ℝ)) :=
  fun x hx => primePowerTail_le hx
-- 2. the bound `D ≤ −K + 4/x` lowered by 1
example (x : ℝ) (hx : 2 ≤ x) : mertensError x ≤ nicolasK x + 4 / x - 2 * nicolasK x - 1 :=
  by have := mertensError_le hx; linarith
-- 3. input (A) at the forbidden endpoint b = 1 − Re ρ
example {rho : ℂ} (h0 : riemannZeta rho = 0) (h : (1 / 2 : ℝ) < rho.re) :
    ∃ᶠ x in atTop, mertensError x ≤ -((1 / 2) * x ^ (-(1 - rho.re))) :=
  frequently_mertensError_le_of_zero h0 h (le_refl _) (by linarith)
-- 4. the ¬RH half with the power saving only as strong as a = (1 − Re ρ)/2
example {rho : ℂ} (h0 : riemannZeta rho = 0) (h : (1 / 2 : ℝ) < rho.re) {C : ℝ}
    (hθ : ∀ᶠ x : ℝ in atTop, |Chebyshev.theta x / x - 1| ≤ C * x ^ (-((1 - rho.re) / 2))) :
    ¬ NicolasRH.NicolasStatement := not_nicolasStatement_of_zero h0 h (le_refl _) hθ
