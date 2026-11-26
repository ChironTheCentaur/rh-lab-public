import LeanClassics.LittlewoodBigO
-- Control for LittlewoodBigO: every line marked FAIL must fail (pinned in controls/plant_littlewood_bigo.sh);
-- the positive controls after them must not.
open Filter Asymptotics LeanClassics.LittlewoodBigO

-- 1. conclusion flipped: the bound does not refute RH
example (h : (fun x : ℝ => Chebyshev.psi x - x) =O[atTop] fun x : ℝ => √x * lll x) : ¬RiemannHypothesis := riemannHypothesis_of_psi_isBigO_rate h -- FAIL
-- 2. the open RH case claimed: ¬isBigO unconditionally
example : ¬(fun x : ℝ => Chebyshev.psi x - x) =O[atTop] fun x : ℝ => √x * lll x := not_psi_isBigO_rate_of_not_RH -- FAIL
-- 3. rate x (not O(x^{1/2+ε})) in place of √x lllx
example (h : (fun x : ℝ => Chebyshev.psi x - x) =O[atTop] fun x : ℝ => x) : RiemannHypothesis := riemannHypothesis_of_psi_isBigO_rate h -- FAIL
-- 4. glue with δ = 0 (exponent 1: Littlewood's own rate gives nothing)
example {E : ℝ → ℝ} {c : ℝ} (hc : 0 < c) (hfr : ∃ᶠ x : ℝ in atTop, c * √x * lll x ^ ((1 : ℝ) + 0) < |E x|) : ¬E =O[atTop] fun x : ℝ => √x * lll x := not_isBigO_rate_of_frequently hc (le_refl (0 : ℝ)) hfr -- FAIL
-- 5. θ result used for ψ
example (h : (fun x : ℝ => Chebyshev.psi x - x) =O[atTop] fun x : ℝ => √x * lll x) : RiemannHypothesis := riemannHypothesis_of_theta_isBigO_rate h -- FAIL

-- Positive controls: the true statements, retyped
example (h : (fun x : ℝ => Chebyshev.psi x - x) =O[atTop] fun x : ℝ => √x * lll x) : RiemannHypothesis := riemannHypothesis_of_psi_isBigO_rate h
example (h : (fun x : ℝ => Chebyshev.theta x - x) =O[atTop] fun x : ℝ => √x * lll x) : RiemannHypothesis := riemannHypothesis_of_theta_isBigO_rate h
example (hRH : ¬RiemannHypothesis) : ¬(fun x : ℝ => Chebyshev.psi x - x) =O[atTop] fun x : ℝ => √x * lll x := not_psi_isBigO_rate_of_not_RH hRH
example {c : ℝ} (hc : 0 < c) (hfr : ∃ᶠ x : ℝ in atTop, c * √x * lll x ^ ((1 : ℝ) + 1) < Chebyshev.psi x - x) : ¬(fun x : ℝ => Chebyshev.psi x - x) =O[atTop] fun x : ℝ => √x * lll x := not_psi_isBigO_rate_of_frequently hc one_pos hfr
example {ε : ℝ} (hε : 0 < ε) : (fun x : ℝ => √x * lll x) =O[atTop] fun x : ℝ => x ^ ((1 : ℝ) / 2 + ε) := rate_isBigO_rpow hε
