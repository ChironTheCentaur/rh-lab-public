import LeanClassics.DensityRH
-- Control for DensityRH: every line marked FAIL must fail (pinned in controls/plant_density_rh.sh); the positive
-- controls after them must not. Each is a near miss.
open Filter Asymptotics LeanClassics.Density

-- 1. N(σ; T₁, T₂) = 0 claimed at σ = 1/2 (the line itself)
example (hRH : RiemannHypothesis) (T₁ T₂ : ℝ) : Nsigma (1 / 2) T₁ T₂ = 0 := Nsigma_eq_zero_of_riemannHypothesis hRH (by norm_num) T₁ T₂ -- FAIL
-- 2. N(σ; T₁, T₂) = 0 claimed without RH
example {σ : ℝ} (hσ : 1 / 2 < σ) (T₁ T₂ : ℝ) : Nsigma σ T₁ T₂ = 0 := Nsigma_eq_zero_of_riemannHypothesis hσ T₁ T₂ -- FAIL
-- 3. the density bound with ε = 0
example (hRH : RiemannHypothesis) {σ : ℝ} (hσ : 1 / 2 ≤ σ) : (fun T : ℝ => (Nsigma σ 0 T : ℝ)) =O[atTop] fun T : ℝ => T ^ (2 * (1 - σ)) := densityHypothesis_of_riemannHypothesis hRH hσ (by norm_num) -- FAIL
-- 4. the density bound claimed below the line (σ = 1/4, exponent 3/2 + ε)
example (hRH : RiemannHypothesis) {ε : ℝ} (hε : 0 < ε) : (fun T : ℝ => (Nsigma (1 / 4) 0 T : ℝ)) =O[atTop] fun T : ℝ => T ^ (2 * (1 - 1 / 4) + ε) := densityHypothesis_of_riemannHypothesis hRH (by norm_num) hε -- FAIL
-- 5. N(0,T) = O(T) (false: N(0,T) ~ (T/2π) log T)
example : (fun T : ℝ => (Zeta23.Ncount 0 T : ℝ)) =O[atTop] fun T : ℝ => T ^ (1 + 0 : ℝ) := Ncount_isBigO_rpow (by norm_num) -- FAIL
-- 6. Re ρ = 1/2 claimed for every zero, trivial ones included
example (hRH : RiemannHypothesis) {ρ : ℂ} (hρ : riemannZeta ρ = 0) : ρ.re = 1 / 2 := re_eq_half_of_isNontrivialZero hRH hρ -- FAIL

-- Positive controls: the true statements, retyped
example (hRH : RiemannHypothesis) (T : ℝ) : Nsigma (3 / 4) 0 T = 0 := Nsigma_eq_zero_of_riemannHypothesis hRH (by norm_num) 0 T
example (hRH : RiemannHypothesis) : (fun T : ℝ => (Nsigma (3 / 4) 0 T : ℝ)) =O[atTop] fun T : ℝ => T ^ (2 * (1 - 3 / 4) + 1 / 100 : ℝ) := densityHypothesis_of_riemannHypothesis hRH (by norm_num) (by norm_num)
example (hRH : RiemannHypothesis) (T₁ T₂ : ℝ) : Nsigma (1 / 2) T₁ T₂ = Zeta23.Ncount T₁ T₂ := Nsigma_half_eq_Ncount_of_riemannHypothesis hRH T₁ T₂
