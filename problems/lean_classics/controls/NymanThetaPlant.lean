import LeanClassics.NymanTheta
-- Control for NymanTheta: every example before "Positive controls" MUST fail (lines pinned in
-- controls/plant_nyman_theta.sh); the positive controls after it MUST NOT.
open MeasureTheory Set Filter Topology LeanClassics.Abscissa LeanClassics.NymanTheta

-- 1. δ = 0 allowed
example {δ : ℝ} (hδ : 0 ≤ δ) : ∃ ρ : ℂ, riemannZeta ρ = 0 ∧ zeroAbscissa - δ < ρ.re ∧ ρ.re < 1 := exists_zero_re_gt_zeroAbscissa_sub hδ
-- 2. upper limit Re ρ < 1 replaced by Re ρ < Θ − δ/2
example {δ : ℝ} (hδ : 0 < δ) : ∃ ρ : ℂ, riemannZeta ρ = 0 ∧ zeroAbscissa - δ < ρ.re ∧ ρ.re < zeroAbscissa - δ / 2 := exists_zero_re_gt_zeroAbscissa_sub hδ
-- 3. σ = Θ allowed
example {σ : ℝ} (hΘσ : zeroAbscissa ≤ σ) (hσ1 : σ < 1) {η : ℝ} (hη : 0 < η) : ∃ κ : ℝ, 0 < κ ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ M : ℕ, 1 ≤ M → (∃ c : Fin M → ℂ, ∑ k : Fin M, c k * ((1 / ((k : ℝ) + 1) : ℝ) : ℂ) = 0 ∧ ∫ x in Ioc (0 : ℝ) 1, ‖1 - ∑ k : Fin M, c k * ((Int.fract ((1 / ((k : ℝ) + 1)) / x) : ℝ) : ℂ)‖ ^ 2 * x ^ (2 * σ - 1) ≤ C * (M : ℝ) ^ (-(2 * (σ - zeroAbscissa) - η))) ∧ (∀ c : Fin M → ℂ, ∑ k : Fin M, c k * ((1 / ((k : ℝ) + 1) : ℝ) : ℂ) = 0 → κ * (M : ℝ) ^ (-(2 * (σ - zeroAbscissa) + η)) ≤ ∫ x in Ioc (0 : ℝ) 1, ‖1 - ∑ k : Fin M, c k * ((Int.fract ((1 / ((k : ℝ) + 1)) / x) : ℝ) : ℂ)‖ ^ 2 * x ^ (2 * σ - 1)) := nymanWeighted_exponent_exact_zeroAbscissa hΘσ hσ1 hη
-- 4. lower bound exponent −(2(σ − Θ) − η) (beats the upper bound)
example {σ : ℝ} (hΘσ : zeroAbscissa < σ) (hσ1 : σ < 1) {η : ℝ} (hη : 0 < η) : ∃ κ : ℝ, 0 < κ ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ M : ℕ, 1 ≤ M → (∃ c : Fin M → ℂ, ∑ k : Fin M, c k * ((1 / ((k : ℝ) + 1) : ℝ) : ℂ) = 0 ∧ ∫ x in Ioc (0 : ℝ) 1, ‖1 - ∑ k : Fin M, c k * ((Int.fract ((1 / ((k : ℝ) + 1)) / x) : ℝ) : ℂ)‖ ^ 2 * x ^ (2 * σ - 1) ≤ C * (M : ℝ) ^ (-(2 * (σ - zeroAbscissa) - η))) ∧ (∀ c : Fin M → ℂ, ∑ k : Fin M, c k * ((1 / ((k : ℝ) + 1) : ℝ) : ℂ) = 0 → κ * (M : ℝ) ^ (-(2 * (σ - zeroAbscissa) - η)) ≤ ∫ x in Ioc (0 : ℝ) 1, ‖1 - ∑ k : Fin M, c k * ((Int.fract ((1 / ((k : ℝ) + 1)) / x) : ℝ) : ℂ)‖ ^ 2 * x ^ (2 * σ - 1)) := nymanWeighted_exponent_exact_zeroAbscissa hΘσ hσ1 hη
-- 5. weight x^{2σ} instead of x^{2σ−1}
example {σ : ℝ} (hΘσ : zeroAbscissa < σ) (hσ1 : σ < 1) {η : ℝ} (hη : 0 < η) : ∃ κ : ℝ, 0 < κ ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ M : ℕ, 1 ≤ M → (∃ c : Fin M → ℂ, ∑ k : Fin M, c k * ((1 / ((k : ℝ) + 1) : ℝ) : ℂ) = 0 ∧ ∫ x in Ioc (0 : ℝ) 1, ‖1 - ∑ k : Fin M, c k * ((Int.fract ((1 / ((k : ℝ) + 1)) / x) : ℝ) : ℂ)‖ ^ 2 * x ^ (2 * σ) ≤ C * (M : ℝ) ^ (-(2 * (σ - zeroAbscissa) - η))) ∧ (∀ c : Fin M → ℂ, ∑ k : Fin M, c k * ((1 / ((k : ℝ) + 1) : ℝ) : ℂ) = 0 → κ * (M : ℝ) ^ (-(2 * (σ - zeroAbscissa) + η)) ≤ ∫ x in Ioc (0 : ℝ) 1, ‖1 - ∑ k : Fin M, c k * ((Int.fract ((1 / ((k : ℝ) + 1)) / x) : ℝ) : ℂ)‖ ^ 2 * x ^ (2 * σ)) := nymanWeighted_exponent_exact_zeroAbscissa hΘσ hσ1 hη
-- 6. nymanMin lower bound with −η
example {σ : ℝ} (hΘσ : zeroAbscissa < σ) (hσ1 : σ < 1) {η : ℝ} (hη : 0 < η) : ∃ κ : ℝ, 0 < κ ∧ ∃ C : ℝ, ∀ M : ℕ, 1 ≤ M → κ * (M : ℝ) ^ (-(2 * (σ - zeroAbscissa) - η)) ≤ nymanMin σ M ∧ nymanMin σ M ≤ C * (M : ℝ) ^ (-(2 * (σ - zeroAbscissa) - η)) := nymanMin_bounds hΘσ hσ1 hη
-- 7. limit −(σ − Θ) instead of −2(σ − Θ)
example {σ : ℝ} (hΘσ : zeroAbscissa < σ) (hσ1 : σ < 1) : Tendsto (fun M : ℕ => Real.log (nymanMin σ M) / Real.log M) atTop (𝓝 (-(σ - zeroAbscissa))) := tendsto_log_nymanMin hΘσ hσ1
-- 8. σ = 1 allowed
example {σ : ℝ} (hΘσ : zeroAbscissa < σ) (hσ1 : σ ≤ 1) : Tendsto (fun M : ℕ => Real.log (nymanMin σ M) / Real.log M) atTop (𝓝 (-(2 * (σ - zeroAbscissa)))) := tendsto_log_nymanMin hΘσ hσ1
-- 9. Θ = σ + L instead of σ + L/2
example {σ L : ℝ} (hΘσ : zeroAbscissa < σ) (hσ1 : σ < 1) (hL : Tendsto (fun M : ℕ => Real.log (nymanMin σ M) / Real.log M) atTop (𝓝 L)) : zeroAbscissa = σ + L := zeroAbscissa_eq_of_tendsto hΘσ hσ1 hL

-- Positive controls: the true statements, retyped, are accepted.
example {δ : ℝ} (hδ : 0 < δ) : ∃ ρ : ℂ, riemannZeta ρ = 0 ∧ zeroAbscissa - δ < ρ.re ∧ ρ.re < 1 := exists_zero_re_gt_zeroAbscissa_sub hδ
example {σ : ℝ} (hΘσ : zeroAbscissa < σ) (hσ1 : σ < 1) {η : ℝ} (hη : 0 < η) : ∃ κ : ℝ, 0 < κ ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ M : ℕ, 1 ≤ M → (∃ c : Fin M → ℂ, ∑ k : Fin M, c k * ((1 / ((k : ℝ) + 1) : ℝ) : ℂ) = 0 ∧ ∫ x in Ioc (0 : ℝ) 1, ‖1 - ∑ k : Fin M, c k * ((Int.fract ((1 / ((k : ℝ) + 1)) / x) : ℝ) : ℂ)‖ ^ 2 * x ^ (2 * σ - 1) ≤ C * (M : ℝ) ^ (-(2 * (σ - zeroAbscissa) - η))) ∧ (∀ c : Fin M → ℂ, ∑ k : Fin M, c k * ((1 / ((k : ℝ) + 1) : ℝ) : ℂ) = 0 → κ * (M : ℝ) ^ (-(2 * (σ - zeroAbscissa) + η)) ≤ ∫ x in Ioc (0 : ℝ) 1, ‖1 - ∑ k : Fin M, c k * ((Int.fract ((1 / ((k : ℝ) + 1)) / x) : ℝ) : ℂ)‖ ^ 2 * x ^ (2 * σ - 1)) := nymanWeighted_exponent_exact_zeroAbscissa hΘσ hσ1 hη
example {σ : ℝ} (hΘσ : zeroAbscissa < σ) (hσ1 : σ < 1) {η : ℝ} (hη : 0 < η) : ∃ κ : ℝ, 0 < κ ∧ ∃ C : ℝ, ∀ M : ℕ, 1 ≤ M → κ * (M : ℝ) ^ (-(2 * (σ - zeroAbscissa) + η)) ≤ nymanMin σ M ∧ nymanMin σ M ≤ C * (M : ℝ) ^ (-(2 * (σ - zeroAbscissa) - η)) := nymanMin_bounds hΘσ hσ1 hη
example {σ : ℝ} (hΘσ : zeroAbscissa < σ) (hσ1 : σ < 1) : Tendsto (fun M : ℕ => Real.log (nymanMin σ M) / Real.log M) atTop (𝓝 (-(2 * (σ - zeroAbscissa)))) := tendsto_log_nymanMin hΘσ hσ1
example {σ L : ℝ} (hΘσ : zeroAbscissa < σ) (hσ1 : σ < 1) (hL : Tendsto (fun M : ℕ => Real.log (nymanMin σ M) / Real.log M) atTop (𝓝 L)) : zeroAbscissa = σ + L / 2 := zeroAbscissa_eq_of_tendsto hΘσ hσ1 hL
