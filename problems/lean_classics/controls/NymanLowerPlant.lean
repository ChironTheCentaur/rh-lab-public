import LeanClassics.NymanLower
-- Control for NymanLower: every example before "Positive controls" MUST fail (lines pinned in
-- controls/plant_nyman_lower.sh); the positive controls after it MUST NOT.
open MeasureTheory Set LeanClassics.SBMGen LeanClassics.NymanLower

-- 1. exponent 2(σ − Re ρ) − ε instead of + ε
example {b : ℝ} (hH : ZeroFreeRight b) (hb₀ : 1 / 2 ≤ b) (hb₁ : b < 1) {ρ : ℂ} (hρ : riemannZeta ρ = 0) (hρ0 : 0 < ρ.re) (hρ1 : ρ.re < 1) {σ : ℝ} (hbσ : b < σ) (hσ1 : σ < 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ M : ℕ, 1 ≤ M → ∀ c : Fin M → ℂ, ∑ k : Fin M, c k * ((1 / ((k : ℝ) + 1) : ℝ) : ℂ) = 0 → κ * (M : ℝ) ^ (-(2 * (σ - ρ.re) - ε)) ≤ ∫ x in Ioc (0 : ℝ) 1, ‖1 - ∑ k : Fin M, c k * ((Int.fract ((1 / ((k : ℝ) + 1)) / x) : ℝ) : ℂ)‖ ^ 2 * x ^ (2 * σ - 1) := nymanWeighted_lower hH hb₀ hb₁ hρ hρ0 hρ1 hbσ hσ1 hε
-- 2. ε = 0 allowed
example {b : ℝ} (hH : ZeroFreeRight b) (hb₀ : 1 / 2 ≤ b) (hb₁ : b < 1) {ρ : ℂ} (hρ : riemannZeta ρ = 0) (hρ0 : 0 < ρ.re) (hρ1 : ρ.re < 1) {σ : ℝ} (hbσ : b < σ) (hσ1 : σ < 1) {ε : ℝ} (hε : 0 ≤ ε) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ M : ℕ, 1 ≤ M → ∀ c : Fin M → ℂ, ∑ k : Fin M, c k * ((1 / ((k : ℝ) + 1) : ℝ) : ℂ) = 0 → κ * (M : ℝ) ^ (-(2 * (σ - ρ.re) + ε)) ≤ ∫ x in Ioc (0 : ℝ) 1, ‖1 - ∑ k : Fin M, c k * ((Int.fract ((1 / ((k : ℝ) + 1)) / x) : ℝ) : ℂ)‖ ^ 2 * x ^ (2 * σ - 1) := nymanWeighted_lower hH hb₀ hb₁ hρ hρ0 hρ1 hbσ hσ1 hε
-- 3. σ = b allowed
example {b : ℝ} (hH : ZeroFreeRight b) (hb₀ : 1 / 2 ≤ b) (hb₁ : b < 1) {ρ : ℂ} (hρ : riemannZeta ρ = 0) (hρ0 : 0 < ρ.re) (hρ1 : ρ.re < 1) {σ : ℝ} (hbσ : b ≤ σ) (hσ1 : σ < 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ M : ℕ, 1 ≤ M → ∀ c : Fin M → ℂ, ∑ k : Fin M, c k * ((1 / ((k : ℝ) + 1) : ℝ) : ℂ) = 0 → κ * (M : ℝ) ^ (-(2 * (σ - ρ.re) + ε)) ≤ ∫ x in Ioc (0 : ℝ) 1, ‖1 - ∑ k : Fin M, c k * ((Int.fract ((1 / ((k : ℝ) + 1)) / x) : ℝ) : ℂ)‖ ^ 2 * x ^ (2 * σ - 1) := nymanWeighted_lower hH hb₀ hb₁ hρ hρ0 hρ1 hbσ hσ1 hε
-- 4. the bound for SOME c instead of every c
example {b : ℝ} (hH : ZeroFreeRight b) (hb₀ : 1 / 2 ≤ b) (hb₁ : b < 1) {ρ : ℂ} (hρ : riemannZeta ρ = 0) (hρ0 : 0 < ρ.re) (hρ1 : ρ.re < 1) {σ : ℝ} (hbσ : b < σ) (hσ1 : σ < 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ M : ℕ, 1 ≤ M → ∃ c : Fin M → ℂ, ∑ k : Fin M, c k * ((1 / ((k : ℝ) + 1) : ℝ) : ℂ) = 0 → κ * (M : ℝ) ^ (-(2 * (σ - ρ.re) + ε)) ≤ ∫ x in Ioc (0 : ℝ) 1, ‖1 - ∑ k : Fin M, c k * ((Int.fract ((1 / ((k : ℝ) + 1)) / x) : ℝ) : ℂ)‖ ^ 2 * x ^ (2 * σ - 1) := nymanWeighted_lower hH hb₀ hb₁ hρ hρ0 hρ1 hbσ hσ1 hε
-- 5. weight x^{2σ} instead of x^{2σ−1}
example {b : ℝ} (hH : ZeroFreeRight b) (hb₀ : 1 / 2 ≤ b) (hb₁ : b < 1) {ρ : ℂ} (hρ : riemannZeta ρ = 0) (hρ0 : 0 < ρ.re) (hρ1 : ρ.re < 1) {σ : ℝ} (hbσ : b < σ) (hσ1 : σ < 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ M : ℕ, 1 ≤ M → ∀ c : Fin M → ℂ, ∑ k : Fin M, c k * ((1 / ((k : ℝ) + 1) : ℝ) : ℂ) = 0 → κ * (M : ℝ) ^ (-(2 * (σ - ρ.re) + ε)) ≤ ∫ x in Ioc (0 : ℝ) 1, ‖1 - ∑ k : Fin M, c k * ((Int.fract ((1 / ((k : ℝ) + 1)) / x) : ℝ) : ℂ)‖ ^ 2 * x ^ (2 * σ) := nymanWeighted_lower hH hb₀ hb₁ hρ hρ0 hρ1 hbσ hσ1 hε
-- 6. constraint ∑ c_k θ_k = 1 instead of 0
example {b : ℝ} (hH : ZeroFreeRight b) (hb₀ : 1 / 2 ≤ b) (hb₁ : b < 1) {ρ : ℂ} (hρ : riemannZeta ρ = 0) (hρ0 : 0 < ρ.re) (hρ1 : ρ.re < 1) {σ : ℝ} (hbσ : b < σ) (hσ1 : σ < 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ M : ℕ, 1 ≤ M → ∀ c : Fin M → ℂ, ∑ k : Fin M, c k * ((1 / ((k : ℝ) + 1) : ℝ) : ℂ) = 1 → κ * (M : ℝ) ^ (-(2 * (σ - ρ.re) + ε)) ≤ ∫ x in Ioc (0 : ℝ) 1, ‖1 - ∑ k : Fin M, c k * ((Int.fract ((1 / ((k : ℝ) + 1)) / x) : ℝ) : ℂ)‖ ^ 2 * x ^ (2 * σ - 1) := nymanWeighted_lower hH hb₀ hb₁ hρ hρ0 hρ1 hbσ hσ1 hε
-- 7. exact exponent with η = 0 allowed
example {b : ℝ} (hH : ZeroFreeRight b) (hb₀ : 1 / 2 ≤ b) (hb₁ : b < 1) (hsup : ∀ δ : ℝ, 0 < δ → ∃ ρ : ℂ, riemannZeta ρ = 0 ∧ b - δ < ρ.re ∧ ρ.re < 1) {σ : ℝ} (hbσ : b < σ) (hσ1 : σ < 1) {η : ℝ} (hη : 0 ≤ η) :
    ∃ κ : ℝ, 0 < κ ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ M : ℕ, 1 ≤ M → (∃ c : Fin M → ℂ, ∑ k : Fin M, c k * ((1 / ((k : ℝ) + 1) : ℝ) : ℂ) = 0 ∧ ∫ x in Ioc (0 : ℝ) 1, ‖1 - ∑ k : Fin M, c k * ((Int.fract ((1 / ((k : ℝ) + 1)) / x) : ℝ) : ℂ)‖ ^ 2 * x ^ (2 * σ - 1) ≤ C * (M : ℝ) ^ (-(2 * (σ - b) - η))) ∧ (∀ c : Fin M → ℂ, ∑ k : Fin M, c k * ((1 / ((k : ℝ) + 1) : ℝ) : ℂ) = 0 → κ * (M : ℝ) ^ (-(2 * (σ - b) + η)) ≤ ∫ x in Ioc (0 : ℝ) 1, ‖1 - ∑ k : Fin M, c k * ((Int.fract ((1 / ((k : ℝ) + 1)) / x) : ℝ) : ℂ)‖ ^ 2 * x ^ (2 * σ - 1)) := nymanWeighted_exponent_exact hH hb₀ hb₁ hsup hbσ hσ1 hη
-- 8. under RH, lower exponent 2σ − 1 − η (beats the upper bound)
example (hRH : RiemannHypothesis) {σ : ℝ} (hσ : 1 / 2 < σ) (hσ1 : σ < 1) {η : ℝ} (hη : 0 < η) :
    ∃ κ : ℝ, 0 < κ ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ M : ℕ, 1 ≤ M → (∃ c : Fin M → ℂ, ∑ k : Fin M, c k * ((1 / ((k : ℝ) + 1) : ℝ) : ℂ) = 0 ∧ ∫ x in Ioc (0 : ℝ) 1, ‖1 - ∑ k : Fin M, c k * ((Int.fract ((1 / ((k : ℝ) + 1)) / x) : ℝ) : ℂ)‖ ^ 2 * x ^ (2 * σ - 1) ≤ C * (M : ℝ) ^ (-(2 * σ - 1 - η))) ∧ (∀ c : Fin M → ℂ, ∑ k : Fin M, c k * ((1 / ((k : ℝ) + 1) : ℝ) : ℂ) = 0 → κ * (M : ℝ) ^ (-(2 * σ - 1 - η)) ≤ ∫ x in Ioc (0 : ℝ) 1, ‖1 - ∑ k : Fin M, c k * ((Int.fract ((1 / ((k : ℝ) + 1)) / x) : ℝ) : ℂ)‖ ^ 2 * x ^ (2 * σ - 1)) := nymanWeighted_exponent_of_RH hRH hσ hσ1 hη
-- 9. RH iff rate with exponent −(2σ−1) − η
example :
    RiemannHypothesis ↔ ∀ σ : ℝ, 1 / 2 < σ → σ < 1 → ∀ η : ℝ, 0 < η → ∃ C : ℝ, ∀ M : ℕ, 1 ≤ M → ∃ c : Fin M → ℂ, ∑ k : Fin M, c k * ((1 / ((k : ℝ) + 1) : ℝ) : ℂ) = 0 ∧ ∫ x in Ioc (0 : ℝ) 1, ‖1 - ∑ k : Fin M, c k * ((Int.fract ((1 / ((k : ℝ) + 1)) / x) : ℝ) : ℂ)‖ ^ 2 * x ^ (2 * σ - 1) ≤ C * (M : ℝ) ^ (-(2 * σ - 1) - η) := riemannHypothesis_iff_nyman_rate

-- Positive controls: the true statements, retyped, are accepted.
example {b : ℝ} (hH : ZeroFreeRight b) (hb₀ : 1 / 2 ≤ b) (hb₁ : b < 1) {ρ : ℂ} (hρ : riemannZeta ρ = 0) (hρ0 : 0 < ρ.re) (hρ1 : ρ.re < 1) {σ : ℝ} (hbσ : b < σ) (hσ1 : σ < 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ M : ℕ, 1 ≤ M → ∀ c : Fin M → ℂ, ∑ k : Fin M, c k * ((1 / ((k : ℝ) + 1) : ℝ) : ℂ) = 0 → κ * (M : ℝ) ^ (-(2 * (σ - ρ.re) + ε)) ≤ ∫ x in Ioc (0 : ℝ) 1, ‖1 - ∑ k : Fin M, c k * ((Int.fract ((1 / ((k : ℝ) + 1)) / x) : ℝ) : ℂ)‖ ^ 2 * x ^ (2 * σ - 1) := nymanWeighted_lower hH hb₀ hb₁ hρ hρ0 hρ1 hbσ hσ1 hε
example {b : ℝ} (hH : ZeroFreeRight b) (hb₀ : 1 / 2 ≤ b) (hb₁ : b < 1) (hsup : ∀ δ : ℝ, 0 < δ → ∃ ρ : ℂ, riemannZeta ρ = 0 ∧ b - δ < ρ.re ∧ ρ.re < 1) {σ : ℝ} (hbσ : b < σ) (hσ1 : σ < 1) {η : ℝ} (hη : 0 < η) :
    ∃ κ : ℝ, 0 < κ ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ M : ℕ, 1 ≤ M → (∃ c : Fin M → ℂ, ∑ k : Fin M, c k * ((1 / ((k : ℝ) + 1) : ℝ) : ℂ) = 0 ∧ ∫ x in Ioc (0 : ℝ) 1, ‖1 - ∑ k : Fin M, c k * ((Int.fract ((1 / ((k : ℝ) + 1)) / x) : ℝ) : ℂ)‖ ^ 2 * x ^ (2 * σ - 1) ≤ C * (M : ℝ) ^ (-(2 * (σ - b) - η))) ∧ (∀ c : Fin M → ℂ, ∑ k : Fin M, c k * ((1 / ((k : ℝ) + 1) : ℝ) : ℂ) = 0 → κ * (M : ℝ) ^ (-(2 * (σ - b) + η)) ≤ ∫ x in Ioc (0 : ℝ) 1, ‖1 - ∑ k : Fin M, c k * ((Int.fract ((1 / ((k : ℝ) + 1)) / x) : ℝ) : ℂ)‖ ^ 2 * x ^ (2 * σ - 1)) := nymanWeighted_exponent_exact hH hb₀ hb₁ hsup hbσ hσ1 hη
example (hRH : RiemannHypothesis) {σ : ℝ} (hσ : 1 / 2 < σ) (hσ1 : σ < 1) {η : ℝ} (hη : 0 < η) :
    ∃ κ : ℝ, 0 < κ ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ M : ℕ, 1 ≤ M → (∃ c : Fin M → ℂ, ∑ k : Fin M, c k * ((1 / ((k : ℝ) + 1) : ℝ) : ℂ) = 0 ∧ ∫ x in Ioc (0 : ℝ) 1, ‖1 - ∑ k : Fin M, c k * ((Int.fract ((1 / ((k : ℝ) + 1)) / x) : ℝ) : ℂ)‖ ^ 2 * x ^ (2 * σ - 1) ≤ C * (M : ℝ) ^ (-(2 * σ - 1 - η))) ∧ (∀ c : Fin M → ℂ, ∑ k : Fin M, c k * ((1 / ((k : ℝ) + 1) : ℝ) : ℂ) = 0 → κ * (M : ℝ) ^ (-(2 * σ - 1 + η)) ≤ ∫ x in Ioc (0 : ℝ) 1, ‖1 - ∑ k : Fin M, c k * ((Int.fract ((1 / ((k : ℝ) + 1)) / x) : ℝ) : ℂ)‖ ^ 2 * x ^ (2 * σ - 1)) := nymanWeighted_exponent_of_RH hRH hσ hσ1 hη
example :
    RiemannHypothesis ↔ ∀ σ : ℝ, 1 / 2 < σ → σ < 1 → ∀ η : ℝ, 0 < η → ∃ C : ℝ, ∀ M : ℕ, 1 ≤ M → ∃ c : Fin M → ℂ, ∑ k : Fin M, c k * ((1 / ((k : ℝ) + 1) : ℝ) : ℂ) = 0 ∧ ∫ x in Ioc (0 : ℝ) 1, ‖1 - ∑ k : Fin M, c k * ((Int.fract ((1 / ((k : ℝ) + 1)) / x) : ℝ) : ℂ)‖ ^ 2 * x ^ (2 * σ - 1) ≤ C * (M : ℝ) ^ (-(2 * σ - 1) + η) := riemannHypothesis_iff_nyman_rate
