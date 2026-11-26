import LeanClassics.NymanRate
-- Control for NymanRate: every example before "Positive controls" MUST fail (lines pinned in
-- controls/plant_nyman_rate.sh); the positive controls after it MUST NOT.
open MeasureTheory Set LeanClassics.SBMGen LeanClassics.QuasiRH LeanClassics.NymanB LeanClassics.NymanRate
open scoped ArithmeticFunction.Moebius

-- 1. twice the exponent
example {b : ℝ} (hH : ZeroFreeRight b) (hb₀ : 1 / 2 ≤ b) (hb₁ : b < 1) {σ : ℝ} (hbσ : b < σ) (hσ1 : σ < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ M : ℕ, 1 ≤ M → ∃ c : Fin M → ℂ, ∑ k : Fin M, c k * ((1 / ((k : ℝ) + 1) : ℝ) : ℂ) = 0 ∧ ∫ x in Ioc (0 : ℝ) 1, ‖1 - ∑ k : Fin M, c k * ((Int.fract ((1 / ((k : ℝ) + 1)) / x) : ℝ) : ℂ)‖ ^ 2 * x ^ (2 * σ - 1) ≤ C * (M : ℝ) ^ (-(2 * (σ - b))) := nymanWeighted_rate hH hb₀ hb₁ hbσ hσ1
-- 2. on the line σ = b itself
example {b : ℝ} (hH : ZeroFreeRight b) (hb₀ : 1 / 2 ≤ b) (hb₁ : b < 1) {σ : ℝ} (hbσ : b ≤ σ) (hσ1 : σ < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ M : ℕ, 1 ≤ M → ∃ c : Fin M → ℂ, ∑ k : Fin M, c k * ((1 / ((k : ℝ) + 1) : ℝ) : ℂ) = 0 ∧ ∫ x in Ioc (0 : ℝ) 1, ‖1 - ∑ k : Fin M, c k * ((Int.fract ((1 / ((k : ℝ) + 1)) / x) : ℝ) : ℂ)‖ ^ 2 * x ^ (2 * σ - 1) ≤ C * (M : ℝ) ^ (-(σ - b)) := nymanWeighted_rate hH hb₀ hb₁ hbσ hσ1
-- 3. the weight x^{2σ} instead of x^{2σ−1}
example {b : ℝ} (hH : ZeroFreeRight b) (hb₀ : 1 / 2 ≤ b) (hb₁ : b < 1) {σ : ℝ} (hbσ : b < σ) (hσ1 : σ < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ M : ℕ, 1 ≤ M → ∃ c : Fin M → ℂ, ∑ k : Fin M, c k * ((1 / ((k : ℝ) + 1) : ℝ) : ℂ) = 0 ∧ ∫ x in Ioc (0 : ℝ) 1, ‖1 - ∑ k : Fin M, c k * ((Int.fract ((1 / ((k : ℝ) + 1)) / x) : ℝ) : ℂ)‖ ^ 2 * x ^ (2 * σ) ≤ C * (M : ℝ) ^ (-(σ - b)) := nymanWeighted_rate hH hb₀ hb₁ hbσ hσ1
-- 4. the constraint ∑ c_k θ_k = 1 instead of 0
example {b : ℝ} (hH : ZeroFreeRight b) (hb₀ : 1 / 2 ≤ b) (hb₁ : b < 1) {σ : ℝ} (hbσ : b < σ) (hσ1 : σ < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ M : ℕ, 1 ≤ M → ∃ c : Fin M → ℂ, ∑ k : Fin M, c k * ((1 / ((k : ℝ) + 1) : ℝ) : ℂ) = 1 ∧ ∫ x in Ioc (0 : ℝ) 1, ‖1 - ∑ k : Fin M, c k * ((Int.fract ((1 / ((k : ℝ) + 1)) / x) : ℝ) : ℂ)‖ ^ 2 * x ^ (2 * σ - 1) ≤ C * (M : ℝ) ^ (-(σ - b)) := nymanWeighted_rate hH hb₀ hb₁ hbσ hσ1
-- 5. the Möbius sum at w = 1 with exponent (1 − b) instead of (1 − b)/2
example {ν : ℝ → ℝ} {b : ℝ} (hH : ZeroFreeRight b) (hb₀ : 1 / 2 ≤ b) (hb₁ : b < 1) (diffν : ContDiff ℝ 1 ν) (νpos : ∀ x > 0, 0 ≤ ν x) (suppν : ν.support ⊆ Icc (1 / 2) 2) (mass_one : ∫ x in Ioi (0 : ℝ), ν x / x = 1) {κ : ℝ} (hκ : 0 < κ) (hκ1 : κ < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℝ, 1 ≤ N → ‖∑' n : ℕ, (μ n : ℂ) * (n : ℂ) ^ (-(1 : ℂ)) * (Smooth1 ν κ (n / N) : ℂ)‖ ≤ C * N ^ (-(1 - b)) := smoothed_mobius_one_b hH hb₀ hb₁ diffν νpos suppν mass_one hκ hκ1
-- 6. the rate at bLiu with no half-plane assumed
example {σ : ℝ} (hbσ : bLiu < σ) (hσ1 : σ < 1) : ∃ C : ℝ, 0 ≤ C ∧ ∀ M : ℕ, 1 ≤ M → ∃ c : Fin M → ℂ, ∑ k : Fin M, c k * ((1 / ((k : ℝ) + 1) : ℝ) : ℂ) = 0 ∧ ∫ x in Ioc (0 : ℝ) 1, ‖1 - ∑ k : Fin M, c k * ((Int.fract ((1 / ((k : ℝ) + 1)) / x) : ℝ) : ℂ)‖ ^ 2 * x ^ (2 * σ - 1) ≤ C * (M : ℝ) ^ (-(σ - bLiu)) := nymanWeighted_rate_of_liu (by assumption) hbσ hσ1
-- 7. G-approximation beyond Re w = 1 (ε ≤ 2 − b)
example {ν : ℝ → ℝ} {b : ℝ} (hH : ZeroFreeRight b) (hb₀ : 1 / 2 ≤ b) (hb₁ : b < 1) (diffν : ContDiff ℝ 1 ν) (νpos : ∀ x > 0, 0 ≤ ν x) (suppν : ν.support ⊆ Icc (1 / 2) 2) (mass_one : ∫ x in Ioi (0 : ℝ), ν x / x = 1) {κ : ℝ} (hκ : 0 < κ) (hκ1 : κ < 1) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 2 - b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℝ, 1 ≤ N → ∀ τ : ℝ, ‖(∑' n : ℕ, (μ n : ℂ) * (n : ℂ) ^ (-wB b ε τ) * (Smooth1 ν κ (n / N) : ℂ)) - LeanClassics.MertensRH.G (wB b ε τ)‖ ≤ C * N ^ (-(ε / 2)) * (1 + |τ|) ^ (1 / 8 : ℝ) := smoothed_G_b hH hb₀ hb₁ diffν νpos suppν mass_one hκ hκ1 hε hε1

-- Positive controls: the true statements, retyped, are accepted.
example {b : ℝ} (hH : ZeroFreeRight b) (hb₀ : 1 / 2 ≤ b) (hb₁ : b < 1) {σ : ℝ} (hbσ : b < σ) (hσ1 : σ < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ M : ℕ, 1 ≤ M → ∃ c : Fin M → ℂ, ∑ k : Fin M, c k * ((1 / ((k : ℝ) + 1) : ℝ) : ℂ) = 0 ∧ ∫ x in Ioc (0 : ℝ) 1, ‖1 - ∑ k : Fin M, c k * ((Int.fract ((1 / ((k : ℝ) + 1)) / x) : ℝ) : ℂ)‖ ^ 2 * x ^ (2 * σ - 1) ≤ C * (M : ℝ) ^ (-(σ - b)) := nymanWeighted_rate hH hb₀ hb₁ hbσ hσ1
example {ν : ℝ → ℝ} {b : ℝ} (hH : ZeroFreeRight b) (hb₀ : 1 / 2 ≤ b) (hb₁ : b < 1) (diffν : ContDiff ℝ 1 ν) (νpos : ∀ x > 0, 0 ≤ ν x) (suppν : ν.support ⊆ Icc (1 / 2) 2) (mass_one : ∫ x in Ioi (0 : ℝ), ν x / x = 1) {κ : ℝ} (hκ : 0 < κ) (hκ1 : κ < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℝ, 1 ≤ N → ‖∑' n : ℕ, (μ n : ℂ) * (n : ℂ) ^ (-(1 : ℂ)) * (Smooth1 ν κ (n / N) : ℂ)‖ ≤ C * N ^ (-((1 - b) / 2)) := smoothed_mobius_one_b hH hb₀ hb₁ diffν νpos suppν mass_one hκ hκ1
example (H : LiuHalfPlane) {σ : ℝ} (hbσ : bLiu < σ) (hσ1 : σ < 1) : ∃ C : ℝ, 0 ≤ C ∧ ∀ M : ℕ, 1 ≤ M → ∃ c : Fin M → ℂ, ∑ k : Fin M, c k * ((1 / ((k : ℝ) + 1) : ℝ) : ℂ) = 0 ∧ ∫ x in Ioc (0 : ℝ) 1, ‖1 - ∑ k : Fin M, c k * ((Int.fract ((1 / ((k : ℝ) + 1)) / x) : ℝ) : ℂ)‖ ^ 2 * x ^ (2 * σ - 1) ≤ C * (M : ℝ) ^ (-(σ - bLiu)) := nymanWeighted_rate_of_liu H hbσ hσ1
example {ν : ℝ → ℝ} {b : ℝ} (hH : ZeroFreeRight b) (hb₀ : 1 / 2 ≤ b) (hb₁ : b < 1) (diffν : ContDiff ℝ 1 ν) (νpos : ∀ x > 0, 0 ≤ ν x) (suppν : ν.support ⊆ Icc (1 / 2) 2) (mass_one : ∫ x in Ioi (0 : ℝ), ν x / x = 1) {κ : ℝ} (hκ : 0 < κ) (hκ1 : κ < 1) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1 - b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℝ, 1 ≤ N → ∀ τ : ℝ, ‖(∑' n : ℕ, (μ n : ℂ) * (n : ℂ) ^ (-wB b ε τ) * (Smooth1 ν κ (n / N) : ℂ)) - LeanClassics.MertensRH.G (wB b ε τ)‖ ≤ C * N ^ (-(ε / 2)) * (1 + |τ|) ^ (1 / 8 : ℝ) := smoothed_G_b hH hb₀ hb₁ diffν νpos suppν mass_one hκ hκ1 hε hε1
example {b : ℝ} (hH : ZeroFreeRight b) (hb₀ : 1 / 2 ≤ b) (hb₁ : b < 1) {σ : ℝ} (hbσ : b < σ) (hσ1 : σ < 1) : NymanWeighted σ := nymanWeighted_of_rate hH hb₀ hb₁ hbσ hσ1
example (H : OAIQuasiRH) {σ : ℝ} (hbσ : 7 / 8 < σ) (hσ1 : σ < 1) : ∃ C : ℝ, 0 ≤ C ∧ ∀ M : ℕ, 1 ≤ M → ∃ c : Fin M → ℂ, ∑ k : Fin M, c k * ((1 / ((k : ℝ) + 1) : ℝ) : ℂ) = 0 ∧ ∫ x in Ioc (0 : ℝ) 1, ‖1 - ∑ k : Fin M, c k * ((Int.fract ((1 / ((k : ℝ) + 1)) / x) : ℝ) : ℂ)‖ ^ 2 * x ^ (2 * σ - 1) ≤ C * (M : ℝ) ^ (-(σ - 7 / 8)) := nymanWeighted_rate_of_oai H hbσ hσ1
