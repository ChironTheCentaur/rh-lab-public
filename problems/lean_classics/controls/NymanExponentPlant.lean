import LeanClassics.NymanExponent
-- Control for NymanExponent: every example before "Positive controls" MUST fail (lines pinned in
-- controls/plant_nyman_exponent.sh); the positive controls after it MUST NOT.
open MeasureTheory Set LeanClassics.SBMGen LeanClassics.QuasiRH LeanClassics.NymanB LeanClassics.NymanExponent
open scoped ArithmeticFunction.Moebius

-- 1. exponent 2(σ − b) with no loss η
example {b : ℝ} (hH : ZeroFreeRight b) (hb₀ : 1 / 2 ≤ b) (hb₁ : b < 1) {σ : ℝ} (hbσ : b < σ) (hσ1 : σ < 1) {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ M : ℕ, 1 ≤ M → ∃ c : Fin M → ℂ, ∑ k : Fin M, c k * ((1 / ((k : ℝ) + 1) : ℝ) : ℂ) = 0 ∧ ∫ x in Ioc (0 : ℝ) 1, ‖1 - ∑ k : Fin M, c k * ((Int.fract ((1 / ((k : ℝ) + 1)) / x) : ℝ) : ℂ)‖ ^ 2 * x ^ (2 * σ - 1) ≤ C * (M : ℝ) ^ (-(2 * (σ - b))) := nymanWeighted_rate_sharp hH hb₀ hb₁ hbσ hσ1 hη
-- 2. exponent 2(σ − b) − η with η = 0 allowed
example {b : ℝ} (hH : ZeroFreeRight b) (hb₀ : 1 / 2 ≤ b) (hb₁ : b < 1) {σ : ℝ} (hbσ : b < σ) (hσ1 : σ < 1) {η : ℝ} (hη : 0 ≤ η) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ M : ℕ, 1 ≤ M → ∃ c : Fin M → ℂ, ∑ k : Fin M, c k * ((1 / ((k : ℝ) + 1) : ℝ) : ℂ) = 0 ∧ ∫ x in Ioc (0 : ℝ) 1, ‖1 - ∑ k : Fin M, c k * ((Int.fract ((1 / ((k : ℝ) + 1)) / x) : ℝ) : ℂ)‖ ^ 2 * x ^ (2 * σ - 1) ≤ C * (M : ℝ) ^ (-(2 * (σ - b) - η)) := nymanWeighted_rate_sharp hH hb₀ hb₁ hbσ hσ1 hη
-- 3. on the line σ = b itself
example {b : ℝ} (hH : ZeroFreeRight b) (hb₀ : 1 / 2 ≤ b) (hb₁ : b < 1) {σ : ℝ} (hbσ : b ≤ σ) (hσ1 : σ < 1) {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ M : ℕ, 1 ≤ M → ∃ c : Fin M → ℂ, ∑ k : Fin M, c k * ((1 / ((k : ℝ) + 1) : ℝ) : ℂ) = 0 ∧ ∫ x in Ioc (0 : ℝ) 1, ‖1 - ∑ k : Fin M, c k * ((Int.fract ((1 / ((k : ℝ) + 1)) / x) : ℝ) : ℂ)‖ ^ 2 * x ^ (2 * σ - 1) ≤ C * (M : ℝ) ^ (-(2 * (σ - b) - η)) := nymanWeighted_rate_sharp hH hb₀ hb₁ hbσ hσ1 hη
-- 4. weight x^{2σ} instead of x^{2σ−1}
example {b : ℝ} (hH : ZeroFreeRight b) (hb₀ : 1 / 2 ≤ b) (hb₁ : b < 1) {σ : ℝ} (hbσ : b < σ) (hσ1 : σ < 1) {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ M : ℕ, 1 ≤ M → ∃ c : Fin M → ℂ, ∑ k : Fin M, c k * ((1 / ((k : ℝ) + 1) : ℝ) : ℂ) = 0 ∧ ∫ x in Ioc (0 : ℝ) 1, ‖1 - ∑ k : Fin M, c k * ((Int.fract ((1 / ((k : ℝ) + 1)) / x) : ℝ) : ℂ)‖ ^ 2 * x ^ (2 * σ) ≤ C * (M : ℝ) ^ (-(2 * (σ - b) - η)) := nymanWeighted_rate_sharp hH hb₀ hb₁ hbσ hσ1 hη
-- 5. constraint ∑ c_k θ_k = 1
example {b : ℝ} (hH : ZeroFreeRight b) (hb₀ : 1 / 2 ≤ b) (hb₁ : b < 1) {σ : ℝ} (hbσ : b < σ) (hσ1 : σ < 1) {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ M : ℕ, 1 ≤ M → ∃ c : Fin M → ℂ, ∑ k : Fin M, c k * ((1 / ((k : ℝ) + 1) : ℝ) : ℂ) = 1 ∧ ∫ x in Ioc (0 : ℝ) 1, ‖1 - ∑ k : Fin M, c k * ((Int.fract ((1 / ((k : ℝ) + 1)) / x) : ℝ) : ℂ)‖ ^ 2 * x ^ (2 * σ - 1) ≤ C * (M : ℝ) ^ (-(2 * (σ - b) - η)) := nymanWeighted_rate_sharp hH hb₀ hb₁ hbσ hσ1 hη
-- 6. G-approximation with no loss η (contour onto the edge Re = b)
example {ν : ℝ → ℝ} {b : ℝ} (hH : ZeroFreeRight b) (hb₀ : 1 / 2 ≤ b) (hb₁ : b < 1) (diffν : ContDiff ℝ 1 ν) (νpos : ∀ x > 0, 0 ≤ ν x) (suppν : ν.support ⊆ Icc (1 / 2) 2) (mass_one : ∫ x in Ioi (0 : ℝ), ν x / x = 1) {κ : ℝ} (hκ : 0 < κ) (hκ1 : κ < 1) {ε η : ℝ} (hη : 0 < η) (hηε : η < ε) (hηb : η ≤ (1 - b) / 2) (hε1 : ε ≤ 1 - b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℝ, 1 ≤ N → ∀ τ : ℝ, ‖(∑' n : ℕ, (μ n : ℂ) * (n : ℂ) ^ (-wB b ε τ) * (Smooth1 ν κ (n / N) : ℂ)) - LeanClassics.MertensRH.G (wB b ε τ)‖ ≤ C * N ^ (-ε) * (1 + |τ|) ^ (1 / 8 : ℝ) := smoothed_G_eta hH hb₀ hb₁ diffν νpos suppν mass_one hκ hκ1 hη hηε hηb hε1
-- 7. G-approximation with η = ε allowed (no decay)
example {ν : ℝ → ℝ} {b : ℝ} (hH : ZeroFreeRight b) (hb₀ : 1 / 2 ≤ b) (hb₁ : b < 1) (diffν : ContDiff ℝ 1 ν) (νpos : ∀ x > 0, 0 ≤ ν x) (suppν : ν.support ⊆ Icc (1 / 2) 2) (mass_one : ∫ x in Ioi (0 : ℝ), ν x / x = 1) {κ : ℝ} (hκ : 0 < κ) (hκ1 : κ < 1) {ε η : ℝ} (hη : 0 < η) (hηε : η ≤ ε) (hηb : η ≤ (1 - b) / 2) (hε1 : ε ≤ 1 - b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℝ, 1 ≤ N → ∀ τ : ℝ, ‖(∑' n : ℕ, (μ n : ℂ) * (n : ℂ) ^ (-wB b ε τ) * (Smooth1 ν κ (n / N) : ℂ)) - LeanClassics.MertensRH.G (wB b ε τ)‖ ≤ C * N ^ (-(ε - η)) * (1 + |τ|) ^ (1 / 8 : ℝ) := smoothed_G_eta hH hb₀ hb₁ diffν νpos suppν mass_one hκ hκ1 hη hηε hηb hε1
-- 8. Möbius sum at w = 1 with exponent (1 − b), no loss
example {ν : ℝ → ℝ} {b : ℝ} (hH : ZeroFreeRight b) (hb₀ : 1 / 2 ≤ b) (hb₁ : b < 1) (diffν : ContDiff ℝ 1 ν) (νpos : ∀ x > 0, 0 ≤ ν x) (suppν : ν.support ⊆ Icc (1 / 2) 2) (mass_one : ∫ x in Ioi (0 : ℝ), ν x / x = 1) {κ : ℝ} (hκ : 0 < κ) (hκ1 : κ < 1) {η : ℝ} (hη : 0 < η) (hηb : η ≤ (1 - b) / 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℝ, 1 ≤ N → ‖∑' n : ℕ, (μ n : ℂ) * (n : ℂ) ^ (-(1 : ℂ)) * (Smooth1 ν κ (n / N) : ℂ)‖ ≤ C * N ^ (-(1 - b)) := smoothed_mobius_one_eta hH hb₀ hb₁ diffν νpos suppν mass_one hκ hκ1 hη hηb
-- 9. the sharp rate at bLiu with no half-plane assumed
example {σ : ℝ} (hbσ : bLiu < σ) (hσ1 : σ < 1) {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ M : ℕ, 1 ≤ M → ∃ c : Fin M → ℂ, ∑ k : Fin M, c k * ((1 / ((k : ℝ) + 1) : ℝ) : ℂ) = 0 ∧ ∫ x in Ioc (0 : ℝ) 1, ‖1 - ∑ k : Fin M, c k * ((Int.fract ((1 / ((k : ℝ) + 1)) / x) : ℝ) : ℂ)‖ ^ 2 * x ^ (2 * σ - 1) ≤ C * (M : ℝ) ^ (-(2 * (σ - bLiu) - η)) := nymanWeighted_rate_sharp_of_liu (by assumption) hbσ hσ1 hη

-- Positive controls: the true statements, retyped, are accepted.
example {b : ℝ} (hH : ZeroFreeRight b) (hb₀ : 1 / 2 ≤ b) (hb₁ : b < 1) {σ : ℝ} (hbσ : b < σ) (hσ1 : σ < 1) {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ M : ℕ, 1 ≤ M → ∃ c : Fin M → ℂ, ∑ k : Fin M, c k * ((1 / ((k : ℝ) + 1) : ℝ) : ℂ) = 0 ∧ ∫ x in Ioc (0 : ℝ) 1, ‖1 - ∑ k : Fin M, c k * ((Int.fract ((1 / ((k : ℝ) + 1)) / x) : ℝ) : ℂ)‖ ^ 2 * x ^ (2 * σ - 1) ≤ C * (M : ℝ) ^ (-(2 * (σ - b) - η)) := nymanWeighted_rate_sharp hH hb₀ hb₁ hbσ hσ1 hη
example {ν : ℝ → ℝ} {b : ℝ} (hH : ZeroFreeRight b) (hb₀ : 1 / 2 ≤ b) (hb₁ : b < 1) (diffν : ContDiff ℝ 1 ν) (νpos : ∀ x > 0, 0 ≤ ν x) (suppν : ν.support ⊆ Icc (1 / 2) 2) (mass_one : ∫ x in Ioi (0 : ℝ), ν x / x = 1) {κ : ℝ} (hκ : 0 < κ) (hκ1 : κ < 1) {ε η : ℝ} (hη : 0 < η) (hηε : η < ε) (hηb : η ≤ (1 - b) / 2) (hε1 : ε ≤ 1 - b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℝ, 1 ≤ N → ∀ τ : ℝ, ‖(∑' n : ℕ, (μ n : ℂ) * (n : ℂ) ^ (-wB b ε τ) * (Smooth1 ν κ (n / N) : ℂ)) - LeanClassics.MertensRH.G (wB b ε τ)‖ ≤ C * N ^ (-(ε - η)) * (1 + |τ|) ^ (1 / 8 : ℝ) := smoothed_G_eta hH hb₀ hb₁ diffν νpos suppν mass_one hκ hκ1 hη hηε hηb hε1
example {ν : ℝ → ℝ} {b : ℝ} (hH : ZeroFreeRight b) (hb₀ : 1 / 2 ≤ b) (hb₁ : b < 1) (diffν : ContDiff ℝ 1 ν) (νpos : ∀ x > 0, 0 ≤ ν x) (suppν : ν.support ⊆ Icc (1 / 2) 2) (mass_one : ∫ x in Ioi (0 : ℝ), ν x / x = 1) {κ : ℝ} (hκ : 0 < κ) (hκ1 : κ < 1) {η : ℝ} (hη : 0 < η) (hηb : η ≤ (1 - b) / 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℝ, 1 ≤ N → ‖∑' n : ℕ, (μ n : ℂ) * (n : ℂ) ^ (-(1 : ℂ)) * (Smooth1 ν κ (n / N) : ℂ)‖ ≤ C * N ^ (-(1 - b - η)) := smoothed_mobius_one_eta hH hb₀ hb₁ diffν νpos suppν mass_one hκ hκ1 hη hηb
example (H : LiuHalfPlane) {σ : ℝ} (hbσ : bLiu < σ) (hσ1 : σ < 1) {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ M : ℕ, 1 ≤ M → ∃ c : Fin M → ℂ, ∑ k : Fin M, c k * ((1 / ((k : ℝ) + 1) : ℝ) : ℂ) = 0 ∧ ∫ x in Ioc (0 : ℝ) 1, ‖1 - ∑ k : Fin M, c k * ((Int.fract ((1 / ((k : ℝ) + 1)) / x) : ℝ) : ℂ)‖ ^ 2 * x ^ (2 * σ - 1) ≤ C * (M : ℝ) ^ (-(2 * (σ - bLiu) - η)) := nymanWeighted_rate_sharp_of_liu H hbσ hσ1 hη
example (H : OAIQuasiRH) {σ : ℝ} (hbσ : 7 / 8 < σ) (hσ1 : σ < 1) {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ M : ℕ, 1 ≤ M → ∃ c : Fin M → ℂ, ∑ k : Fin M, c k * ((1 / ((k : ℝ) + 1) : ℝ) : ℂ) = 0 ∧ ∫ x in Ioc (0 : ℝ) 1, ‖1 - ∑ k : Fin M, c k * ((Int.fract ((1 / ((k : ℝ) + 1)) / x) : ℝ) : ℂ)‖ ^ 2 * x ^ (2 * σ - 1) ≤ C * (M : ℝ) ^ (-(2 * (σ - 7 / 8) - η)) := nymanWeighted_rate_sharp_of_oai H hbσ hσ1 hη
-- the old exponent σ − b follows (sanity: the new statement is at least as strong at η = σ − b)
example {b : ℝ} (hH : ZeroFreeRight b) (hb₀ : 1 / 2 ≤ b) (hb₁ : b < 1) {σ : ℝ} (hbσ : b < σ) (hσ1 : σ < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ M : ℕ, 1 ≤ M → ∃ c : Fin M → ℂ, ∑ k : Fin M, c k * ((1 / ((k : ℝ) + 1) : ℝ) : ℂ) = 0 ∧ ∫ x in Ioc (0 : ℝ) 1, ‖1 - ∑ k : Fin M, c k * ((Int.fract ((1 / ((k : ℝ) + 1)) / x) : ℝ) : ℂ)‖ ^ 2 * x ^ (2 * σ - 1) ≤ C * (M : ℝ) ^ (-(2 * (σ - b) - (σ - b))) := nymanWeighted_rate_sharp hH hb₀ hb₁ hbσ hσ1 (by linarith)
