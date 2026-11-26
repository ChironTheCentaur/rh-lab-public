import LeanClassics.InghamZeroSum
-- Control for InghamZeroSum: every example before "Positive controls" MUST fail (lines pinned in
-- controls/plant_inghamzerosum.sh); the positive controls after it MUST NOT.
open Complex LeanClassics.InghamZeroSum Zeta23

-- 1. translation with the wrong sign in the phase
example (f : ℝ → ℂ) (c : ℝ) (z : ℂ) : paperFT f z = cexp (-(I * z * c)) * paperFT (fun v => f (v + c)) z := paperFT_shift f c z
-- 2. norm of the phase with the wrong sign
example (z : ℂ) (c : ℝ) : ‖cexp (I * z * c)‖ = Real.exp (z.im * c) := norm_phase z c
-- 3. exponent with c in place of c + r
example {c r : ℝ} (hrc : r ≤ c) (ρ : ℂ) : -(gammaOf ρ).im * c + |(gammaOf ρ).im| * r ≤ max (ρ.re - 1 / 2) 0 * c := exp_factor_le hrc ρ
-- 4. exponent without the support condition r ≤ c
example {c r : ℝ} (ρ : ℂ) : -(gammaOf ρ).im * c + |(gammaOf ρ).im| * r ≤ max (ρ.re - 1 / 2) 0 * (c + r) := exp_factor_le le_rfl ρ
-- 5. gammaOf's imaginary part with the sign flipped
example (ρ : ℂ) : (gammaOf ρ).im = ρ.re - 1 / 2 := gammaOf_im ρ
-- 6. the weight with |β − 1/2| replaced by β − 1/2 for every zero (no max)
example (Λ T : ℝ) (ρ : ℂ) : wOff Λ T ρ = Real.exp ((ρ.re - 1 / 2) * Λ) * (T ^ 2 / (T ^ 2 + ρ.im ^ 2)) := rfl

-- Positive controls: the true statements, retyped, are accepted.
example (f : ℝ → ℂ) (c : ℝ) (z : ℂ) : paperFT f z = cexp (I * z * c) * paperFT (fun v => f (v + c)) z := paperFT_shift f c z
example (z : ℂ) (c : ℝ) : ‖cexp (I * z * c)‖ = Real.exp (-z.im * c) := norm_phase z c
example {c r : ℝ} (hrc : r ≤ c) (ρ : ℂ) : -(gammaOf ρ).im * c + |(gammaOf ρ).im| * r ≤ max (ρ.re - 1 / 2) 0 * (c + r) := exp_factor_le hrc ρ
example (ρ : ℂ) : (gammaOf ρ).im = 1 / 2 - ρ.re := gammaOf_im ρ
example (Λ T : ℝ) (ρ : ℂ) : wOff Λ T ρ = Real.exp (max (ρ.re - 1 / 2) 0 * Λ) * (T ^ 2 / (T ^ 2 + ρ.im ^ 2)) := rfl
