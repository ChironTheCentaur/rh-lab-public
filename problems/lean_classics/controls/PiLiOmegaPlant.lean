import LeanClassics.PiLiOmegaPM
-- Control for PiLiOmega / PiLiOmegaPM: every line marked FAIL must fail (pinned in controls/plant_pi_li_omega.sh);
-- the positive controls after them must not. Each is a near miss.
open Filter LeanClassics.PiLiOmega LeanClassics.PiLiOmegaPM LeanClassics.SBMGen

-- 1. the upper-bound criterion at θ = 1/2 (the √n log n from Π − π is not O(n^{1/2}))
example {θ C : ℝ} {N₀ : ℕ} (hθ0 : 1 / 2 ≤ θ) (hθ : θ < 1) (h : ∀ n, N₀ ≤ n → (Nat.primeCounting n : ℝ) - Li n ≤ C * (n : ℝ) ^ θ) {s : ℂ} (hs : θ < s.re) : riemannZeta s ≠ 0 := riemannZeta_ne_zero_of_upper hθ0 hθ h hs -- FAIL
-- 2. Ω₊ from any zero, without Re ρ > 1/2
example {ρ : ℂ} (hρ : riemannZeta ρ = 0) {θ : ℝ} (hθ : θ < ρ.re) (c : ℝ) : ∃ᶠ n : ℕ in atTop, c * (n : ℝ) ^ θ < (Nat.primeCounting n : ℝ) - Li n := primeCounting_sub_Li_omega_plus_of_zero hρ hθ c -- FAIL
-- 3. Ω₋ at θ = Re ρ
example {ρ : ℂ} (hρ : riemannZeta ρ = 0) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ : θ ≤ ρ.re) (c : ℝ) : ∃ᶠ n : ℕ in atTop, (Nat.primeCounting n : ℝ) - Li n < -(c * (n : ℝ) ^ θ) := primeCounting_sub_Li_omega_minus_of_zero hρ hθ0 hθ c -- FAIL
-- 4. π(n) > Li(n) infinitely often claimed unconditionally (Littlewood's RH-true half is not proved)
example : ∃ᶠ n : ℕ in atTop, Li n < Nat.primeCounting n := primeCounting_lt_Li_frequently -- FAIL
-- 5. the upper b-form for every b (it needs b ≥ 1/2)
example (b : ℝ) (h : ∀ δ > 0, ∃ C : ℝ, ∃ N₀ : ℕ, ∀ n, N₀ ≤ n → (Nat.primeCounting n : ℝ) - Li n ≤ C * (n : ℝ) ^ (b + δ)) : ZeroFreeRight b := zeroFreeRight_of_upper b h -- FAIL
-- 6. Landau's bound with ε = 0 (no information)
example {θ c : ℝ} {N₀ : ℕ} (hθ0 : 0 ≤ θ) (hθ : θ < 1) (h : ∀ n, N₀ ≤ n → 0 ≤ c * (n : ℝ) ^ θ + 0 * (Pi n - S n)) {s : ℂ} (hs : θ < s.re) : riemannZeta s ≠ 0 := riemannZeta_ne_zero_of_bound (by norm_num) hθ0 hθ h hs -- FAIL
-- 7. the lower-bound criterion concluding on Re s = θ
example {θ C : ℝ} {N₀ : ℕ} (hθ0 : 0 ≤ θ) (hθ : θ < 1) (h : ∀ n, N₀ ≤ n → -(C * (n : ℝ) ^ θ) ≤ Nat.primeCounting n - Li n) {s : ℂ} (hs : θ ≤ s.re) : riemannZeta s ≠ 0 := riemannZeta_ne_zero_of_lower hθ0 hθ h hs -- FAIL
-- 8. the RH-false sign change claimed with θ = 1/2 exponent for Ω₊ (it is only some θ > 1/2)
example (h : ¬ RiemannHypothesis) : ∀ c : ℝ, ∃ᶠ n : ℕ in atTop, c * (n : ℝ) ^ (1 / 2 : ℝ) < (Nat.primeCounting n : ℝ) - Li n := (primeCounting_sub_Li_omega_pm_of_not_RH h).2 -- FAIL

-- Positive controls: the true statements, retyped
example {θ C : ℝ} {N₀ : ℕ} (hθ0 : 1 / 2 < θ) (hθ : θ < 1) (h : ∀ n, N₀ ≤ n → (Nat.primeCounting n : ℝ) - Li n ≤ C * (n : ℝ) ^ θ) {s : ℂ} (hs : θ < s.re) : riemannZeta s ≠ 0 := riemannZeta_ne_zero_of_upper hθ0 hθ h hs
example {ρ : ℂ} (hρ : riemannZeta ρ = 0) (hρ2 : 1 / 2 < ρ.re) {θ : ℝ} (hθ : θ < ρ.re) (c : ℝ) : ∃ᶠ n : ℕ in atTop, c * (n : ℝ) ^ θ < (Nat.primeCounting n : ℝ) - Li n := primeCounting_sub_Li_omega_plus_of_zero hρ hρ2 hθ c
example : ∃ᶠ n : ℕ in atTop, (Nat.primeCounting n : ℝ) < Li n := primeCounting_lt_Li_frequently
example (b : ℝ) (hb : 1 / 2 ≤ b) (h : ∀ δ > 0, ∃ C : ℝ, ∃ N₀ : ℕ, ∀ n, N₀ ≤ n → (Nat.primeCounting n : ℝ) - Li n ≤ C * (n : ℝ) ^ (b + δ)) : ZeroFreeRight b := zeroFreeRight_of_upper b hb h
example (b : ℝ) (h : ∀ δ > 0, ∃ C : ℝ, ∃ N₀ : ℕ, ∀ n, N₀ ≤ n → -(C * (n : ℝ) ^ (b + δ)) ≤ Nat.primeCounting n - Li n) : ZeroFreeRight b := zeroFreeRight_of_lower b h
example (h : ¬ RiemannHypothesis) : (∃ᶠ n : ℕ in atTop, Li n < Nat.primeCounting n) ∧ (∃ᶠ n : ℕ in atTop, (Nat.primeCounting n : ℝ) < Li n) := primeCounting_sub_Li_sign_change_of_not_RH h
