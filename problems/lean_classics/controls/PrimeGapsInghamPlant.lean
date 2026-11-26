import LeanClassics.PrimeGapsIngham
-- Control for PrimeGapsIngham: every example before "Positive controls" MUST fail (lines pinned in
-- controls/plant_primegapsingham.sh); the positive controls after it MUST NOT.
open Filter LeanClassics.SBMGen LeanClassics.PrimeGapsIngham

-- 1. the exponent 2/3 itself
example {b : ℝ} (hb : ZeroFreeRight b) (hb1 : b < 1) {θ : ℝ} (hθ : 2 / 3 ≤ θ) : ∀ᶠ x : ℝ in atTop, ∃ p : ℕ, p.Prime ∧ x < p ∧ (p : ℝ) ≤ x + x ^ θ := exists_prime_between_of_zeroFreeRight_density hb hb1 hθ
-- 2. no half-plane: b = 1 allowed
example {b : ℝ} (hb : ZeroFreeRight b) (hb1 : b ≤ 1) {θ : ℝ} (hθ : 2 / 3 < θ) : ∀ᶠ x : ℝ in atTop, ∃ p : ℕ, p.Prime ∧ x < p ∧ (p : ℝ) ≤ x + x ^ θ := exists_prime_between_of_zeroFreeRight_density hb hb1 hθ
-- 3. half the interval
example {b : ℝ} (hb : ZeroFreeRight b) (hb1 : b < 1) {θ : ℝ} (hθ : 2 / 3 < θ) : ∀ᶠ x : ℝ in atTop, ∃ p : ℕ, p.Prime ∧ x < p ∧ (p : ℝ) ≤ x + x ^ θ / 2 := exists_prime_between_of_zeroFreeRight_density hb hb1 hθ
-- 4. the growth lemma at equal exponents
example {K D κ : ℝ} (hD : 0 < D) : ∀ᶠ x : ℝ in atTop, K * (x ^ κ * (Real.log x + 1)) ≤ x ^ κ / D := ev_le hD (le_refl κ)
-- 5. the core case above 3/4
example {b : ℝ} (hb : ZeroFreeRight b) (hb1 : b < 1) : ∀ᶠ x : ℝ in atTop, ∃ p : ℕ, p.Prime ∧ x < p ∧ (p : ℝ) ≤ x + x ^ (4 / 5 : ℝ) := exists_prime_core hb hb1 (by norm_num) (by norm_num)

-- Positive controls: the true statements, retyped, are accepted.
example {b : ℝ} (hb : ZeroFreeRight b) (hb1 : b < 1) {θ : ℝ} (hθ : 2 / 3 < θ) : ∀ᶠ x : ℝ in atTop, ∃ p : ℕ, p.Prime ∧ x < p ∧ (p : ℝ) ≤ x + x ^ θ := exists_prime_between_of_zeroFreeRight_density hb hb1 hθ
example {K D κ μ : ℝ} (hD : 0 < D) (h : κ < μ) : ∀ᶠ x : ℝ in atTop, K * (x ^ κ * (Real.log x + 1)) ≤ x ^ μ / D := ev_le hD h
example {b : ℝ} (hb : ZeroFreeRight b) (hb1 : b < 1) : ∀ᶠ x : ℝ in atTop, ∃ p : ℕ, p.Prime ∧ x < p ∧ (p : ℝ) ≤ x + x ^ (7 / 10 : ℝ) := exists_prime_core hb hb1 (by norm_num) (by norm_num)
