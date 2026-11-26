import LeanClassics.PrimeGapsInghamGlue
-- Control for PrimeGapsInghamGlue: every example before "Positive controls" MUST fail (lines pinned in
-- controls/plant_primegapsinghamglue.sh); the positive controls after it MUST NOT.
open Filter LeanClassics.SBMGen LeanClassics.PrimeGapsInghamGlue

-- 1. Liu at the exponent 2/3 itself
example (H : LeanClassics.QuasiRH.LiuHalfPlane) {θ : ℝ} (hθ : 2 / 3 ≤ θ) : ∀ᶠ x : ℝ in atTop, ∃ p : ℕ, p.Prime ∧ x < p ∧ (p : ℝ) ≤ x + x ^ θ := prime_two_thirds_of_liu H hθ
-- 2. 7/8 with no hypothesis
example {θ : ℝ} (hθ : 2 / 3 < θ) : ∀ᶠ x : ℝ in atTop, ∃ p : ℕ, p.Prime ∧ x < p ∧ (p : ℝ) ≤ x + x ^ θ := prime_two_thirds_of_oai hθ
-- 3. RH, half the interval
example (hRH : RiemannHypothesis) {θ : ℝ} (hθ : 2 / 3 < θ) : ∀ᶠ x : ℝ in atTop, ∃ p : ℕ, p.Prime ∧ x < p ∧ (p : ℝ) ≤ x + x ^ θ / 2 := prime_two_thirds_of_riemannHypothesis hRH hθ

-- Positive controls: the true statements, retyped, are accepted.
example (H : LeanClassics.QuasiRH.LiuHalfPlane) {θ : ℝ} (hθ : 2 / 3 < θ) : ∀ᶠ x : ℝ in atTop, ∃ p : ℕ, p.Prime ∧ x < p ∧ (p : ℝ) ≤ x + x ^ θ := prime_two_thirds_of_liu H hθ
example (H : LeanClassics.QuasiRH.OAIQuasiRH) {θ : ℝ} (hθ : 2 / 3 < θ) : ∀ᶠ x : ℝ in atTop, ∃ p : ℕ, p.Prime ∧ x < p ∧ (p : ℝ) ≤ x + x ^ θ := prime_two_thirds_of_oai H hθ
example (hRH : RiemannHypothesis) {θ : ℝ} (hθ : 2 / 3 < θ) : ∀ᶠ x : ℝ in atTop, ∃ p : ℕ, p.Prime ∧ x < p ∧ (p : ℝ) ≤ x + x ^ θ := prime_two_thirds_of_riemannHypothesis hRH hθ
