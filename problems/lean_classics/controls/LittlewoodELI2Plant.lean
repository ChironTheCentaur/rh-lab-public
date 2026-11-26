import LeanClassics.LittlewoodELI2
-- Control for LittlewoodELI2: every line marked FAIL must fail (pinned in controls/plant_littlewood_eli2.sh);
-- the positive controls after them must not.
open Filter LeanClassics.LittlewoodELI LeanClassics.LittlewoodELI2 LeanClassics.LittlewoodBigO

-- 1. ELI2 dropped: the (lll)² rate claimed under RH alone
example (hRH : RiemannHypothesis) : ∃ c : ℝ, 0 < c ∧ ∃ᶠ t : ℝ in atTop, t + c * lll t ^ 2 * √t < Chebyshev.psi t := exists_psi_gt_rate_sq (by assumption) -- FAIL
-- 2. exponent 2 replaced by 3
example (hE : ELI2) : ∃ c : ℝ, 0 < c ∧ ∃ᶠ t : ℝ in atTop, t + c * lll t ^ 3 * √t < Chebyshev.psi t := exists_psi_gt_rate_sq hE -- FAIL
-- 3. the sharp Montgomery–Monach constant 1/(2π) claimed
example (hE : ELI2) : ∃ᶠ t : ℝ in atTop, t + 1 / (2 * Real.pi) * lll t ^ 2 * √t < Chebyshev.psi t := (exists_psi_gt_rate_sq hE).2.2 -- FAIL
-- 4. the lower side claimed (only the upper side is proved)
example (hE : ELI2) : ∃ c : ℝ, 0 < c ∧ ∃ᶠ t : ℝ in atTop, Chebyshev.psi t < t - c * lll t ^ 2 * √t := exists_psi_gt_rate_sq hE -- FAIL
-- 5. growth lemma with the coefficient condition weakened to 1/(10π)
example (A : ℕ) {a b : ℝ} (hsm : 6 * Real.exp (1 / 2) * a * ((A : ℝ) + 4) ^ 2 < 1 / (10 * Real.pi)) (M : ℝ) : ∀ᶠ T : ℝ in atTop, M + 6 * Real.exp (1 / 2) * κsq a b (Real.exp (Real.exp (T ^ (A + 4)))) < (Real.log T - Real.log (4 * Real.pi)) ^ 2 / (20 * Real.pi) := small_κsq A hsm M -- FAIL
-- 6. transfer without monotonicity of the coefficient
example {κ : ℝ → ℝ} (hκ0 : ∀ x, 0 ≤ κ x) (hθ : ∀ᶠ t : ℝ in atTop, Chebyshev.theta t - t ≤ κ t * √t) : ∀ᶠ n : ℕ in atTop, (Nat.primeCounting n : ℝ) ≤ LeanClassics.PiLiOmegaPM.Li n + (5 * κ n + 1) * √(n : ℝ) / Real.log n := theta_le_rate_transfer_gen hκ0 (by assumption) hθ -- FAIL
-- 7. the RH-false Ω claimed at exponent 1/2
example (h : ¬RiemannHypothesis) : ∀ c : ℝ, ∃ᶠ n : ℕ in atTop, c * (n : ℝ) ^ ((1 : ℝ) / 2) < Chebyshev.psi n - n := (psi_omega_plus_of_not_RH h).2.2 -- FAIL

-- Positive controls: the true statements, retyped
example (hE : ELI2) : ∃ c : ℝ, 0 < c ∧ ∃ᶠ t : ℝ in atTop, t + c * lll t ^ 2 * √t < Chebyshev.psi t := exists_psi_gt_rate_sq hE
example (hE : ELI2) : ∃ c : ℝ, 0 < c ∧ ∃ᶠ t : ℝ in atTop, t + c * lll t ^ 2 * √t < Chebyshev.theta t := exists_theta_gt_rate_sq hE
example (hE : ELI2) : ∃ c : ℝ, 0 < c ∧ ∃ᶠ n : ℕ in atTop, LeanClassics.PiLiOmegaPM.Li n + c * lll n ^ 2 * √(n : ℝ) / Real.log n < (Nat.primeCounting n : ℝ) := exists_primeCounting_gt_rate_sq_of_ELI2 hE
example (hE : ELI) : ∃ c : ℝ, 0 < c ∧ ∃ᶠ t : ℝ in atTop, t + c * lll t ^ 2 * √t < Chebyshev.psi t := exists_psi_gt_rate_sq_of_ELI hE
example (h : ¬RiemannHypothesis) : ∃ θ : ℝ, 1 / 2 < θ ∧ ∀ c : ℝ, ∃ᶠ n : ℕ in atTop, c * (n : ℝ) ^ θ < Chebyshev.psi n - n := psi_omega_plus_of_not_RH h
