import LeanClassics.PiLiPsiRate
-- Control for PiLiPsiRate (ψ, θ at Littlewood's rate): every line marked FAIL must fail (pinned in
-- controls/plant_pi_li_psi_rate.sh); the positive controls after them must not.
open Filter LeanClassics.PiLiRate LeanClassics.PiLiPsiRate LeanClassics.PiLiOmegaPM

-- 1. the ψ rate with the full coefficient κc (the transfer loses the factor 1/10)
example : ∃ᶠ n : ℕ in atTop, (n : ℝ) + κc n * √(n : ℝ) < Chebyshev.psi n := psi_sub_rate_omega_pm.1 -- FAIL
-- 2. upgraded to "eventually"
example : ∀ᶠ n : ℕ in atTop, (n : ℝ) + κc n / 10 * √(n : ℝ) < Chebyshev.psi n := psi_sub_rate_omega_pm.1 -- FAIL
-- 3. isBigO instead of isLittleO (open: the constant is fixed)
example : ¬ (fun n : ℕ => Chebyshev.psi n - n) =O[atTop] fun n : ℕ => √(n : ℝ) * Real.log (Real.log (Real.log (n : ℝ))) := psi_sub_not_isLittleO_rate -- FAIL
-- 4. the transfer without the "+ 1" for the constants
example {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hθ : ∀ᶠ t : ℝ in atTop, Chebyshev.theta t - t ≤ (a * κc t + b) * √t) : ∀ᶠ n : ℕ in atTop, (Nat.primeCounting n : ℝ) ≤ Li n + (5 * (a * κc n + b)) * √(n : ℝ) / Real.log n := theta_le_rate_transfer ha hb hθ -- FAIL
-- 5. the θ lower side swapped to the upper inequality
example : ∃ᶠ t : ℝ in atTop, t - κc t / 10 * √t < Chebyshev.theta t := theta_sub_rate_omega_pm.2 -- FAIL

-- Positive controls: the true statements, retyped
example : (∃ᶠ n : ℕ in atTop, (n : ℝ) + κc n / 10 * √(n : ℝ) < Chebyshev.psi n) ∧ (∃ᶠ n : ℕ in atTop, Chebyshev.psi n < n - κc n / 10 * √(n : ℝ)) := psi_sub_rate_omega_pm
example : (∃ᶠ t : ℝ in atTop, t + κc t / 10 * √t < Chebyshev.theta t) ∧ (∃ᶠ t : ℝ in atTop, Chebyshev.theta t < t - κc t / 10 * √t) := theta_sub_rate_omega_pm
example : ¬ (fun n : ℕ => Chebyshev.psi n - n) =o[atTop] fun n : ℕ => √(n : ℝ) * Real.log (Real.log (Real.log (n : ℝ))) := psi_sub_not_isLittleO_rate
example {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hθ : ∀ᶠ t : ℝ in atTop, Chebyshev.theta t - t ≤ (a * κc t + b) * √t) : ∀ᶠ n : ℕ in atTop, (Nat.primeCounting n : ℝ) ≤ Li n + (5 * (a * κc n + b) + 1) * √(n : ℝ) / Real.log n := theta_le_rate_transfer ha hb hθ
