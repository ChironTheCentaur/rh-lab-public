import LeanClassics.LittlewoodELI3
-- Control for LittlewoodELI3: every line marked FAIL must fail (pinned in controls/plant_littlewood_eli3.sh);
-- the positive controls after them must not.
open Filter LeanClassics.LittlewoodELI LeanClassics.LittlewoodELI2 LeanClassics.LittlewoodELI3 LeanClassics.LittlewoodBigO

-- 1. ELI2 dropped: the lower (lll)² rate claimed under RH alone
example (hRH : RiemannHypothesis) : ∃ c : ℝ, 0 < c ∧ ∃ᶠ t : ℝ in atTop, Chebyshev.psi t < t - c * lll t ^ 2 * √t := exists_psi_lt_rate_sq (by assumption) -- FAIL
-- 2. exponent 2 replaced by 3
example (hE : ELI2) : ∃ c : ℝ, 0 < c ∧ ∃ᶠ t : ℝ in atTop, Chebyshev.psi t < t - c * lll t ^ 3 * √t := exists_psi_lt_rate_sq hE -- FAIL
-- 3. the sharp constant −1/(2π) claimed
example (hE : ELI2) : ∃ᶠ t : ℝ in atTop, Chebyshev.psi t < t - 1 / (2 * Real.pi) * lll t ^ 2 * √t := (exists_psi_lt_rate_sq hE).2.2 -- FAIL
-- 4. the lower-side result used for the upper side
example (hE : ELI2) : ∃ c : ℝ, 0 < c ∧ ∃ᶠ t : ℝ in atTop, t + c * lll t ^ 2 * √t < Chebyshev.psi t := exists_psi_lt_rate_sq hE -- FAIL
-- 5. the lower π − Li claim as an eventual (all large n) statement
example (hE : ELI2) : ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, (Nat.primeCounting n : ℝ) < LeanClassics.PiLiOmegaPM.Li n - c * lll n ^ 2 * √(n : ℝ) / Real.log n := exists_primeCounting_lt_rate_sq_of_ELI2 hE -- FAIL
-- 6. lower core with the upper-side hypothesis
example (hRH : RiemannHypothesis) {A : ℕ} {CE : ℝ} (hCE : 0 < CE) (hfreq : ∃ᶠ T in atTop, ∀ G : Finset ℝ, (∀ g ∈ G, IsOrd T g) → ∀ ℓ : G → ℤ, ℓ ≠ 0 → (∃ k, |ℓ k| ≤ 2 ∧ ∀ i, i ≠ k → |ℓ i| ≤ 1) → CE * Real.exp (-(T ^ A)) ≤ |∑ i, (ℓ i : ℝ) * (i : ℝ)|) {κ : ℝ → ℝ} (hκ0 : ∀ x, 0 ≤ κ x) (hκm : Monotone κ) (hπ : ∀ᶠ n : ℕ in atTop, (Nat.primeCounting n : ℝ) ≤ LeanClassics.PiLiOmegaPM.Li n + κ n * √(n : ℝ) / Real.log n) (hsmall : ∀ M : ℝ, ∀ᶠ T : ℝ in atTop, M + 6 * Real.exp (1 / 2) * κ (Real.exp (Real.exp (T ^ (A + 4)))) < (Real.log T - Real.log (4 * Real.pi)) ^ 2 / (20 * Real.pi)) : False := false_of_rate_gen_lower hRH hCE hfreq hκ0 hκm hπ hsmall -- FAIL
-- 7. the RH-false lower Ω claimed at exponent 1/2
example (h : ¬RiemannHypothesis) : ∀ c : ℝ, ∃ᶠ n : ℕ in atTop, Chebyshev.psi n - n < -(c * (n : ℝ) ^ ((1 : ℝ) / 2)) := (psi_omega_minus_of_not_RH h).2.2 -- FAIL

-- Positive controls: the true statements, retyped
example (hE : ELI2) : ∃ c : ℝ, 0 < c ∧ ∃ᶠ t : ℝ in atTop, Chebyshev.psi t < t - c * lll t ^ 2 * √t := exists_psi_lt_rate_sq hE
example (hE : ELI2) : ∃ c : ℝ, 0 < c ∧ ∃ᶠ t : ℝ in atTop, Chebyshev.theta t < t - c * lll t ^ 2 * √t := exists_theta_lt_rate_sq hE
example (hE : ELI2) : ∃ c : ℝ, 0 < c ∧ ∃ᶠ n : ℕ in atTop, (Nat.primeCounting n : ℝ) < LeanClassics.PiLiOmegaPM.Li n - c * lll n ^ 2 * √(n : ℝ) / Real.log n := exists_primeCounting_lt_rate_sq_of_ELI2 hE
example (hE : ELI2) : ∃ c : ℝ, 0 < c ∧ (∃ᶠ t : ℝ in atTop, t + c * lll t ^ 2 * √t < Chebyshev.psi t) ∧ (∃ᶠ t : ℝ in atTop, Chebyshev.psi t < t - c * lll t ^ 2 * √t) := psi_sub_rate_sq_omega_pm hE
example (hE : ELI2) : ∃ c : ℝ, 0 < c ∧ (∃ᶠ t : ℝ in atTop, t + c * lll t ^ 2 * √t < Chebyshev.theta t) ∧ (∃ᶠ t : ℝ in atTop, Chebyshev.theta t < t - c * lll t ^ 2 * √t) := theta_sub_rate_sq_omega_pm hE
