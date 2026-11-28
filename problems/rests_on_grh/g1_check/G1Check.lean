import LeanClassics

open Filter Topology Asymptotics Complex

namespace G1Check

section
open LeanClassics.PiLiIngham
open LeanClassics.PiLiOmegaPM (Li)
theorem frequently_Li_add_lt_primeCounting_free (a : ℝ) :
    ∃ᶠ n : ℕ in atTop, Li n + a < Nat.primeCounting n :=
  (LeanClassics.PiLiIngham.primeCounting_sub_Li_add_sign_changes a).1

theorem frequently_Li_lt_primeCounting_free :
    ∃ᶠ n : ℕ in atTop, Li n < Nat.primeCounting n :=
  LeanClassics.PiLiIngham.primeCounting_sub_Li_sign_changes.1

end

section
open LeanClassics.PiLiSqrt
open LeanClassics.PiLiOmegaPM (Li)
theorem frequently_Li_add_sqrt_lt_primeCounting_free (K : ℝ) :
    ∃ᶠ n : ℕ in atTop, Li n + K * √(n : ℝ) / Real.log n < Nat.primeCounting n :=
  (LeanClassics.PiLiSqrt.primeCounting_sub_Li_sqrt_omega_pm K).1

theorem frequently_primeCounting_lt_Li_sub_sqrt_free (K : ℝ) :
    ∃ᶠ n : ℕ in atTop, (Nat.primeCounting n : ℝ) < Li n - K * √(n : ℝ) / Real.log n :=
  (LeanClassics.PiLiSqrt.primeCounting_sub_Li_sqrt_omega_pm K).2

end

section
open LeanClassics.PiLiRate
open LeanClassics.PiLiOmegaPM (Li)
theorem frequently_rate_free :
    ∃ᶠ n : ℕ in atTop, Li n + κc n * √(n : ℝ) / Real.log n < Nat.primeCounting n :=
  LeanClassics.PiLiRate.frequently_rate

end

section
open LeanClassics.PiLiRateLower
open LeanClassics.PiLiOmegaPM (Li)
open LeanClassics.PiLiRate (κc)
theorem frequently_rate_lower_free :
    ∃ᶠ n : ℕ in atTop, (Nat.primeCounting n : ℝ) < Li n - κc n * √(n : ℝ) / Real.log n :=
  LeanClassics.PiLiRateLower.frequently_rate_lower

end

section
open LeanClassics.LittlewoodELI LeanClassics.LittlewoodELI2
open LeanClassics.LittlewoodBigO (lll)
theorem exists_theta_gt_rate_sq_free (hE : ELI2) :
    ∃ c : ℝ, 0 < c ∧ ∃ᶠ t : ℝ in atTop, t + c * lll t ^ 2 * √t < Chebyshev.theta t :=
  LeanClassics.LittlewoodELI2.exists_theta_gt_rate_sq hE

end

section
open LeanClassics.LittlewoodELI LeanClassics.LittlewoodELI2 LeanClassics.LittlewoodELI3
open LeanClassics.LittlewoodBigO (lll)
theorem exists_theta_lt_rate_sq_free (hE : ELI2) :
    ∃ c : ℝ, 0 < c ∧ ∃ᶠ t : ℝ in atTop, Chebyshev.theta t < t - c * lll t ^ 2 * √t :=
  LeanClassics.LittlewoodELI3.exists_theta_lt_rate_sq hE

end

section
open LeanClassics.LittlewoodELI LeanClassics.LittlewoodELI2 LeanClassics.SharpLittlewood Real
open LeanClassics.LittlewoodBigO (lll)
theorem theta_gt_rate_sq_sharp_free {A : ℕ} (hE : ELI2At A) {c : ℝ}
    (hc0 : 0 ≤ c) (hc : c < 1 / (4 * π * ((max A 2 : ℕ) : ℝ) ^ 2)) :
    ∃ᶠ t : ℝ in atTop, t + c * lll t ^ 2 * √t < Chebyshev.theta t :=
  LeanClassics.SharpLittlewood.theta_gt_rate_sq_sharp hE hc0 hc

end

end G1Check
#print axioms G1Check.frequently_Li_add_lt_primeCounting_free
#print axioms G1Check.frequently_Li_lt_primeCounting_free
#print axioms G1Check.frequently_Li_add_sqrt_lt_primeCounting_free
#print axioms G1Check.frequently_primeCounting_lt_Li_sub_sqrt_free
#print axioms G1Check.frequently_rate_free
#print axioms G1Check.frequently_rate_lower_free
#print axioms G1Check.exists_theta_gt_rate_sq_free
#print axioms G1Check.exists_theta_lt_rate_sq_free
#print axioms G1Check.theta_gt_rate_sq_sharp_free
