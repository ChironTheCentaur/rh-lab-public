import LeanClassics.NicolasOmega
-- Control for the NicolasOmega batch: this file MUST fail with four errors, one per wrong statement.
-- Each states a near miss of a proved theorem and tries to close it with that theorem.
open Real Filter Topology LeanClassics.Nicolas LeanClassics.NicolasOmega

-- 1. the upper bound reversed
example {x : ℝ} (hx : 1 < x) (hθ : 1 < Chebyshev.theta x) :
    -mertensError x ≤ log (nicolasFunction x) := log_nicolasFunction_le hx hθ

-- 2. the sandwich with constant 9 instead of 10
example {x : ℝ} (hx : 3 ≤ x) (hθx : |Chebyshev.theta x / x - 1| ≤ 1 / 4) :
    |log (nicolasFunction x) + mertensError x| ≤ 9 * (Chebyshev.theta x / x - 1) ^ 2 :=
  abs_log_nicolasFunction_add_le hx hθx

-- 3. the transfer at the boundary b = 2a (the hypothesis is strict)
example {a b c C : ℝ} (hc : 0 < c) (hab : b ≤ 2 * a)
    (hθ : ∀ᶠ x : ℝ in atTop, |Chebyshev.theta x / x - 1| ≤ C * x ^ (-a))
    (hD : ∃ᶠ x : ℝ in atTop, mertensError x ≤ -(c * x ^ (-b))) :
    ∃ᶠ k : ℕ in atTop, ¬ NicolasIneq k := frequently_not_nicolasIneq hc hab hθ hD

-- 4. the easy direction with the wrong conclusion (failures instead of successes)
example (hD : ∃ᶠ x : ℝ in atTop, 0 < mertensError x) : ∃ᶠ k : ℕ in atTop, ¬ NicolasIneq k :=
  frequently_nicolasIneq hD
