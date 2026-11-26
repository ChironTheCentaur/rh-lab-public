import LeanClassics.Levinson
-- Control for Levinson: every line marked FAIL must fail (pinned in controls/plant_levinson.sh); the positive
-- controls after them must not. Each is a near miss.
open Zeta23 LeanClassics.Levinson

-- 1. a proportion above 2/3 (zeta23 gives only 2/3 − ε)
example : ∃ κ : ℝ, 2 / 3 < κ ∧ ∃ T₀ : ℝ, ∀ T ≥ T₀, κ * (Ncount 0 T : ℝ) ≤ N0star 0 T := conrey_more_than_two_fifths -- FAIL
-- 2. one third for simple zeros, from the theorem about N₀* (wrong count)
example : ∃ κ : ℝ, 1 / 3 < κ ∧ ∃ T₀ : ℝ, ∀ T ≥ T₀, κ * (Ncount 0 T : ℝ) ≤ N0simple 0 T := levinson_more_than_one_third -- FAIL
-- 3. the inequality the wrong way round
example : ∃ κ : ℝ, 1 / 3 < κ ∧ ∃ T₀ : ℝ, ∀ T ≥ T₀, (N0star 0 T : ℝ) ≤ κ * (Ncount 0 T : ℝ) := levinson_more_than_one_third -- FAIL
-- 4. for every T rather than all large T
example : ∃ κ : ℝ, 2 / 5 < κ ∧ ∀ T : ℝ, κ * (Ncount 0 T : ℝ) ≤ N0simple 0 T := more_than_two_fifths_simple -- FAIL
-- 5. every proportion κ > 2/5 rather than some
example : ∀ κ : ℝ, 2 / 5 < κ → ∃ T₀ : ℝ, ∀ T ≥ T₀, κ * (Ncount 0 T : ℝ) ≤ N0simple 0 T := more_than_two_fifths_simple -- FAIL
-- 6. dyadic windows (T, 2T] in place of (0, T]
example : ∃ κ : ℝ, 2 / 5 < κ ∧ ∃ T₀ : ℝ, ∀ T ≥ T₀, κ * (Ncount T (2 * T) : ℝ) ≤ N0simple T (2 * T) := more_than_two_fifths_simple -- FAIL

-- Positive controls: the true statements, retyped
example : ∃ κ : ℝ, (1 : ℝ) / 3 < κ ∧ ∃ T₀ : ℝ, ∀ T ≥ T₀, κ * (Ncount 0 T : ℝ) ≤ (N0star 0 T : ℝ) := levinson_more_than_one_third
example : ∃ κ : ℝ, (2 : ℝ) / 5 < κ ∧ ∃ T₀ : ℝ, ∀ T ≥ T₀, κ * (Ncount 0 T : ℝ) ≤ (N0simple 0 T : ℝ) := more_than_two_fifths_simple
example : ∃ κ : ℝ, 1 / 3 < κ ∧ ∃ T₀ : ℝ, ∀ T ≥ T₀, κ * (Ncount 0 T : ℝ) ≤ N0simple 0 T := more_than_one_third_simple
