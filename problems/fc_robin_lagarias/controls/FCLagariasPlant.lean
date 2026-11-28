import FCRobinLagarias.Lagarias
-- Control for FCRobinLagarias.Lagarias (formal-conjectures' lagarias_criterion): every example before "Positive
-- controls" MUST fail (lines pinned in controls/plant_fc_lagarias.sh, a set comparison); the positive controls MUST NOT.
open Real
open scoped ArithmeticFunction.sigma
open LeanClassics.FCRH.RiemannHypothesis

-- 1. n > 0 instead of n > 1 (n = 1 is the equality case)
example : RiemannHypothesis ↔ ∀ n > 0, σ 1 n < harmonic n + exp (harmonic n) * log (harmonic n) := lagarias_criterion
-- 2. ≤ instead of <
example : RiemannHypothesis ↔ ∀ n > 1, σ 1 n ≤ harmonic n + exp (harmonic n) * log (harmonic n) := lagarias_criterion
-- 3. exp dropped
example : RiemannHypothesis ↔ ∀ n > 1, σ 1 n < harmonic n + harmonic n * log (harmonic n) := lagarias_criterion
-- 4. log dropped
example : RiemannHypothesis ↔ ∀ n > 1, σ 1 n < harmonic n + exp (harmonic n) := lagarias_criterion
-- 5. σ 0 (number of divisors) instead of σ 1
example : RiemannHypothesis ↔ ∀ n > 1, σ 0 n < harmonic n + exp (harmonic n) * log (harmonic n) := lagarias_criterion
-- 6. False in place of RH
example : False ↔ ∀ n > 1, σ 1 n < harmonic n + exp (harmonic n) * log (harmonic n) := lagarias_criterion

-- Positive controls: the true statement retyped, and the casts written out
example : RiemannHypothesis ↔ ∀ n > 1, σ 1 n < harmonic n + exp (harmonic n) * log (harmonic n) := lagarias_criterion
example : RiemannHypothesis ↔ ∀ n : ℕ, 1 < n →
    ((ArithmeticFunction.sigma 1 n : ℕ) : ℝ) <
      ((harmonic n : ℚ) : ℝ) + Real.exp ((harmonic n : ℚ) : ℝ) * Real.log ((harmonic n : ℚ) : ℝ) :=
  lagarias_criterion
