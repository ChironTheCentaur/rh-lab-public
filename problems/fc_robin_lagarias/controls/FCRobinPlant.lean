import FCRobinLagarias.Robin
-- Control for FCRobinLagarias.Robin (formal-conjectures' robin_criterion): every example before "Positive controls"
-- MUST fail (lines pinned in controls/plant_fc_robin.sh, a set comparison); the positive controls MUST NOT.
open Real
open scoped ArithmeticFunction.sigma
open LeanClassics.FCRH.RiemannHypothesis

-- 1. cutoff 5039 instead of 5040 (5040 itself is an exception)
example : RiemannHypothesis ↔ ∀ n > 5039, σ 1 n < (exp eulerMascheroniConstant) * n * log (log n) := robin_criterion
-- 2. ≤ instead of <
example : RiemannHypothesis ↔ ∀ n > 5040, σ 1 n ≤ (exp eulerMascheroniConstant) * n * log (log n) := robin_criterion
-- 3. e^γ dropped
example : RiemannHypothesis ↔ ∀ n > 5040, σ 1 n < n * log (log n) := robin_criterion
-- 4. log instead of log log
example : RiemannHypothesis ↔ ∀ n > 5040, σ 1 n < (exp eulerMascheroniConstant) * n * log n := robin_criterion
-- 5. σ 0 (number of divisors) instead of σ 1
example : RiemannHypothesis ↔ ∀ n > 5040, σ 0 n < (exp eulerMascheroniConstant) * n * log (log n) := robin_criterion
-- 6. False in place of RH
example : False ↔ ∀ n > 5040, σ 1 n < (exp eulerMascheroniConstant) * n * log (log n) := robin_criterion

-- Positive controls: the true statement retyped, and Robin1984's form
example : RiemannHypothesis ↔ ∀ n > 5040, σ 1 n < (exp eulerMascheroniConstant) * n * log (log n) := robin_criterion
example : RiemannHypothesis ↔ ∀ n : ℕ, 5040 < n →
    ((ArithmeticFunction.sigma 1 n : ℕ) : ℝ) < Real.exp eulerMascheroniConstant * n * Real.log (Real.log n) :=
  robin_criterion
