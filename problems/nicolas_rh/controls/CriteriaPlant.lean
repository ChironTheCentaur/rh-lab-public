import NicolasRH.Criteria
open Real NicolasRH NicolasRH.Criteria
open ArithmeticFunction (sigma)
-- PLANTED: each example states a mutated claim and must FAIL; errors expected at lines {8, 12, 16, 20, 22}.
-- 1. Lagarias with a strict inequality (false at n = 1: σ(1) = 1 = H(1) + e·log 1)
example : RiemannHypothesis ↔ ∀ n : ℕ, 1 ≤ n →
    (sigma 1 n : ℝ) < harmonic n + exp (harmonic n) * log (harmonic n) :=
  riemannHypothesis_iff_lagariasStatement
-- 2. Robin's cutoff lowered to 2520 (false: σ(5040) ≥ e^γ 5040 log log 5040, `not_robinIneq_5040`)
example : RiemannHypothesis ↔ ∀ n : ℕ, 2520 < n →
    (sigma 1 n : ℝ) < exp eulerMascheroniConstant * n * log (log n) :=
  riemannHypothesis_iff_robinStatement
-- 3. the definitional bridge with Robin's `<` weakened to `≤` (must not unfold to Robin1984's)
example : (∀ n : ℕ, 5040 < n → (sigma 1 n : ℝ) ≤ exp eulerMascheroniConstant * n * log (log n)) ↔
    Robin1984.Core.NativeRobinInequalityAll :=
  Iff.rfl
-- 4. the definitional bridge with `σ` replaced by `σ₀` (number of divisors)
example : (∀ n : ℕ, 1 ≤ n → (sigma 0 n : ℝ) ≤ harmonic n + exp (harmonic n) * log (harmonic n)) ↔
    Robin1984.LagariasElementaryCriterion :=
  Iff.rfl
-- 5. the criterion with the sides swapped in sign
example : RiemannHypothesis ↔ ¬ LagariasStatement := riemannHypothesis_iff_lagariasStatement
