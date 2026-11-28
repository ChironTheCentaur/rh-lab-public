import WashingtonYang.Converse
open Real WashingtonYang
-- PLANTED: each example states a mutated claim and must FAIL; errors expected at lines {5, 8, 14, 16}.
-- 1. c₀ divides lcm(1..124): false, 5^3 = 125 does not divide lcm(1..124)
example : c0 ∣ Nat.lcmUpto 124 := by decide +kernel
-- 2. c₀ without the factor 67 (that is the paper's last violator N, not c₀)
example : c0 = 3 ^ 4 * 5 ^ 3 * 7 ^ 2 * 11 * 13 * 17 * 19 * 23 * 29 * 31 * 37 * 41 * 43 * 47 * 53 * 59 * 61 := by
  decide +kernel
-- 3. the odd-part transfer from the weaker hypothesis σ(m) ≤ (2/3) e^γ m log log m
example {L k m : ℕ} (hL : L = 2 ^ k * m) (hm : Odd m) (hc : c0 ≤ m)
    (h : (ArithmeticFunction.sigma 1 m : ℝ) ≤
      2 / 3 * exp eulerMascheroniConstant * (m : ℝ) * log (log (m : ℝ))) :
    Robin1984.Core.NativeRobinInequality L :=
  nativeRobin_of_oddPart hL hm hc h
-- 4. the converse with the conclusion negated
example (h : StatementWeak) : ¬ RiemannHypothesis := riemannHypothesis_of_statementWeak h
