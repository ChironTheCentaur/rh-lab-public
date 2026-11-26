import NicolasRH.SolePlanat
-- Control for NicolasRH/SolePlanat.lean: lines 9, 12, 14, 16 and 18 MUST each fail; the positive controls after
-- line 18 MUST NOT. Each failing example states a near miss of a proved theorem and tries to close it with it.
open Real NicolasRH NicolasRH.SolePlanat

-- 1. ζ(2) multiplied instead of divided
example : RiemannHypothesis ↔
    ∀ k, 3 ≤ k → exp eulerMascheroniConstant * (π ^ 2 / 6) < psiRatio (primorialK k) :=
  riemannHypothesis_iff_solePlanatStatement
-- 2. the inequality from `k ≥ 1` (`log log N_1 < 0`)
example (h : RiemannHypothesis) : ∀ k, 1 ≤ k → SolePlanatIneq k :=
  fun k hk => solePlanatStatement_of_riemannHypothesis h k hk
-- 3. the finite Euler product above ζ(2)
example (N : ℕ) : π ^ 2 / 6 < smoothSum N := smoothSum_lt N
-- 4. the tail bound with 1/N in place of 2/N
example (N : ℕ) (hN : 1 ≤ N) : π ^ 2 / 6 - smoothSum N ≤ 1 / N := zeta_two_sub_smoothSum_le hN
-- 5. `1 ≤ smoothSum 1` (the hypothesis `2 ≤ N` fails)
example : 1 ≤ smoothSum 1 := one_le_smoothSum (by norm_num)

-- Positive controls: the true statements, retyped, are accepted.
example : RiemannHypothesis ↔
    ∀ k, 3 ≤ k → exp eulerMascheroniConstant / (π ^ 2 / 6) < psiRatio (primorialK k) :=
  riemannHypothesis_iff_solePlanatStatement
example (N : ℕ) : smoothSum N < π ^ 2 / 6 := smoothSum_lt N
example (N : ℕ) (hN : 1 ≤ N) : π ^ 2 / 6 - smoothSum N ≤ 2 / N := zeta_two_sub_smoothSum_le hN
example : 1 ≤ smoothSum 2 := one_le_smoothSum (by norm_num)
example : riemannZeta 2 = ((π ^ 2 / 6 : ℝ) : ℂ) := zeta_two_eq
