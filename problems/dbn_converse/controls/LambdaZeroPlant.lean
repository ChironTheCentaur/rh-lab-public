import DbnConverse
-- Control for LambdaZero: the lines marked FAIL must each fail; nothing else may. Each is a near miss.
open DbnConverse DeBruijnNewman

-- 1. Λ < 0 in place of Λ = 0
example : RiemannHypothesis ↔ deBruijnNewmanConstant < 0 := riemannHypothesis_iff_deBruijnNewmanConstant_eq_zero -- FAIL
-- 2. the negated hypothesis
example : ¬ RiemannHypothesis ↔ deBruijnNewmanConstant = 0 := riemannHypothesis_iff_deBruijnNewmanConstant_eq_zero -- FAIL
-- 3. Λ = 1/2 (Newman's upper bound) in place of Λ = 0
example : RiemannHypothesis ↔ deBruijnNewmanConstant = ((1 / 2 : ℝ) : EReal) := riemannHypothesis_iff_deBruijnNewmanConstant_eq_zero -- FAIL
-- 4. RH fails ⇔ Λ ≥ 0 (Λ ≥ 0 holds unconditionally, so this is not the statement)
example : ¬ RiemannHypothesis ↔ 0 ≤ deBruijnNewmanConstant := not_riemannHypothesis_iff_deBruijnNewmanConstant_pos -- FAIL
-- 5. RH fails ⇔ Λ < 0
example : ¬ RiemannHypothesis ↔ deBruijnNewmanConstant < 0 := not_riemannHypothesis_iff_deBruijnNewmanConstant_pos -- FAIL
-- 6. the Λ = 0 form without Newman's conjecture, from the conditional lemma alone
example : RiemannHypothesis ↔ deBruijnNewmanConstant = 0 := RodgersTao.riemannHypothesis_iff_eq_zero_of_newman -- FAIL

-- Positive controls: the true statements, retyped
example : RiemannHypothesis ↔ deBruijnNewmanConstant = (0 : EReal) := riemannHypothesis_iff_deBruijnNewmanConstant_eq_zero
example : ¬ RiemannHypothesis ↔ (0 : EReal) < deBruijnNewmanConstant := not_riemannHypothesis_iff_deBruijnNewmanConstant_pos
example : RiemannHypothesis ↔ deBruijnNewmanConstant ≤ 0 := riemannHypothesis_iff_deBruijnNewmanConstant_le_zero
