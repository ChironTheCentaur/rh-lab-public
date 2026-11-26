import NicolasRH.Extraordinary
-- Control for NicolasRH/Extraordinary.lean: lines 8, 11 and 14 MUST each fail; the positive controls after
-- line 15 MUST NOT. Each failing example states a near miss of a proved theorem and tries to close it with it.
open LeanClassics.Extraordinary NicolasRH.Extraordinary

-- 1. the criterion with 6 in place of 4
example : RiemannHypothesis ↔ ∀ N : ℕ, IsExtraordinary N ↔ N = 6 :=
  riemannHypothesis_iff_forall_isExtraordinary_iff
-- 2. RH ⇔ "no extraordinary number at all" (4 is one under RH)
example : RiemannHypothesis ↔ ∀ N : ℕ, ¬ IsExtraordinary N :=
  riemannHypothesis_iff_forall_isExtraordinary_iff
-- 3. ¬RH gives an extraordinary number at most 5040
example (h : ¬ RiemannHypothesis) : ∃ N, N ≤ 5040 ∧ IsExtraordinary N :=
  exists_isExtraordinary_of_not_riemannHypothesis h

-- Positive controls: the true statements, retyped, are accepted.
example : RiemannHypothesis ↔ ∀ N : ℕ, IsExtraordinary N ↔ N = 4 :=
  riemannHypothesis_iff_forall_isExtraordinary_iff
example : RiemannHypothesis ↔ LeanClassics.Robin.RobinStatement := riemannHypothesis_iff_robinStatement
example (h : ¬ RiemannHypothesis) : ∃ N, 5040 < N ∧ IsExtraordinary N :=
  exists_isExtraordinary_of_not_riemannHypothesis h
