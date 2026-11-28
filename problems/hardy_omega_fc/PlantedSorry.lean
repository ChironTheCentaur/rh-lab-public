import HardyOmegaFC
open Filter
/-! PLANTED CONTROL for the plant-audit step: every name printed here must FAIL the axiom check. -/
/-- FC's target with the wrong exponent `1/3` (false: Δ = O(x^{1/3}) is known), left as `sorry`. -/
theorem PlantedSorry.wrongExponent :
    ¬ (DirichletDivisorProblem.divisorError =o[atTop] fun x => x ^ ((1 : ℝ) / 3)) := by
  sorry
#print axioms PlantedSorry.wrongExponent
