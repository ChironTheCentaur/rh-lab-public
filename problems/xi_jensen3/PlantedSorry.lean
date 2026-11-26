import XiJensen3
/-! PLANTED CONTROL for the plant-audit step: every name printed here must FAIL the axiom check. -/
theorem PlantedSorry.isHyperbolic_jensenPoly_three_xi (n : ℕ) :
    JensenPolya.IsHyperbolic (JensenPolya.jensenPoly JensenPolya.xiGamma 3 n) := by sorry
#print axioms PlantedSorry.isHyperbolic_jensenPoly_three_xi
