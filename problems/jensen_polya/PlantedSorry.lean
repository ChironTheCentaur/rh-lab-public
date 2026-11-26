import JensenPolya
/-! PLANTED CONTROL for the plant-audit step: every name printed here must FAIL the axiom check. -/
theorem PlantedSorry.polyaJensenForward :
    RiemannHypothesis → ∀ d n, JensenPolya.IsHyperbolic (JensenPolya.jensenPoly JensenPolya.xiGamma d n) := by
  sorry
theorem PlantedSorry.xiGammaPos : ∀ n, 0 < JensenPolya.xiGamma n := by sorry
#print axioms PlantedSorry.polyaJensenForward
#print axioms PlantedSorry.xiGammaPos
