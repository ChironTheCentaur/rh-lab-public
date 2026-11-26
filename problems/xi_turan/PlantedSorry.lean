import XiTuran
/-! PLANTED CONTROL for the plant-audit step: every name printed here must FAIL the axiom check. -/
theorem PlantedSorry.xiGamma_turan (m : ℕ) : JensenPolya.xiGamma m * JensenPolya.xiGamma (m + 2) ≤
    JensenPolya.xiGamma (m + 1) ^ 2 := by sorry
#print axioms PlantedSorry.xiGamma_turan
