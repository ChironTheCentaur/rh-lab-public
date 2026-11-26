import LaguerrePolya
/-! PLANTED CONTROL for the plant-audit step: every name printed here must FAIL the axiom check. -/
theorem PlantedSorry.mem_deBruijnNewmanSet_of_le {t₀ t : ℝ}
    (h₀ : t₀ ∈ DeBruijnNewman.deBruijnNewmanSet) (h : t ≤ t₀) :
    t ∈ DeBruijnNewman.deBruijnNewmanSet := by sorry
#print axioms PlantedSorry.mem_deBruijnNewmanSet_of_le
