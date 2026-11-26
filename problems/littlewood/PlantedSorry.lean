import Littlewood
/-! PLANTED CONTROL for the plant-audit step: every name printed here must FAIL the axiom check. -/
theorem PlantedSorry.littlewood_sub (ρ : ℂ) : Littlewood.lhs (fun z => z - ρ) 0 1 0 1 = 0 := by sorry
#print axioms PlantedSorry.littlewood_sub
