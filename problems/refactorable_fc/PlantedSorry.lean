import RefactorableFC
/-! PLANTED CONTROL for the plant-audit step: every name printed here must FAIL the axiom check. -/
/-- formal-conjectures' density statement with the wrong value, left as `sorry`. -/
theorem PlantedSorry.wrongValue :
    {n : ℕ | n.IsRefactorable}.HasDensity (1 / 2) := by
  sorry
#print axioms PlantedSorry.wrongValue
