import CAInfiniteFC
/-! PLANTED CONTROL for the plant-audit step: every name printed here must FAIL the axiom check. -/
/-- formal-conjectures' statement negated (only finitely many), left as `sorry`. -/
theorem PlantedSorry.wrongSide :
    {n : ℕ | CAInfiniteFC.IsColossallyAbundant n}.Finite := by
  sorry
#print axioms PlantedSorry.wrongSide
