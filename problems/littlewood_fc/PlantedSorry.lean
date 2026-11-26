import LittlewoodFC
/-! PLANTED CONTROL for the plant-audit step: every name printed here must FAIL the axiom check. -/
/-- formal-conjectures' statement with the strict inequality reversed on the first side, left as `sorry`. -/
theorem PlantedSorry.wrongSide :
    {m : ℕ | 2 ≤ m ∧ (Nat.primeCounting m : ℝ) < LittlewoodFC.logIntegral (m : ℝ)}.Finite := by
  sorry
#print axioms PlantedSorry.wrongSide
