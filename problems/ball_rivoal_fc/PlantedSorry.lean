import BallRivoalFC
/-! PLANTED CONTROL for the plant-audit step: every name printed here must FAIL the axiom check. -/
/-- formal-conjectures' statement with no hypothesis, left as `sorry` (what rungs R2–R8 must remove). -/
theorem PlantedSorry.unconditional :
    { n : ℕ | ∃ x, Irrational x ∧ riemannZeta (2 * n + 1) = x }.Infinite := by
  sorry
#print axioms PlantedSorry.unconditional
