import Erdos50FC
open scoped Nat
/-! PLANTED CONTROL for the plant-audit step: every name printed here must FAIL the axiom check. -/
/-- FC's open `erdos_50` itself (all x, not only x ∈ E), left as `sorry`. -/
theorem PlantedSorry.erdos50Full : ∀ᵉ (f : ℝ → ℝ) (hf : Erdos50.IsDistributionOfPhiRatio f),
    ¬∃ x ∈ Set.Icc (0 : ℝ) 1, ∃ y > 0, HasDerivWithinAt f y (Set.Icc 0 1) x := by
  sorry
#print axioms PlantedSorry.erdos50Full
