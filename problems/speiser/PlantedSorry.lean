import Speiser
/-! PLANTED CONTROL for the plant-audit step: every name printed here must FAIL the axiom check. -/
/-- Speiser's condition on the whole strip `0 < Re s < 1` (false: Levinson–Montgomery). -/
theorem PlantedSorry.wholeStrip (hRH : RiemannHypothesis) :
    ∀ s : ℂ, 0 < s.re → s.re < 1 → deriv riemannZeta s ≠ 0 := by
  sorry
/-- The converse direction (true by Speiser's theorem, not proved in this package). -/
theorem PlantedSorry.converse :
    (∀ s : ℂ, 0 < s.re → s.re < 1 / 2 → deriv riemannZeta s ≠ 0) → RiemannHypothesis := by
  sorry
#print axioms PlantedSorry.wholeStrip
#print axioms PlantedSorry.converse
