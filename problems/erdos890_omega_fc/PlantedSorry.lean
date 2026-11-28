import Erdos890OmegaFC
/-! PLANTED CONTROL for the plant-audit step: every name printed here must FAIL the axiom check. -/
open Filter Real
open scoped ArithmeticFunction.omega

/-- formal-conjectures' statement with the value changed to 2, left as `sorry`. -/
theorem PlantedSorry.wrongValue :
    limsup (fun n ↦ (ω n : EReal) * (log (log n) / log n)) atTop = 2 := by
  sorry
#print axioms PlantedSorry.wrongValue
