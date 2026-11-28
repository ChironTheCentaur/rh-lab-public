import PowerfulFC
/-! PLANTED CONTROL for the plant-audit step: every name printed here must FAIL the axiom check. -/
open Filter Asymptotics Real
open PowerfulNumbersDensity

/-- formal-conjectures' statement with the error exponent changed to 1/4, left as `sorry`. -/
theorem PlantedSorry.wrongExponent :
    (fun x : ℝ => (Q x : ℝ) - A * x ^ ((1 : ℝ) / 2)) =O[atTop]
      fun x => x ^ ((1 : ℝ) / 4) := by
  sorry
#print axioms PlantedSorry.wrongExponent
