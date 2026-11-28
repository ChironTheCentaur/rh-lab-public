import ZetaMomentsFC
open scoped Asymptotics
/-! PLANTED CONTROL for the plant-audit step: every name printed here must FAIL the axiom check. -/
/-- formal-conjectures' statement with the wrong constant `c₁ = 2`, left as `sorry`. -/
theorem PlantedSorry.wrongConstant :
    RiemannZetaMoments.moment 1 ~[Filter.atTop] fun T ↦ 2 * T.log := by
  sorry
#print axioms PlantedSorry.wrongConstant
