import EvelynLinfootFC
/-! PLANTED CONTROL for the plant-audit step: every name printed here must FAIL the axiom check. -/
/-- formal-conjectures' statement with the exponent `1/2` (false: `E = o(√x)` by the PNT), left as `sorry`. -/
theorem PlantedSorry.wrongExponent :
    ¬(fun x => |Erdos969.squarefreeCountingError x|) =o[Filter.atTop]
      (fun x : ℕ => (x : ℝ) ^ (1 / 2 : ℝ)) := by
  sorry
#print axioms PlantedSorry.wrongExponent
