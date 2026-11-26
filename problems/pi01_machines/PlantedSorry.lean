import Pi01RH
/-! PLANTED CONTROL for the plant-audit step: every name printed here must FAIL the axiom check. -/
theorem PlantedSorry.halts_riemann744 :
    ConjectureMachines.Halts ConjectureMachines.Machines.riemann744 ↔ ¬ RiemannHypothesis := by sorry
#print axioms PlantedSorry.halts_riemann744
