import NicolasRH
/-! PLANTED CONTROL for the plant-audit step: every name printed here must FAIL the axiom check. -/
theorem PlantedSorry.nicolasStatement : NicolasRH.NicolasStatement := by sorry
theorem PlantedSorry.nicolas_iff : RiemannHypothesis ↔ NicolasRH.NicolasStatement := by sorry
#print axioms PlantedSorry.nicolasStatement
#print axioms PlantedSorry.nicolas_iff
theorem PlantedSorry.lagarias_iff : RiemannHypothesis ↔ NicolasRH.Criteria.LagariasStatement := by sorry
#print axioms PlantedSorry.lagarias_iff
