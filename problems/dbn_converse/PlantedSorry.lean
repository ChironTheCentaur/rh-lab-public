import DbnConverse
/-! Must be flagged by the audit: the converse with the up-set replaced by `sorry`. -/
theorem PlantedSorry.converse (hΛ : DeBruijnNewman.deBruijnNewmanConstant ≤ 0) : RiemannHypothesis :=
  DeBruijnNewman.riemannHypothesis_of_deBruijnNewmanConstant_le_zero_of_upSet (by sorry) hΛ
#print axioms PlantedSorry.converse
