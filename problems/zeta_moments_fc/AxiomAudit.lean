import ZetaMomentsFC

/-! PLANTED CONTROLS: the audit must flag `Plants.plant_sorry` (sorryAx) and `Plants.plant_axiom`
(a non-standard axiom); the real names must show only propext, Classical.choice, Quot.sound. -/
theorem Plants.plant_sorry : (1 : ℕ) = 2 := by sorry
axiom Plants.falseAxiom : (1 : ℕ) = 2
theorem Plants.plant_axiom : (1 : ℕ) = 2 := Plants.falseAxiom

#print axioms RiemannZetaMoments.moment_one_eq
#print axioms RiemannZetaMoments.moment_isEquiv₁
#print axioms LeanClassics.ZetaSecondMoment.integral_norm_sq_zeta_half_isEquivalent
#print axioms Plants.plant_sorry
#print axioms Plants.plant_axiom
