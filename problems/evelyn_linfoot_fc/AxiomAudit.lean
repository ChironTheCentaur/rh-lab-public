import EvelynLinfootFC

/-! PLANTED CONTROLS: the audit must flag `Plants.plant_sorry` (sorryAx) and `Plants.plant_axiom`
(a non-standard axiom); the real names must show only propext, Classical.choice, Quot.sound. -/
theorem Plants.plant_sorry : (1 : ℕ) = 2 := by sorry
axiom Plants.falseAxiom : (1 : ℕ) = 2
theorem Plants.plant_axiom : (1 : ℕ) = 2 := Plants.falseAxiom

#print axioms Erdos969.erdos_969.variants.evelyn_linfoot
#print axioms Erdos969.squarefreeCounting_ten
#print axioms EvelynLinfootFC.not_isLittleO
#print axioms EvelynLinfootFC.identity
#print axioms EvelynLinfootFC.caseA
#print axioms EvelynLinfootFC.caseB
#print axioms EvelynLinfootFC.mul_G_eq
#print axioms EvelynLinfootFC.differentiableAt_G
#print axioms EvelynLinfootFC.norm_G_le
#print axioms Plants.plant_sorry
#print axioms Plants.plant_axiom
