import Erdos890OmegaFC

/-! PLANTED CONTROLS: the audit must flag `Plants.plant_sorry` (sorryAx) and `Plants.plant_axiom`
(a non-standard axiom); the real names must show only propext, Classical.choice, Quot.sound. -/
theorem Plants.plant_sorry : (1 : ℕ) = 2 := by sorry
axiom Plants.falseAxiom : (1 : ℕ) = 2
theorem Plants.plant_axiom : (1 : ℕ) = 2 := Plants.falseAxiom

#print axioms Erdos890OmegaFC.omega_eq_card
#print axioms Erdos890OmegaFC.factorial_card_le_prod
#print axioms Erdos890OmegaFC.factorial_omega_le
#print axioms Erdos890OmegaFC.mul_log_sub_le_log_factorial
#print axioms Erdos890OmegaFC.eventually_log_le
#print axioms Erdos890OmegaFC.upper_aux
#print axioms Erdos890OmegaFC.eventually_g_le
#print axioms Erdos890OmegaFC.omega_primorial
#print axioms Erdos890OmegaFC.theta_le_card_mul_log
#print axioms Erdos890OmegaFC.g_primorial_ge
#print axioms Erdos890OmegaFC.frequently_g_ge
#print axioms Erdos890OmegaFC.erdos_890.variants.omega_limsup
#print axioms Plants.plant_sorry
#print axioms Plants.plant_axiom
