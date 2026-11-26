import LittlewoodFC

/-! PLANTED CONTROLS: the audit must flag `Plants.plant_sorry` (sorryAx) and `Plants.plant_axiom`
(a non-standard axiom); the real names must show only propext, Classical.choice, Quot.sound. -/
theorem Plants.plant_sorry : (1 : ℕ) = 2 := by sorry
axiom Plants.falseAxiom : (1 : ℕ) = 2
theorem Plants.plant_axiom : (1 : ℕ) = 2 := Plants.falseAxiom

#print axioms LittlewoodFC.logIntegralTwo_integrand_pos
#print axioms LittlewoodFC.logIntegralTwo_integrand_le_two
#print axioms LittlewoodFC.logIntegral_eq
#print axioms LittlewoodFC.logIntegralTwo_nonneg
#print axioms LittlewoodFC.logIntegralTwo_le_two
#print axioms LittlewoodFC.one_lt_log_log_100
#print axioms LittlewoodFC.κc_100_pos
#print axioms LittlewoodFC.eventually_logIntegralTwo_lt_rate
#print axioms LittlewoodFC.littlewood_pi_minus_li_infinite_sign_changes
#print axioms Plants.plant_sorry
#print axioms Plants.plant_axiom
