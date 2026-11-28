import CAInfiniteFC

/-! PLANTED CONTROLS: the audit must flag `Plants.plant_sorry` (sorryAx) and `Plants.plant_axiom`
(a non-standard axiom); the real names must show only propext, Classical.choice, Quot.sound. -/
theorem Plants.plant_sorry : (1 : ℕ) = 2 := by sorry
axiom Plants.falseAxiom : (1 : ℕ) = 2
theorem Plants.plant_axiom : (1 : ℕ) = 2 := Plants.falseAxiom

#print axioms CAInfiniteFC.f_nonneg
#print axioms CAInfiniteFC.sigma_div_le_one_add_log
#print axioms CAInfiniteFC.f_eq
#print axioms CAInfiniteFC.f_le_sigma_div
#print axioms CAInfiniteFC.f_le_decay
#print axioms CAInfiniteFC.eventually_f_le
#print axioms CAInfiniteFC.f_two_pos
#print axioms CAInfiniteFC.exists_maximizer
#print axioms CAInfiniteFC.exists_eps_beat
#print axioms CAInfiniteFC.infinite_colossallyAbundant
#print axioms Plants.plant_sorry
#print axioms Plants.plant_axiom
