import GraphClassics.CubicCages

-- Axiom audit of the cubic cages batch (problems/cubic_cages). Planted controls, each must be flagged:
theorem plant_sorry : (1 : Nat) = 2 := sorry
axiom plant_bad_axiom : (1 : Nat) = 2
theorem plant_uses_axiom : (1 : Nat) = 2 := plant_bad_axiom
theorem plant_native : (2 : Nat) + 2 = 4 := by native_decide

#print axioms plant_sorry
#print axioms plant_uses_axiom
#print axioms plant_native
#print axioms SimpleGraph.moore_bound_girth
#print axioms SimpleGraph.moore_bound_girth_even
#print axioms GraphClassics.CageCheck.cycle_length_ge_of_noShortB
#print axioms GraphClassics.CageCheck.le_egirth_of_noShortB
#print axioms GraphClassics.CubicCages.petersen_isRegularOfDegree
#print axioms GraphClassics.CubicCages.petersen_le_egirth
#print axioms GraphClassics.CubicCages.petersenCycle_isCycle
#print axioms GraphClassics.CubicCages.petersen_egirth
#print axioms GraphClassics.CubicCages.petersen_girth
#print axioms GraphClassics.CubicCages.heawood_isRegularOfDegree
#print axioms GraphClassics.CubicCages.heawood_le_egirth
#print axioms GraphClassics.CubicCages.heawoodCycle_isCycle
#print axioms GraphClassics.CubicCages.heawood_egirth
#print axioms GraphClassics.CubicCages.heawood_girth
#print axioms GraphClassics.CubicCages.mcgee_isRegularOfDegree
#print axioms GraphClassics.CubicCages.mcgee_le_egirth
#print axioms GraphClassics.CubicCages.mcgeeCycle_isCycle
#print axioms GraphClassics.CubicCages.mcgee_egirth
#print axioms GraphClassics.CubicCages.mcgee_girth
#print axioms GraphClassics.CubicCages.tutte8_isRegularOfDegree
#print axioms GraphClassics.CubicCages.tutte8_le_egirth
#print axioms GraphClassics.CubicCages.tutte8Cycle_isCycle
#print axioms GraphClassics.CubicCages.tutte8_egirth
#print axioms GraphClassics.CubicCages.tutte8_girth
#print axioms GraphClassics.CubicCages.even_card_of_cubic
#print axioms GraphClassics.CubicCages.card_ge_odd
#print axioms GraphClassics.CubicCages.card_ge_even
#print axioms GraphClassics.CubicCages.card_ge_of_cubic
#print axioms GraphClassics.CubicCages.nonempty_of_egirth_eq
#print axioms GraphClassics.CubicCages.le_of_mem
#print axioms GraphClassics.CubicCages.cage_five
#print axioms GraphClassics.CubicCages.cage_six
#print axioms GraphClassics.CubicCages.cage_eight
#print axioms GraphClassics.CubicCages.cage_seven_bounds
#print axioms GraphClassics.CubicCages.cage_seven_of_not_mem
