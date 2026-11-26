import GraphClassics.FCRamsey
import GraphClassics.AtlasHookLength

-- Axiom audit of the comparator adapters. Planted controls, each must be flagged:
theorem plant_sorry : (1 : Nat) = 2 := sorry
axiom plant_bad_axiom : (1 : Nat) = 2
theorem plant_uses_axiom : (1 : Nat) = 2 := plant_bad_axiom
theorem plant_native : (2 : Nat) + 2 = 4 := by native_decide

#print axioms plant_sorry
#print axioms plant_uses_axiom
#print axioms plant_native
#print axioms SimpleGraph.not_cliqueFree_three_or_not_cliqueFree_three_compl
#print axioms SimpleGraph.ramsey_three_four
#print axioms SimpleGraph.ramsey_three_five
#print axioms SimpleGraph.ramsey_four_four
#print axioms exists_ramsey_three_three_lower
#print axioms exists_ramsey_three_four_lower
#print axioms exists_ramsey_three_five_lower
#print axioms exists_ramsey_four_four_lower
#print axioms GraphClassics.HookLength.hook_length_formula
#print axioms GraphClassics.FCRamsey.classicalRamsey_eq
#print axioms GraphClassics.FCRamsey.ramsey_number_three_three
#print axioms GraphClassics.FCRamsey.ramsey_number_three_four
#print axioms GraphClassics.FCRamsey.ramsey_number_three_five
#print axioms GraphClassics.FCRamsey.ramsey_number_four_four
#print axioms GraphClassics.AtlasHookLength.sytCount_eq_numSYT
#print axioms GraphClassics.AtlasHookLength.sytCount_mul_prod_hookLength
