import GraphClassics.McGeeCage
import GraphClassics.MooreSearchControls

-- Axiom audit of the McGee cage proof n(3,7) = 24. Planted controls, each must be flagged:
theorem plant_sorry : (1 : Nat) = 2 := sorry
axiom plant_bad_axiom : (1 : Nat) = 2
theorem plant_uses_axiom : (1 : Nat) = 2 := plant_bad_axiom
theorem plant_native : (2 : Nat) + 2 = 4 := by native_decide

#print axioms plant_sorry
#print axioms plant_uses_axiom
#print axioms plant_native
#print axioms GraphClassics.CubicCages.cage_seven_bounds
#print axioms GraphClassics.CubicCages.cage_seven_of_not_mem
#print axioms GraphClassics.MooreSearch.search_sound
#print axioms GraphClassics.MooreTree22.exists_relabel
#print axioms GraphClassics.MooreSearch.search22
#print axioms GraphClassics.MooreSearch.plant_petersen
#print axioms GraphClassics.MooreSearch.plant_girth6
#print axioms GraphClassics.CubicCages.no_cubic_girth_ge_seven_22
#print axioms GraphClassics.CubicCages.not_mem_cubicGirth_seven_22
#print axioms GraphClassics.CubicCages.cage_seven
