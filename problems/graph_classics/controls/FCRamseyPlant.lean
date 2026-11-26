import GraphClassics.FCRamsey
/-! Planted control: a wrong Ramsey value. `lake env lean controls/FCRamseyPlant.lean` MUST fail. -/
open GraphClassics.FCRamsey in
theorem plant_wrong : classicalRamsey 3 5 = 13 :=
  classicalRamsey_eq (by decide) (fun C => C.ramsey_three_five (by simp)) exists_ramsey_three_five_lower
