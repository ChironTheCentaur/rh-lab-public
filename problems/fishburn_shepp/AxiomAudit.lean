import FishburnShepp

/-! PLANTED CONTROLS: the audit must flag `Plants.plant_sorry` (sorryAx) and `Plants.plant_axiom`
(a non-standard axiom); the real names must show only propext, Classical.choice, Quot.sound. -/
theorem Plants.plant_sorry : (1 : ℕ) = 2 := by sorry
axiom Plants.falseAxiom : (1 : ℕ) = 2
theorem Plants.plant_axiom : (1 : ℕ) = 2 := Plants.falseAxiom

#print axioms FishburnShepp.strictMaps
#print axioms FishburnShepp.mem_strictMaps
#print axioms FishburnShepp.enc
#print axioms FishburnShepp.enc_injective
#print axioms FishburnShepp.exists_of_int
#print axioms FishburnShepp.mem_image_enc
#print axioms FishburnShepp.sup_mem_image_enc
#print axioms FishburnShepp.inf_mem_image_enc
#print axioms FishburnShepp.card_mul_card_le_strictMaps
#print axioms FishburnShepp.orderIsoOfFin_symm_orderEmbOfFin
#print axioms FishburnShepp.card_inj_strictMaps
#print axioms FishburnShepp.card_eq_le
#print axioms FishburnShepp.card_not_injective_le
#print axioms FishburnShepp.card_strictMaps_bounds
#print axioms FishburnShepp.linearExtensions
#print axioms FishburnShepp.mem_linearExtensions
#print axioms FishburnShepp.card_linearExtensions_filter
#print axioms FishburnShepp.limit_arith
#print axioms FishburnShepp.exists_choose_large
#print axioms FishburnShepp.card_linearExtensions_filter_le
#print axioms FishburnShepp.fishburn_shepp
#print axioms Plants.plant_sorry
#print axioms Plants.plant_axiom
