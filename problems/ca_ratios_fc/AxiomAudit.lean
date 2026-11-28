import CARatiosFC

/-! PLANTED CONTROLS: the audit must flag `Plants.plant_sorry` (sorryAx) and `Plants.plant_axiom`
(a non-standard axiom); the real names must show only propext, Classical.choice, Quot.sound. -/
theorem Plants.plant_sorry : (1 : ℕ) = 2 := by sorry
axiom Plants.falseAxiom : (1 : ℕ) = 2
theorem Plants.plant_axiom : (1 : ℕ) = 2 := Plants.falseAxiom

#print axioms SixExponentials.six_exponentials
#print axioms CARatiosFC.int_log_rel_first
#print axioms CARatiosFC.linearIndependent_log_three_primes
#print axioms CARatiosFC.int_of_rat_rpow_rat
#print axioms CARatiosFC.int_of_three_primes_rpow_rat
#print axioms CARatiosFC.gEps_mul_of_coprime
#print axioms CARatiosFC.gEps_eq_prod
#print axioms CARatiosFC.sigma_prime_pow_succ
#print axioms CARatiosFC.sig_strictMono
#print axioms CARatiosFC.gEps_succ_sub
#print axioms CARatiosFC.isMaxExp_iff
#print axioms CARatiosFC.isMaxExp_iff_of_large
#print axioms CARatiosFC.tie_rpow_rat
#print axioms CARatiosFC.tie_lt_one
#print axioms CARatiosFC.not_three_ties
#print axioms CARatiosFC.ties_subset_pair
#print axioms CARatiosFC.isMaxG_iff
#print axioms CARatiosFC.encard_maximizers_le_four
#print axioms CARatiosFC.tie_two
#print axioms CARatiosFC.logb_two_three_sub_one_pos
#print axioms CARatiosFC.gEps_prime_lt_two
#print axioms CARatiosFC.gEps_pow_strictAnti
#print axioms CARatiosFC.large_of_gEps_two_lt_one
#print axioms CARatiosFC.gEps_le_one_of_two
#print axioms CARatiosFC.gEps_split
#print axioms CARatiosFC.gEps_lt_one_of_two
#print axioms CARatiosFC.gEps_lt_gEps_two
#print axioms CARatiosFC.encard_colossallyAbundant_maximizers_le_four
#print axioms CARatiosFC.crit_strictAnti
#print axioms CARatiosFC.delta_crit_mul
#print axioms CARatiosFC.lt_topExp_iff
#print axioms CARatiosFC.topExp_anti
#print axioms CARatiosFC.tie_of_eq_crit
#print axioms CARatiosFC.isLeastMax_of_AE
#print axioms CARatiosFC.AE_of_isLeastMax
#print axioms CARatiosFC.exists_isLeastMax
#print axioms CARatiosFC.alaoglu_erdos_prime_or_semiprime_ratio
#print axioms Plants.plant_sorry
#print axioms Plants.plant_axiom
