import RefactorableFC

/-! PLANTED CONTROLS: the audit must flag `Plants.plant_sorry` (sorryAx) and `Plants.plant_axiom`
(a non-standard axiom); the real names must show only propext, Classical.choice, Quot.sound. -/
theorem Plants.plant_sorry : (1 : ℕ) = 2 := by sorry
axiom Plants.falseAxiom : (1 : ℕ) = 2
theorem Plants.plant_axiom : (1 : ℕ) = 2 := Plants.falseAxiom

#print axioms Nat.IsRefactorable
#print axioms Nat.instDecidablePredIsRefactorable
#print axioms Set.HasDensity
#print axioms RefactorableFC.omega_eq_card_primeFactors
#print axioms RefactorableFC.two_pow_omega_dvd_card_divisors
#print axioms RefactorableFC.two_pow_omega_dvd
#print axioms RefactorableFC.card_omega_lt_le
#print axioms RefactorableFC.refactorable_subset
#print axioms RefactorableFC.card_refactorable_le
#print axioms RefactorableFC.refactorable_hasDensity_zero
#print axioms RefactorableFC.card_divisors_prime_pow
#print axioms RefactorableFC.isRefactorable_mul_prime_pow
#print axioms RefactorableFC.zelinsky_refactorable_progression_conjecture
#print axioms Set.partialDensity
#print axioms RefactorableFC.no_three_consecutive_refactorable_of_ljunggren
#print axioms RefactorableFC.isSquare_of_odd
#print axioms RefactorableFC.of_two_mul
#print axioms RefactorableFC.mod_four_of_dvd_sq_add_one
#print axioms RefactorableFC.exists_pow_four
#print axioms RefactorableFC.pow_four_of_sq_add_one
#print axioms RefactorableFC.not_isRefactorable_239_sq
#print axioms RefactorableFC.no_three_consecutive_refactorable
#print axioms RefactorableFC.LjunggrenProof.ljunggren
#print axioms RefactorableFC.LjunggrenProof.neg_pell_classify
#print axioms RefactorableFC.LjunggrenProof.sieve
#print axioms RefactorableFC.LjunggrenProof.sieveOK_eq
#print axioms RefactorableFC.LjunggrenProof.periodOK_eq
#print axioms RefactorableFC.LjunggrenProof.theorem_1_1
#print axioms RefactorableFC.LjunggrenProof.theorem_1_1_core
#print axioms RefactorableFC.LjunggrenProof.R_dvd
#print axioms RefactorableFC.LjunggrenProof.res40
#print axioms RefactorableFC.LjunggrenProof.split
#print axioms RefactorableFC.LjunggrenProof.cor_4_3
#print axioms RefactorableFC.LjunggrenProof.seven
#print axioms RefactorableFC.LjunggrenProof.sextic
#print axioms RefactorableFC.LjunggrenProof.P_sq
#print axioms RefactorableFC.LjunggrenProof.Q_seven
#print axioms Plants.plant_sorry
#print axioms Plants.plant_axiom
