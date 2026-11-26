import DeBruijnNewman

/-! PLANTED CONTROLS: the audit must flag `Plants.plant_sorry` (sorryAx) and `Plants.plant_axiom`
(a non-standard axiom); the real names must show only propext, Classical.choice, Quot.sound. -/
theorem Plants.plant_sorry : ∀ z : ℂ, DeBruijnNewman.H 0 z = 0 → z.im = 0 := by sorry
axiom Plants.badAxiom : RiemannHypothesis
theorem Plants.plant_axiom : DeBruijnNewman.deBruijnNewmanConstant ≤ 0 :=
  DeBruijnNewman.deBruijnNewmanConstant_le_zero Plants.badAxiom

#print axioms DeBruijnNewman.Φ_neg
#print axioms DeBruijnNewman.a_neg
#print axioms DeBruijnNewman.evenKernel_zero_eq
#print axioms DeBruijnNewman.Φ_eq_B
#print axioms DeBruijnNewman.integral_G
#print axioms DeBruijnNewman.integral_Φ_mul_exp
#print axioms DeBruijnNewman.abs_Φ_le
#print axioms DeBruijnNewman.master_bound
#print axioms DeBruijnNewman.continuous_Φ
#print axioms DeBruijnNewman.integrable_H
#print axioms DeBruijnNewman.differentiable_H
#print axioms DeBruijnNewman.integral_line_eq_two_H
#print axioms DeBruijnNewman.H_zero_eq_of_im_lt
#print axioms DeBruijnNewman.xi_eq_completed
#print axioms DeBruijnNewman.differentiable_xi
#print axioms DeBruijnNewman.xi_one_sub
#print axioms DeBruijnNewman.H_zero_eq
#print axioms DeBruijnNewman.xi_ne_zero_of_one_le_re
#print axioms DeBruijnNewman.re_mem_Ioo_of_xi_eq_zero
#print axioms DeBruijnNewman.riemannHypothesis_iff_xi_zeros
#print axioms DeBruijnNewman.riemannHypothesis_iff_H_zero_real_zeros
#print axioms DeBruijnNewman.riemannHypothesis_iff_zero_mem_deBruijnNewmanSet
#print axioms DeBruijnNewman.deBruijnNewmanConstant_le_zero
#print axioms DeBruijnNewman.H_neg
#print axioms DeBruijnNewman.family_bound
#print axioms DeBruijnNewman.hasDerivAt_family
#print axioms DeBruijnNewman.hasDerivAt_H
#print axioms DeBruijnNewman.deriv_deriv_H
#print axioms DeBruijnNewman.hasDerivAt_H_time
#print axioms DeBruijnNewman.H_conj
#print axioms DeBruijnNewman.mem_deBruijnNewmanSet_of_pos
#print axioms DeBruijnNewman.riemannHypothesis_of_deBruijnNewmanConstant_le_zero
#print axioms DeBruijnNewman.riemannHypothesis_iff_deBruijnNewmanConstant_le_zero
#print axioms DeBruijnNewman.three_lt_Y
#print axioms DeBruijnNewman.phiTerm_pos
#print axioms DeBruijnNewman.Φ_pos
#print axioms DeBruijnNewman.integrable_exp_mul_Φ
#print axioms DeBruijnNewman.H_zero_pos
#print axioms DeBruijnNewman.H_zero_ne_zero
#print axioms DeBruijnNewman.abs_exp_sub_exp_le
#print axioms DeBruijnNewman.diff_bound
#print axioms DeBruijnNewman.continuous_diff
#print axioms DeBruijnNewman.tendsto_integral_diff
#print axioms DeBruijnNewman.norm_H_sub_le
#print axioms DeBruijnNewman.tendstoLocallyUniformly_H
#print axioms DeBruijnNewman.isClosed_deBruijnNewmanSet
#print axioms DeBruijnNewman.csInf_mem_deBruijnNewmanSet
#print axioms DeBruijnNewman.riemannHypothesis_of_deBruijnNewmanConstant_le_zero_of_upSet
#print axioms DeBruijnNewman.riemannHypothesis_iff_deBruijnNewmanConstant_le_zero_of_upSet
#print axioms Plants.plant_sorry
#print axioms Plants.plant_axiom
