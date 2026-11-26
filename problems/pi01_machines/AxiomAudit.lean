import Pi01RH

/-! PLANTED CONTROLS: the audit must flag `Plants.plant_sorry` (sorryAx) and `Plants.plant_axiom`
(a non-standard axiom); the real names must show only propext, Classical.choice, Quot.sound. -/
theorem Plants.plant_sorry : RiemannHypothesis := by sorry
axiom Plants.badAxiom : RiemannHypothesis
theorem Plants.plant_axiom : RiemannHypothesis := Plants.badAxiom

#print axioms Pi01RH.dom_eval_iff_exists_run_eq_none
#print axioms Pi01RH.halts_riemann744_iff_not_riemannHypothesis
#print axioms Pi01RH.riemannHypothesis_iff_forall_run_isSome_744
#print axioms Pi01RH.halts_riemann95_iff_not_riemannHypothesis
#print axioms Pi01RH.riemannHypothesis_iff_forall_not_counterexample
#print axioms ConjectureMachines.Semantics.Riemann.halts_riemann744_iff_not_riemannHypothesis
#print axioms ConjectureMachines.Semantics.Riemann.halts_riemann744_iff_exists_counterexample
#print axioms ConjectureMachines.Riemann95.Semantics.halts_candidate_iff_not_riemannHypothesis
#print axioms Plants.plant_sorry
#print axioms Plants.plant_axiom
