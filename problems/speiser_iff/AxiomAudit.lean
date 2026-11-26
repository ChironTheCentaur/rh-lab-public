import SpeiserIff
import Speiser.Converse

/-! PLANTED CONTROLS: the audit must flag `Plants.plant_sorry` (sorryAx) and `Plants.plant_axiom`
(a non-standard axiom); the real names must show only propext, Classical.choice, Quot.sound.
The two inputs are re-audited here because this package rebuilds them on one Mathlib (0df444a3). -/
theorem Plants.plant_sorry : (1 : ℕ) = 2 := by sorry
axiom Plants.falseAxiom : (1 : ℕ) = 2
theorem Plants.plant_axiom : (1 : ℕ) = 2 := Plants.falseAxiom

#print axioms SpeiserIff.riemannHypothesis_iff_deriv_riemannZeta_ne_zero
#print axioms Speiser.LowZeros.riemannHypothesis_iff_speiser_and_clear'
#print axioms SpeiserLM.speiser_imp_clear
#print axioms SpeiserLM.count_bound
#print axioms Plants.plant_sorry
#print axioms Plants.plant_axiom
