import LeanClassics
-- Control for `audit.sh --plant-subset`: the audit MUST flag exactly plant_sorry and plant_custom, and MUST accept
-- the three subset-only declarations (no axioms, propext only, all three standard axioms).
namespace AuditSubsetPlant

-- flagged: depends on sorryAx
theorem plant_sorry : (2 : ℕ) + 2 = 5 := by sorry -- labkit:allow-sorry planted control for audit.sh
-- flagged: depends on a custom axiom
axiom plantAxiom : (1 : ℕ) = 2
theorem plant_custom : (1 : ℕ) = 2 := plantAxiom
-- accepted: no axioms at all
theorem plant_none : (1 : ℕ) + 1 = 2 := rfl
-- accepted: propext only (a proper subset)
theorem plant_propext (p : Prop) : (p ∧ True) = p := propext ⟨fun h => h.1, fun h => ⟨h, trivial⟩⟩
-- accepted: all three standard axioms
theorem plant_all3 (s : ℂ) (h : 1 < s.re) : riemannZeta s ≠ 0 := riemannZeta_ne_zero_of_one_lt_re h

end AuditSubsetPlant

#print axioms AuditSubsetPlant.plant_sorry
#print axioms AuditSubsetPlant.plant_custom
#print axioms AuditSubsetPlant.plant_none
#print axioms AuditSubsetPlant.plant_propext
#print axioms AuditSubsetPlant.plant_all3
