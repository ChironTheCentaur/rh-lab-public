import SpeiserLM
/-! PLANTED CONTROL for the plant-audit step: every name printed here must FAIL the axiom check. -/
open SpeiserLM in
/-- Clear heights beyond every bound with no hypothesis (not proved: it would close the converse alone). -/
theorem PlantedSorry.clearUnconditional : ∀ M : ℝ, ∃ T ≥ M, ClearHeight T := by
  sorry
open SpeiserLM in
/-- The count with no `log` (not proved here). -/
theorem PlantedSorry.countNoLog (hS : SpeiserCondition) : ∃ t₁ : ℝ, ∀ T₁ T₂ : ℝ, t₁ ≤ T₁ → T₁ ≤ T₂ →
    GoodHeight T₁ → GoodHeight T₂ → ∀ Zs : Finset ℂ,
    (∀ ρ ∈ Zs, riemannZeta ρ = 0 ∧ 1 / 2 < ρ.re ∧ ρ.re < 1 ∧ T₁ < ρ.im ∧ ρ.im < T₂) → Zs.card ≤ 1 := by
  sorry
#print axioms PlantedSorry.clearUnconditional
#print axioms PlantedSorry.countNoLog
