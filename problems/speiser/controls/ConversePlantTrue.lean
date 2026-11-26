import Speiser.ConverseIff

/-! SELF-PLANT for `ConversePlant.lean`: the same proof terms on the true statements. MUST compile. -/

open Complex Speiser.Converse

namespace ConversePlantTrue

theorem height (hS : SpeiserCondition) {T₁ T₂ : ℝ} (hT₁ : 8 ≤ T₁)
    (hc₁ : ClearHeight T₁) (hc₂ : ClearHeight T₂) {ρ : ℂ} (hζ : riemannZeta ρ = 0)
    (h0 : 0 < ρ.re) (h1 : ρ.re < 1) (hγ1 : T₁ < ρ.im) (hγ2 : ρ.im < T₂) : ρ.re = 1 / 2 :=
  re_eq_half_between hS hT₁ hc₁ hc₂ hζ h0 h1 hγ1 hγ2

theorem low (hS : SpeiserCondition) (hlow : RHUpTo (17 / 2))
    (hclear : ∀ M : ℝ, ∃ T ≥ M, ClearHeight T) : RiemannHypothesis :=
  riemannHypothesis_of_speiser hS hlow hclear

theorem iff (hlow : RHUpTo (17 / 2)) :
    RiemannHypothesis ↔ SpeiserCondition ∧ ∀ M : ℝ, ∃ T ≥ M, ClearHeight T :=
  riemannHypothesis_iff_speiser_and_clear hlow

end ConversePlantTrue
