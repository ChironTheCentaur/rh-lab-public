import Speiser.ConverseIff

/-! PLANTED CONTROL: the converse proofs on wrong statements. Lean MUST report an error inside each
planted declaration (checked as a set by controls/plants.sh); `ConversePlantTrue.lean` has the true forms. -/

open Complex Speiser.Converse

namespace ConversePlant

-- lower clear height moved down to 4 (below the `|t| ≥ 8` range of `Re G > 0`)
theorem low_height (hS : SpeiserCondition) {T₁ T₂ : ℝ} (hT₁ : 4 ≤ T₁)
    (hc₁ : ClearHeight T₁) (hc₂ : ClearHeight T₂) {ρ : ℂ} (hζ : riemannZeta ρ = 0)
    (h0 : 0 < ρ.re) (h1 : ρ.re < 1) (hγ1 : T₁ < ρ.im) (hγ2 : ρ.im < T₂) : ρ.re = 1 / 2 :=
  re_eq_half_between hS hT₁ hc₁ hc₂ hζ h0 h1 hγ1 hγ2

-- upper clear height dropped (the lower one passed twice)
theorem no_upper (hS : SpeiserCondition) {T₁ T₂ : ℝ} (hT₁ : 8 ≤ T₁)
    (hc₁ : ClearHeight T₁) {ρ : ℂ} (hζ : riemannZeta ρ = 0)
    (h0 : 0 < ρ.re) (h1 : ρ.re < 1) (hγ1 : T₁ < ρ.im) (hγ2 : ρ.im < T₂) : ρ.re = 1 / 2 :=
  re_eq_half_between hS hT₁ hc₁ hc₁ hζ h0 h1 hγ1 hγ2

-- wrong conclusion: real part 1/3
theorem wrong_line (hS : SpeiserCondition) {T₁ T₂ : ℝ} (hT₁ : 8 ≤ T₁)
    (hc₁ : ClearHeight T₁) (hc₂ : ClearHeight T₂) {ρ : ℂ} (hζ : riemannZeta ρ = 0)
    (h0 : 0 < ρ.re) (h1 : ρ.re < 1) (hγ1 : T₁ < ρ.im) (hγ2 : ρ.im < T₂) : ρ.re = 1 / 3 :=
  re_eq_half_between hS hT₁ hc₁ hc₂ hζ h0 h1 hγ1 hγ2

-- low-height input weakened to RH up to height 4
theorem weak_low (hS : SpeiserCondition) (hlow : RHUpTo 4)
    (hclear : ∀ M : ℝ, ∃ T ≥ M, ClearHeight T) : RiemannHypothesis :=
  riemannHypothesis_of_speiser hS hlow hclear

end ConversePlant
