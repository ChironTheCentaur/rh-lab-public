/-
**RH ⇔ Speiser's condition + unboundedly many clear heights**, given RH up to height `17/2`.

`Speiser.Converse.re_eq_half_between` puts every zero between two clear heights `8 ≤ T₁ < T₂` on the
line. Height `8` is clear once the zeros with `|γ| ≤ 17/2` are on the line (`RHUpTo (17/2)`; the
first zero has `γ ≈ 14.13`), so Speiser's condition plus clear heights beyond every bound gives RH.
Conversely RH makes every height clear (all discs are empty) and gives Speiser's condition
(`Speiser.riemannHypothesis_imp_deriv_riemannZeta_ne_zero`).

What this does NOT prove: that Speiser's condition by itself yields clear heights beyond every
bound. That is the step Levinson–Montgomery (1974) supply by counting zeros of `ζ'` and `ζ` with
the argument principle (`N₁⁻(T) = N⁻(T) + O(log T)`, and equality along a sequence `Tⱼ → ∞`).
-/
import Speiser.Main
import Speiser.Converse

open Complex ComplexConjugate

namespace Speiser.Converse

/-- RH up to height `T₀`: every zero of `ζ` in the critical strip with `|Im ρ| ≤ T₀` is on the line. -/
def RHUpTo (T₀ : ℝ) : Prop :=
  ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → |ρ.im| ≤ T₀ → ρ.re = 1 / 2

/-- Mathlib's `RiemannHypothesis` is the strip form. -/
theorem riemannHypothesis_iff_strip :
    RiemannHypothesis ↔ ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → ρ.re = 1 / 2 := by
  constructor
  · intro hRH ρ hζ h0 h1
    refine hRH ρ hζ ?_ ?_
    · rintro ⟨n, rfl⟩
      simp at h0
      linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    · rintro rfl; simp at h1
  · intro hS s hζ htriv hs1
    have hs0 : s ≠ 0 := fun h => by
      rw [h, riemannZeta_zero] at hζ; norm_num at hζ
    have hG : Gammaℝ s ≠ 0 := by
      intro hG
      obtain ⟨n, hn⟩ := Gammaℝ_eq_zero_iff.mp hG
      rcases n with _ | m
      · exact hs0 (by simpa using hn)
      · exact htriv ⟨m, by rw [hn]; push_cast; ring⟩
    have hξ : riemannXi s = 0 := by
      rw [riemannXi_eq_mul_completedRiemannZeta hs0 hs1]
      have : completedRiemannZeta s = Gammaℝ s * riemannZeta s := by
        rw [riemannZeta_def_of_ne_zero hs0]; field_simp
      rw [this, hζ]; ring
    have h0 := SpeiserLean.riemannXi_zero_re_pos hξ
    have h1 := SpeiserLean.riemannXi_zero_re_lt_one hξ
    exact hS s hζ h0 h1

/-- Height `8` is clear once the zeros with `|γ| ≤ 17/2` are on the line. -/
theorem clearHeight_eight (hlow : RHUpTo (17 / 2)) : ClearHeight 8 := by
  intro ρ hζ h0 h1
  by_cases hnear : |ρ.im - 8| < 1 / 2
  · have hle : |ρ.im| ≤ 17 / 2 := by
      rw [abs_lt] at hnear; rw [abs_le]; constructor <;> linarith
    rw [hlow ρ hζ h0 h1 hle]; simp
    positivity
  · push Not at hnear
    have : (1 / 2 : ℝ) ^ 2 ≤ (8 - ρ.im) ^ 2 := by
      rw [← sq_abs (8 - ρ.im), abs_sub_comm]; nlinarith
    nlinarith

/-- **Speiser's converse modulo clear heights.** Speiser's condition, RH up to height `17/2`, and
clear heights beyond every bound imply the Riemann hypothesis. -/
theorem riemannHypothesis_of_speiser (hS : SpeiserCondition) (hlow : RHUpTo (17 / 2))
    (hclear : ∀ M : ℝ, ∃ T ≥ M, ClearHeight T) : RiemannHypothesis := by
  rw [riemannHypothesis_iff_strip]
  have hup : ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → 0 ≤ ρ.im → ρ.re = 1 / 2 := by
    intro ρ hζ h0 h1 hγ
    by_cases hlo : ρ.im ≤ 17 / 2
    · exact hlow ρ hζ h0 h1 (by rw [abs_of_nonneg hγ]; exact hlo)
    · push Not at hlo
      obtain ⟨T, hT, hc⟩ := hclear (ρ.im + 1)
      exact re_eq_half_between hS le_rfl (clearHeight_eight hlow) hc hζ h0 h1 (by linarith)
        (by linarith)
  intro ρ hζ h0 h1
  rcases le_total 0 ρ.im with hγ | hγ
  · exact hup ρ hζ h0 h1 hγ
  · have hc : riemannZeta (conj ρ) = 0 := by rw [riemannZeta_conj, hζ, map_zero]
    simpa using hup (conj ρ) hc (by simpa using h0) (by simpa using h1) (by simpa using hγ)

/-- RH makes every height clear. -/
theorem clearHeight_of_riemannHypothesis (hRH : RiemannHypothesis) (T : ℝ) : ClearHeight T := by
  intro ρ hζ h0 h1
  rw [(riemannHypothesis_iff_strip.mp hRH) ρ hζ h0 h1]; simp
  positivity

/-- **RH ⇔ Speiser's condition and clear heights beyond every bound**, given RH up to `17/2`. -/
theorem riemannHypothesis_iff_speiser_and_clear (hlow : RHUpTo (17 / 2)) :
    RiemannHypothesis ↔ SpeiserCondition ∧ ∀ M : ℝ, ∃ T ≥ M, ClearHeight T := by
  constructor
  · intro hRH
    exact ⟨riemannHypothesis_imp_deriv_riemannZeta_ne_zero hRH,
      fun M => ⟨M, le_rfl, clearHeight_of_riemannHypothesis hRH M⟩⟩
  · rintro ⟨hS, hclear⟩
    exact riemannHypothesis_of_speiser hS hlow hclear

end Speiser.Converse
