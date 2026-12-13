import LeanClassics
import RestsOnGRH.OAIProvider
open RestsOnGRH.OAIProvider

/-!
# Section B (RH ⇒ criterion direction) and 18 (Li), resting on grh-lean (RESTS_ON_GRH)

Each theorem applies a LeanClassics `RiemannHypothesis → X` theorem to grh-lean's `riemannHypothesis`.
Statements are copied from the conditional theorems with `hRH` removed; other hypotheses are kept.
-/

open Filter Topology Complex

namespace RestsOnGRH

section
open LeanClassics.Nyman.Converse Set
theorem nyman_onGRH :
    ∀ η : ℝ, 0 < η → ∃ (n : ℕ) (c : Fin n → ℂ) (θ : Fin n → ℝ),
      (∀ k, 0 < θ k ∧ θ k ≤ 1) ∧ ∑ k, c k * (θ k : ℂ) = 0 ∧
      ∫ x in Ioc (0 : ℝ) 1, ‖1 - ∑ k, c k * ((Int.fract (θ k / x) : ℝ) : ℂ)‖ ^ 2 < η :=
  LeanClassics.Nyman.Converse.nyman_of_riemannHypothesis riemannHypothesis
end

section
open LeanClassics.Volchkov Real
theorem volchkovIntegral_onGRH :
    volchkovIntegral = π * (3 - Real.eulerMascheroniConstant) / 32 :=
  LeanClassics.Volchkov.volchkovIntegral_of_riemannHypothesis riemannHypothesis
end

section
open LeanClassics.Lagarias
theorem re_eq_half_of_deriv_ξ_eq_zero_onGRH {s : ℂ} (hs : deriv ξ s = 0) : s.re = 1 / 2 :=
  LeanClassics.Lagarias.re_eq_half_of_deriv_ξ_eq_zero riemannHypothesis hs
end

section
open LeanClassics.ConnesQW
open scoped ComplexOrder
/-- Keeps the `TrigWindowEF L` hypothesis: only RH is discharged. -/
theorem QW_posSemidef_onGRH {L : ℝ} (hEF : TrigWindowEF L) (N : ℕ) : (QW L N).PosSemidef :=
  LeanClassics.ConnesQW.QW_posSemidef_of_RH riemannHypothesis hEF N

theorem QW_posSemidef_onGRH' {L : ℝ} (hL : 0 < L) (N : ℕ) : (QW L N).PosSemidef :=
  LeanClassics.ConnesQW.QW_posSemidef_of_RH' riemannHypothesis hL N

theorem eps_nonneg_onGRH {L : ℝ} (hL : 0 < L) (N : ℕ) : 0 ≤ eps L N :=
  LeanClassics.ConnesQW.eps_nonneg_of_RH riemannHypothesis hL N

theorem tendsto_eps_onGRH {L : ℝ} (hL : 0 < L) : Tendsto (eps L) atTop (𝓝 (⨅ N, eps L N)) :=
  LeanClassics.ConnesQW.tendsto_eps_of_RH riemannHypothesis hL
end

/-! ## 18: Li's criterion, RH direction (`liCoeff_pos_onGRH` is in `Basic`) -/

section
open LeanClassics.LiGeneral
theorem liCoeffGen_pos_onGRH {a : ℝ} (ha : a ≠ 1 / 2) {n : ℕ} (hn : 1 ≤ n) : 0 < liCoeffGen a n :=
  LeanClassics.LiGeneral.liCoeffGen_pos_of_RH ha riemannHypothesis hn
end

end RestsOnGRH
