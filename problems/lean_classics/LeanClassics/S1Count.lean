import LeanClassics.S1
import LeanClassics.RiemannVonMangoldt

/-!
# Littlewood's `S₁(T)`: `S` is the classical `S`

Sanity check on the definition of `S`: for zero-free ordinates `1 ≤ T₁ < T₂`,

  `S(T₂) − S(T₁) = N(T₁, T₂) − ∫_{T₁}^{T₂} μ`,

where `N(T₁, T₂)` counts the nontrivial zeros of `ζ` with `T₁ < γ ≤ T₂` with multiplicity
(zeta23's `Ncount`) and `μ = θ'/π` (zeta23's `mu`, `θ` the Riemann–Siegel theta function). This is
the difference form of `N(T) = θ(T)/π + 1 + S(T)` (Titchmarsh §9.3), from zeta23's folded argument
principle `N_eq_halfContour_completedZeta` and its Γ-side `gamma_side`.
-/

open Complex Real Set MeasureTheory
open Zeta23 Zeta23.RvM

noncomputable section

namespace LeanClassics.S1

lemma argVar_sub_eq {T₁ T₂ : ℝ} :
    argVar T₂ - argVar T₁ = (halfContour (logDeriv riemannZeta) T₁ T₂).im := by
  have hi : ∀ a b : ℝ, IntervalIntegrable (fun t : ℝ => logDeriv riemannZeta (2 + t * I))
      volume a b := fun a b => continuous_logDeriv_two.intervalIntegrable a b
  unfold argVar halfContour
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 T₁) (hi T₁ T₂)]
  set V := ∫ t in (0 : ℝ)..T₁, logDeriv riemannZeta (2 + t * I)
  set W := ∫ t in T₁..T₂, logDeriv riemannZeta (2 + t * I)
  rw [mul_add, mul_comm W I]
  simp only [sub_im, add_im]
  ring

/-- **`S(T₂) − S(T₁) = N(T₁, T₂) − ∫_{T₁}^{T₂} μ`** at zero-free ordinates `1 ≤ T₁ < T₂`. -/
theorem S_sub_S_eq {T₁ T₂ : ℝ} (h1 : 1 ≤ T₁) (h12 : T₁ < T₂) (hg1 : GoodHeight T₁)
    (hg2 : GoodHeight T₂) :
    S T₂ - S T₁ = (Ncount T₁ T₂ : ℝ) - ∫ t in T₁..T₂, mu t := by
  have hN := N_eq_halfContour_completedZeta h1 h12 hg1 hg2
  rw [halfContour_completedZeta_split h1 h12 hg1 hg2, add_im, mul_add] at hN
  have hG := gamma_side (T₁ := T₁) (T₂ := T₂) (by linarith) (by linarith)
  rw [hG, ← argVar_sub_eq] at hN
  rw [S, S, hN]
  field_simp
  ring

end LeanClassics.S1
