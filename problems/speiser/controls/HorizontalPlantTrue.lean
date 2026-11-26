import Speiser.Horizontal

/-! SELF-PLANT for `HorizontalPlant.lean`: the same proof terms on the true statements. MUST compile. -/

open Complex Speiser Speiser.Horizontal LeanCert.Core

namespace HorizontalPlantTrue

set_option maxRecDepth 100000 in
theorem cert : low1 E.exprK (1 / 20) 14 0 200 = true := by
  decide +kernel

theorem height {t : ℝ} (ht : 8 ≤ |t|) :
    StrictAntiOn (fun σ : ℝ => ‖riemannZeta ((σ : ℂ) + t * I)‖) (Set.Iic 0) :=
  strictAntiOn_norm_zeta_nonpos ht

theorem of_rh (hRH : RiemannHypothesis) {t : ℝ} (ht : 8 ≤ |t|) :
    StrictAntiOn (fun σ : ℝ => ‖riemannZeta ((σ : ℂ) + t * I)‖) (Set.Iio (1 / 2)) :=
  strictAntiOn_norm_zeta_of_RH hRH ht

theorem converse_left_half
    (h : ∀ t : ℝ, 8 ≤ |t| →
      StrictAntiOn (fun σ : ℝ => ‖riemannZeta ((σ : ℂ) + t * I)‖) (Set.Ioo 0 (1 / 2))) :
    RiemannHypothesis :=
  riemannHypothesis_of_strictAntiOn_strip h

end HorizontalPlantTrue
