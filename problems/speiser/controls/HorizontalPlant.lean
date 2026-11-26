import Speiser.Horizontal

/-! PLANTED CONTROL: the horizontal-monotonicity certificate and proofs on wrong statements. Lean MUST report an
error inside each planted declaration (checked as a set by controls/plants.sh); `HorizontalPlantTrue.lean` has the
true forms. -/

open Complex Speiser Speiser.Horizontal LeanCert.Core

namespace HorizontalPlant

-- certificate threshold raised to 1/10 (the true minimum of K on [0, 200] is about 0.077, at a ≈ 2.24)
set_option maxRecDepth 100000 in
theorem cert_threshold : low1 E.exprK (1 / 10) 14 0 200 = true := by
  decide +kernel

-- certificate depth cut to 3 (too coarse to separate K from 1/20 near its minimum)
set_option maxRecDepth 100000 in
theorem cert_depth : low1 E.exprK (1 / 20) 3 0 200 = true := by
  decide +kernel

-- height lowered to |t| ≥ 4 (at t² = 16 the bound K is negative, about -0.34 at a ≈ 1.56)
theorem lower_height {t : ℝ} (ht : 4 ≤ |t|) :
    StrictAntiOn (fun σ : ℝ => ‖riemannZeta ((σ : ℂ) + t * I)‖) (Set.Iic 0) :=
  strictAntiOn_norm_zeta_nonpos ht

-- the unconditional statement pushed to σ < 1/2 (that is the RH-equivalent statement)
theorem unconditional_half {t : ℝ} (ht : 8 ≤ |t|) :
    StrictAntiOn (fun σ : ℝ => ‖riemannZeta ((σ : ℂ) + t * I)‖) (Set.Iio (1 / 2)) :=
  strictAntiOn_norm_zeta_nonpos ht

-- the converse from monotonicity on the right half of the strip (the wrong side)
theorem converse_right_half
    (h : ∀ t : ℝ, 8 ≤ |t| →
      StrictAntiOn (fun σ : ℝ => ‖riemannZeta ((σ : ℂ) + t * I)‖) (Set.Ioo (1 / 2) 1)) :
    RiemannHypothesis :=
  riemannHypothesis_of_strictAntiOn_strip h

end HorizontalPlant
