import Speiser.Main

/-! PLANTED CONTROL: real proof terms on wrong statements. Lean MUST report an error inside each
planted declaration (checked as a set by controls/plants.sh); `StatementPlantTrue.lean` has the true forms. -/

open Complex LeanCert LeanCert.Core Speiser Speiser.E Speiser.D

namespace StatementPlant

-- strip widened to 0 < Re s < 1 (false under RH: Levinson–Montgomery zeros of ζ' with Re s > 1/2)
theorem widened_strip (hRH : RiemannHypothesis) (s : ℂ) (h0 : 0 < s.re) (h1 : s.re < 1) :
    deriv riemannZeta s ≠ 0 :=
  riemannHypothesis_imp_deriv_riemannZeta_ne_zero hRH s h0 h1

-- the exterior bound at 3 + 3i claimed 1/100 tighter than certified
theorem tighter_point : (L (((P_3_3.1 : ℕ) : ℂ) + ((P_3_3.2.1 : ℝ) : ℂ) * I)).re ≤ P_3_3.2.2 - 1 / 100 :=
  ext_3_3

-- the real-part region bound claimed without the hypothesis |t| ≤ 5
theorem no_height (hRH : RiemannHypothesis) {s : ℂ} (hs0 : 0 < s.re) (hs1 : s.re < 1 / 2)
    (hξ : riemannXi s ≠ 0) : -(L s).re ≤ wbound l_r0 :=
  re_region hRH l_r0 valid_r0 k_r0 5 (by norm_num) 16 pz_r0 (zero_ge_12 hRH) hs0 hs1 hξ

end StatementPlant
