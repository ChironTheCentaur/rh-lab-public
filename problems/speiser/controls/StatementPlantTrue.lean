import Speiser.Main

/-! SELF-PLANT for `StatementPlant.lean`: the same proof terms on the true statements. MUST compile. -/

open Complex LeanCert LeanCert.Core Speiser Speiser.E Speiser.D

namespace StatementPlantTrue

theorem strip (hRH : RiemannHypothesis) (s : ℂ) (h0 : 0 < s.re) (h1 : s.re < 1 / 2) :
    deriv riemannZeta s ≠ 0 :=
  riemannHypothesis_imp_deriv_riemannZeta_ne_zero hRH s h0 h1

theorem point : (L (((P_3_3.1 : ℕ) : ℂ) + ((P_3_3.2.1 : ℝ) : ℂ) * I)).re ≤ P_3_3.2.2 :=
  ext_3_3

theorem height (hRH : RiemannHypothesis) {s : ℂ} (hs0 : 0 < s.re) (hs1 : s.re < 1 / 2)
    (ht : |s.im| ≤ ((5 : ℚ) : ℝ)) (hξ : riemannXi s ≠ 0) : -(L s).re ≤ wbound l_r0 :=
  re_region hRH l_r0 valid_r0 k_r0 5 (by norm_num) 16 pz_r0 (zero_ge_12 hRH) hs0 hs1 ht hξ

end StatementPlantTrue
