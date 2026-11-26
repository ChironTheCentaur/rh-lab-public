import Speiser.Line

/-! SELF-PLANT for `LinePlant.lean`: the same proof terms on the true statements. MUST compile. -/

open Complex Speiser Speiser.Line

namespace LinePlantTrue

theorem height {s : ℂ} (hs : s.re = 1 / 2) (ht : 8 ≤ |s.im|)
    (hd : deriv riemannZeta s = 0) : riemannZeta s = 0 :=
  riemannZeta_eq_zero_of_deriv_eq_zero_line hs ht hd

theorem sign {s : ℂ} (hs : s.re = 1 / 2) (ht : 8 ≤ |s.im|) (hζ : riemannZeta s ≠ 0) :
    (deriv riemannZeta s / riemannZeta s).re < 0 :=
  re_logDeriv_riemannZeta_neg_line hs ht hζ

theorem on_line {s : ℂ} (hs : s.re = 1 / 2) : (L s).re = 0 :=
  re_L_line hs

end LinePlantTrue
