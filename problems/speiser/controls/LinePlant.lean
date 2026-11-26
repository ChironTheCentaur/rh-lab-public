import Speiser.Line

/-! PLANTED CONTROL: the critical-line proofs on wrong statements. Lean MUST report an error inside each
planted declaration (checked as a set by controls/plants.sh); `LinePlantTrue.lean` has the true forms. -/

open Complex Speiser Speiser.Line

namespace LinePlant

-- height lowered to |t| ≥ 4
theorem lower_height {s : ℂ} (hs : s.re = 1 / 2) (ht : 4 ≤ |s.im|)
    (hd : deriv riemannZeta s = 0) : riemannZeta s = 0 :=
  riemannZeta_eq_zero_of_deriv_eq_zero_line hs ht hd

-- sign reversed
theorem wrong_sign {s : ℂ} (hs : s.re = 1 / 2) (ht : 8 ≤ |s.im|) (hζ : riemannZeta s ≠ 0) :
    0 < (deriv riemannZeta s / riemannZeta s).re :=
  re_logDeriv_riemannZeta_neg_line hs ht hζ

-- off the line, σ = 1/3
theorem off_line {s : ℂ} (hs : s.re = 1 / 3) : (L s).re = 0 :=
  re_L_line hs

end LinePlant
