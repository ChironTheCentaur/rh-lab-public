import LeanClassics.PrimeChainC1
import LeanClassics.ThetaBudgetS50
import LeanClassics.ThetaDusartPiUpper
import LeanClassics.ThetaDusartCor

/-!
# Full C1: a prime in `(x, x + 7x/log²x]` for every `x ≥ 2000` (theta sharpening S2)

`ThetaDusartCor.prime_gap_of_thetaDusart` turns `ThetaDusart a Y` into a prime in `(x, x + (2a+1) x/log²x]` for
`x ≥ Y`. With `a = 3` that is the C1 gap `7x/log²x`, which `ThetaBudgetS50.thetaDusart_C1` gives from
`Y = e^{19.26}`; below that the kernel prime chain `PrimeChainC1.prime_gap_chain` covers `[2000, 232385003)`, and
`e^{19.26} = e^{963/50} ≤ 232385003`.

Hypotheses: `QuasiRH.LiuHalfPlane` (Liu, arXiv:2610.12234), `PsiLowSum.RHUpTo 50000` and
`RHUpToTable50.CertLowTable`, both established by the T = 50000 RHUPTO certificate's checker
(problems/certb/rhupto_check_out_T50000.json); no literature `θ` bound is assumed.
-/

open Real

namespace LeanClassics.ThetaC1

lemma exp_L1_le : Real.exp (963 / 50) ≤ 232385003 := by
  have h := ThetaDusartPiUpper.le_log_of_lo (q := 232385003) (r := 963 / 50) (by norm_num) (by decide +kernel)
  push_cast at h
  exact (Real.le_log_iff_exp_le (by norm_num)).mp h

/-- **C1**: for every `x ≥ 2000` there is a prime `p` with `x < p ≤ x + 7x/log²x`. -/
theorem prime_gap_C1 (H : QuasiRH.LiuHalfPlane) (hT : PsiLowSum.RHUpTo 50000)
    (hC : RHUpToTable50.CertLowTable) {x : ℝ} (hx : 2000 ≤ x) :
    ∃ p : ℕ, p.Prime ∧ x < p ∧ (p : ℝ) ≤ x + 7 * x / log x ^ 2 := by
  rcases lt_or_ge x 232385003 with h | h
  · exact PrimeChainC1.prime_gap_chain hx h
  · have hY1 : 1 < Real.exp (963 / 50) := by
      have := Real.add_one_le_exp (963 / 50 : ℝ); linarith
    obtain ⟨p, hp, h1, h2⟩ := ThetaDusartCor.prime_gap_of_thetaDusart (a := 3) (by norm_num) hY1
      (by rw [Real.log_exp]; norm_num) (ThetaBudgetS50.thetaDusart_C1 H hT hC) (exp_L1_le.trans h)
    exact ⟨p, hp, h1, by convert h2 using 3; norm_num⟩

end LeanClassics.ThetaC1
