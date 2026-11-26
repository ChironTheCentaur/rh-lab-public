import XiJensenLarge.Main
import XiTaylor

/-!
# Riemann's Ξ: GORZ Theorem 1 reduced to the expansion (15) for `γ`

`γ = JensenPolya.xiGamma` (GORZ arXiv:1902.07321v2 eq. (1), fidelity-reviewed in
`problems/jensen_polya`) is positive (`XiTaylor.xiGamma_pos`). GORZ prove Theorem 1 (`J^{d,n}_γ`
hyperbolic for all large `n`) by checking their expansion (15) for `γ` from the saddle-point
asymptotics of their Theorem 7, and then applying Theorem 3. The second half is formalised here:
`xiGamma_eventually_isHyperbolic_of_expansion` derives Theorem 1 for each `d` from (15) for `γ`
in degree `d`. The expansion (15) for `γ` itself (GORZ Theorem 7 and §5.1) is NOT formalised here.
-/

open Filter JensenPolya

namespace XiJensenLarge

/-- **GORZ Theorem 1, conditional on (15).** If `γ` has the GORZ expansion (15) in degree `d`, then
`J^{d,n}_γ` is hyperbolic for all sufficiently large `n`. -/
theorem xiGamma_eventually_isHyperbolic_of_expansion {d : ℕ} (h : HasGORZExpansion xiGamma d) :
    ∀ᶠ n in atTop, IsHyperbolic (jensenPoly xiGamma d n) :=
  h.eventually_isHyperbolic XiTaylor.xiGamma_pos

end XiJensenLarge
