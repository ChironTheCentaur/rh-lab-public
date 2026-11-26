/-
**Speiser's criterion: RH ⇔ ζ′ has no zero in `0 < Re s < 1/2`**, as one theorem in one environment.

* `Speiser.LowZeros.riemannHypothesis_iff_speiser_and_clear'` (`problems/speiser`/#101/#103):
  RH ⇔ Speiser's condition ∧ clear heights beyond every bound.
* `SpeiserLM.speiser_imp_clear` (`problems/speiser_lm`; Levinson–Montgomery count): Speiser's condition ⇒
  clear heights beyond every bound.

Both packages are built here against the same Mathlib (0df444a3, PNT+ 3853b4ba's pin); zeta23, which
`problems/speiser_lm` uses and which pins Mathlib 51e6992e, is rebuilt against it unchanged. The two packages'
`SpeiserCondition` and `ClearHeight` are verbatim copies, so they agree definitionally.
-/
import Speiser.LowZeros
import SpeiserLM.Clear

namespace SpeiserIff

/-- **Speiser's criterion** (Speiser 1934; converse via Levinson–Montgomery 1974). -/
theorem riemannHypothesis_iff_deriv_riemannZeta_ne_zero :
    RiemannHypothesis ↔ ∀ s : ℂ, 0 < s.re → s.re < 1 / 2 → deriv riemannZeta s ≠ 0 := by
  constructor
  · intro hRH
    exact (Speiser.LowZeros.riemannHypothesis_iff_speiser_and_clear'.mp hRH).1
  · intro hS
    exact Speiser.LowZeros.riemannHypothesis_iff_speiser_and_clear'.mpr
      ⟨hS, SpeiserLM.speiser_imp_clear hS⟩

end SpeiserIff
