/-
A zero-free region for ζ to the left of Re s = 1, of width A / log⁹|t|.

This is a restatement, with Mathlib-only notation and the half-plane Re s ≥ 1 included, of
`ZetaZeroFree` from the PrimeNumberTheoremAnd project (Kontorovich et al.) as vendored in zeta23
(`Zeta23.FromPNTPlus.ZetaBounds`). It is weaker than de la Vallée Poussin's classical region
σ ≥ 1 − c / log|t|, which is not proved here.
-/
import Zeta23.FromPNTPlus.ZetaBounds

open Complex

namespace LeanClassics.ZeroFree

/-- **Zero-free region of width A / log⁹|t|.** For some A > 0, ζ(s) ≠ 0 whenever |Im s| > 3 and
Re s ≥ 1 − A / log⁹|Im s|. -/
theorem riemannZeta_ne_zero_of_log9_region : ∃ A : ℝ, 0 < A ∧ ∀ s : ℂ, 3 < |s.im| →
    1 - A / Real.log |s.im| ^ 9 ≤ s.re → riemannZeta s ≠ 0 := by
  obtain ⟨A, hA, h⟩ := ZetaZeroFree
  refine ⟨A, hA.1, fun s ht hσ => ?_⟩
  rcases lt_or_ge s.re 1 with hlt | hge
  · have := h s.re s.im ht ⟨hσ, hlt⟩
    rwa [re_add_im] at this
  · exact riemannZeta_ne_zero_of_one_le_re hge

end LeanClassics.ZeroFree
