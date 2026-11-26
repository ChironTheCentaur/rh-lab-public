import SpeiserIff
/-! PLANTED CONTROL. WRONG strip (0 < Re s < 1): the glue proof must not typecheck. Same proof term as SpeiserIff.Main. -/
namespace Plant
theorem glue :
    RiemannHypothesis ↔ ∀ s : ℂ, 0 < s.re → s.re < 1 → deriv riemannZeta s ≠ 0 := by
  constructor
  · intro hRH
    exact (Speiser.LowZeros.riemannHypothesis_iff_speiser_and_clear'.mp hRH).1
  · intro hS
    exact Speiser.LowZeros.riemannHypothesis_iff_speiser_and_clear'.mpr
      ⟨hS, SpeiserLM.speiser_imp_clear hS⟩
end Plant
