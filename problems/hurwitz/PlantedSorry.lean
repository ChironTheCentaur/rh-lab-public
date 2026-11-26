import Hurwitz
/-! PLANTED CONTROL for the plant-audit step: every name printed here must FAIL the axiom check. -/
open Filter Topology in
/-- Hurwitz with the "identically zero" alternative dropped (false: `Hurwitz.Controls.const_counterexample`). -/
theorem PlantedSorry.hurwitzNoDichotomy {ι : Type} {l : Filter ι} [l.NeBot] {Ω : Set ℂ}
    {F : ι → ℂ → ℂ} {g : ℂ → ℂ} (hΩ : IsOpen Ω) (hconn : IsPreconnected Ω)
    (hF : ∀ᶠ i in l, DifferentiableOn ℂ (F i) Ω) (hconv : TendstoLocallyUniformlyOn F g l Ω)
    (hne : ∀ᶠ i in l, ∀ z ∈ Ω, F i z ≠ 0) : ∀ z ∈ Ω, g z ≠ 0 := by
  sorry
/-- Zero counting with multiplicity (true, but not proved in this package). -/
theorem PlantedSorry.countingForm : True := by sorry
#print axioms PlantedSorry.hurwitzNoDichotomy
#print axioms PlantedSorry.countingForm
