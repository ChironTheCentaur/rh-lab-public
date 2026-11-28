import FishburnShepp
/-! PLANTED CONTROL for the plant-audit step: every name printed here must FAIL the axiom check. -/
open Finset in
open scoped Classical in
/-- The Fishburn–Shepp inequality with the direction reversed (false: the antichain on three points gives
`3 * 3 = 9 < 12 = 6 * 2`), left as `sorry`. -/
theorem PlantedSorry.reversed {α : Type*} [PartialOrder α] [Fintype α] [DecidableEq α] (x y z : α) :
    #(FishburnShepp.linearExtensions α) *
        #{σ ∈ FishburnShepp.linearExtensions α | σ x < σ y ∧ σ x < σ z} ≤
      #{σ ∈ FishburnShepp.linearExtensions α | σ x < σ y} *
        #{σ ∈ FishburnShepp.linearExtensions α | σ x < σ z} := by
  sorry
#print axioms PlantedSorry.reversed
