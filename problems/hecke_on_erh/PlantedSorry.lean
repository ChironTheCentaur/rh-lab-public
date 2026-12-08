import HeckeOnERH

-- Control for the axiom audit: this MUST fail the audit with `sorryAx`.
open OAI.SevenEighths.HeckeFamily in
theorem planted (χ : Character) {s : ℂ} (hs : (1 / 2 : ℝ) < s.re) (hs1 : s ≠ 1) :
    LFunction χ s ≠ 0 := by
  sorry

#print axioms planted

