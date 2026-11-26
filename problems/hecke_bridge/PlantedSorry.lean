import HeckeBridge
-- Control for the axiom audit: this MUST make the audit fail.
open OAI.SevenEighths.HeckeFamily in
theorem planted (χ : Character) {s : ℂ} (hs : 1 < s.re) : LFunction χ s = 0 := by sorry
#print axioms planted
