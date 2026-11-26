import LeanClassics
-- Control for audit.sh: this MUST make the audit fail.
theorem planted : {s : ℂ | riemannZeta s = 0 ∧ s.re = 1 / 2}.Infinite := by sorry
#print axioms planted
