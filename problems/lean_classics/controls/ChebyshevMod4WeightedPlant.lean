import LeanClassics.ChebyshevMod4Weighted
open LeanClassics.ChebyshevMod4Weighted LeanClassics.ChebyshevMod4
-- Planted: lines 6, 8, 10, 12 are FALSE and must fail; lines 14-20 are TRUE and must be accepted.
-- (s 9 = t 9 = 1/6 since χ₄(9) = 1, Λ(9) = log 3; W 3 = −1/√3; a constant is not E; n ↦ n is unbounded.)

example : s 9 = 1 / 3 := by rw [s9]

example : t 9 = 1 / 3 := by rw [t9]

example : WeightedBiasMod4 := weightedLeadSet_hasDensity_one_of (boundedInDensity_const 0)

example : 0 ≤ W 3 := by rw [W_three]; norm_num

example : s 9 = 1 / 6 := by rw [s9]

example : t 9 = 1 / 6 := by rw [t9]

example : W 3 < 0 := by rw [W_three]; norm_num

example : ¬ BoundedInDensity fun n => (n : ℝ) := not_boundedInDensity_natCast
