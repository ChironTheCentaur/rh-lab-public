import LeanClassics.ChebyshevMod4Basic
open LeanClassics.ChebyshevMod4
-- Planted: lines 6, 8, 10, 12 are FALSE and must fail; lines 14-20 are TRUE and must be accepted.
-- (5 ∉ the lead set; π(3;4,3) = 1; χ₄(3) = −1; π(13;4,1) = 2 = π(13;4,3)? no: 5, 13 vs 3, 7, 11.)

example : 5 ∈ chebyshevModFourLeadSet := by change primeCountingMod 5 4 1 < primeCountingMod 5 4 3; decide

example : primeCountingMod 3 4 3 = 0 := by decide

example : chi4 ((3 : ℕ) : ZMod 4) = 1 := by rw [chi4_natCast]; norm_num

example : primeCountingMod 13 4 1 = primeCountingMod 13 4 3 := by decide

example : 10 ∈ chebyshevModFourLeadSet := ten_mem_chebyshevModFourLeadSet

example : primeCountingMod 3 4 3 = 1 := by decide

example : chi4 ((3 : ℕ) : ZMod 4) = -1 := by rw [chi4_natCast]; norm_num

example : primeCountingMod 13 4 1 = 2 ∧ primeCountingMod 13 4 3 = 3 := by decide
