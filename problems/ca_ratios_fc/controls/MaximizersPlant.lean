import CARatiosFC.Maximizers
open CARatiosFC
-- R3 planted control: lines 5, 7, 9 are false/overstrong and MUST fail; lines 11, 13, 15 are true and MUST compile.
-- wrong: FC-wording bound of 3 (claimed from the ≤ 4 proof)
example (ε : ℝ) (hε : 0 < ε) : Set.encard {n : ℕ | 1 < n ∧ ∀ k : ℕ, 1 < k → gEps ε k ≤ gEps ε n} ≤ 3 := encard_colossallyAbundant_maximizers_le_four ε hε
-- wrong: 2 beats every n > 1 with no hypothesis on ε
example {ε : ℝ} (hε : 0 < ε) {n : ℕ} (hn : 1 < n) (hn2 : n ≠ 2) : gEps ε n < gEps ε 2 := gEps_lt_gEps_two hε hε hn hn2
-- wrong: the prime comparison with p = 2 allowed
example {ε : ℝ} (hε : 0 ≤ ε) : gEps ε 2 < gEps ε 2 := gEps_prime_lt_two hε Nat.prime_two rfl
-- true: the FC theorem at ε = 1
example : Set.encard {n : ℕ | 1 < n ∧ ∀ k : ℕ, 1 < k → gEps 1 k ≤ gEps 1 n} ≤ 4 := encard_colossallyAbundant_maximizers_le_four 1 one_pos
-- true: 3 loses to 2
example : gEps 1 3 < gEps 1 2 := gEps_prime_lt_two zero_le_one Nat.prime_three (by norm_num)
-- true: with g(2) < 1, 4 loses to 2
example {ε : ℝ} (hε : 0 < ε) (h2 : gEps ε 2 < 1) : gEps ε 4 < gEps ε 2 := gEps_lt_gEps_two hε h2 (by norm_num) (by norm_num)
