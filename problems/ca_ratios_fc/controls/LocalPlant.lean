import CARatiosFC.Local
open CARatiosFC
-- R2 planted control: lines 5, 7, 9 are false/overstrong and MUST fail; lines 11, 13, 15 are true and MUST compile.
-- wrong: 2 does not tie at ε = log₂ 3 - 1
example : ¬ Tie (Real.logb 2 3 - 1) 2 := tie_two
-- wrong: bound of 3
example {ε : ℝ} (hε : 0 < ε) : {n : ℕ | IsMaxG ε n}.encard ≤ 3 := encard_maximizers_le_four hε
-- wrong: per-prime argmax always a singleton
example {ε : ℝ} (hε : 0 < ε) {p : ℕ} (hp : p.Prime) (a : ℕ) : IsMaxExp ε p a ↔ a = topExp ε p := isMaxExp_iff hε hp a
-- true: the tie branch occurs
example : Tie (Real.logb 2 3 - 1) 2 := tie_two
-- true: exponent 1 maximizes at p = 2 for that ε
example : IsMaxExp (Real.logb 2 3 - 1) 2 1 := (isMaxExp_iff logb_two_three_sub_one_pos Nat.prime_two 1).mpr (Or.inr ⟨tie_two, by rw [topExp_two_tie]⟩)
-- true: and so does exponent 0
example : IsMaxExp (Real.logb 2 3 - 1) 2 0 := (isMaxExp_iff logb_two_three_sub_one_pos Nat.prime_two 0).mpr (Or.inl topExp_two_tie.symm)
