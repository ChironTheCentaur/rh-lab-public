import LeanClassics.ChebyshevMod4Landau
open LeanClassics.ChebyshevMod4 LeanClassics.ChebyshevMod4Landau Filter
-- Planted: lines 8, 10, 12, 14 are FALSE and must fail; lines 16-30 are TRUE and must be accepted.
-- Line 8: L(1/2, χ₄) is not ≤ 0 in real part; 10: the two race directions are not interchangeable;
-- 12: the Landau bound cannot conclude a zero; 14: the unconditional theorem cannot give finiteness.
-- Lines 16-30: the unconditional statements, with no hypothesis, in formal-conjectures' wording.

example : (DirichletCharacter.LFunction chi4 ((1 : ℝ) / 2 : ℝ)).re ≤ 0 := LFunction_chi4_re_pos (by norm_num)

example (K : ℝ) : ∃ᶠ n : ℕ in atTop, race n < -(K * √(n : ℝ) / Real.log n) := frequently_race_gt K

example (s : ℂ) (hs : 1 / 2 < s.re) : DirichletCharacter.LFunction chi4 s = 0 := LFunction_chi4_ne_zero_of_bound (c := 0) (N₀ := 0) (ε := 1) one_ne_zero (by norm_num) (by norm_num) (fun n _ => by simp) hs

example : chebyshevModFourLeadSet.Finite := littlewood_mod_four_sign_changes.1

example : 0 < (DirichletCharacter.LFunction chi4 ((1 : ℝ) / 2 : ℝ)).re := LFunction_chi4_re_pos (by norm_num)

example (K : ℝ) : ∃ᶠ n : ℕ in atTop, K * √(n : ℝ) / Real.log n < race n := frequently_race_gt K

example (K : ℝ) : ∃ᶠ n : ℕ in atTop, race n < -(K * √(n : ℝ) / Real.log n) := frequently_race_lt K

example (a : ℝ) : (∃ᶠ n : ℕ in atTop, a < race n) ∧ ∃ᶠ n : ℕ in atTop, race n < a := race_sign_changes a

example : {n : ℕ | primeCountingMod n 4 1 < primeCountingMod n 4 3}.Infinite ∧
      {n : ℕ | primeCountingMod n 4 3 < primeCountingMod n 4 1}.Infinite :=
  littlewood_mod_four_sign_changes

example : GRHchi4 ∨ ¬ GRHchi4 := Classical.em _
