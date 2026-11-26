import LeanClassics.ChebyshevMod4Ingham
open LeanClassics.ChebyshevMod4 Filter
-- Planted: lines 7, 9, 11, 13 are FALSE (or drop the hypothesis) and must fail; lines 15-27 are TRUE.
-- Line 7: the GRH hypothesis cannot be dropped; 9: the two directions are not interchangeable;
-- 11: GRHchi4 is not trivially true; 13: the lead-set conclusion cannot be turned into finiteness.

example (K : ℝ) : ∃ᶠ n : ℕ in atTop, K * √(n : ℝ) / Real.log n < race n := frequently_race_gt_of_grh K

example (h : GRHchi4) (K : ℝ) : ∃ᶠ n : ℕ in atTop, race n < -(K * √(n : ℝ) / Real.log n) := frequently_race_gt_of_grh h K

example : GRHchi4 ↔ True := Iff.rfl

example (h : GRHchi4) : chebyshevModFourLeadSet.Finite := (littlewood_mod_four_sign_changes_of_grh h).1

example : GRHchi4 = ∀ s : ℂ, 0 < s.re → s.re < 1 →
    DirichletCharacter.LFunction (ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)) s = 0 → s.re = 1 / 2 := rfl

example (h : GRHchi4) (K : ℝ) : ∃ᶠ n : ℕ in atTop, K * √(n : ℝ) / Real.log n < race n := frequently_race_gt_of_grh h K

example (h : GRHchi4) (K : ℝ) : ∃ᶠ n : ℕ in atTop, race n < -(K * √(n : ℝ) / Real.log n) := frequently_race_lt_of_grh h K

example (hGRH : ∀ s : ℂ, 0 < s.re → s.re < 1 →
      DirichletCharacter.LFunction (ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)) s = 0 → s.re = 1 / 2) :
    chebyshevModFourLeadSet.Infinite ∧
      {n : ℕ | primeCountingMod n 4 3 < primeCountingMod n 4 1}.Infinite :=
  littlewood_mod_four_sign_changes_of_grh hGRH
