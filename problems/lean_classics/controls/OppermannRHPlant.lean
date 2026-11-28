import LeanClassics.OppermannRH
-- Planted control for OppermannRH: the starred lines are false strengthenings or drop the hypothesis and must
-- fail; the true statements after them must be accepted. plant_oppermann_rh.sh wants errors at exactly { 9 13 17 }.
open Classical LeanClassics.OppermannRH

-- (1) log² instead of log³: not what was proved
theorem plant_exp2 (hRH : RiemannHypothesis) : ∃ C : ℝ, ∀ N : ℕ, 2 ≤ N →
    (((Finset.range (N + 1)).filter (fun x => ¬ OppermannAt x)).card : ℝ) ≤ C * Real.log N ^ 2 :=
  card_not_oppermann_le hRH
-- (2) RH dropped
theorem plant_noRH : ∃ C : ℝ, ∀ N : ℕ, 2 ≤ N →
    (((Finset.range (N + 1)).filter (fun n => ¬ LegendreAt n)).card : ℝ) ≤ C * Real.log N ^ 3 :=
  card_not_legendre_le
-- (3) Legendre swapped for Oppermann's narrower interval
theorem plant_swap (hRH : RiemannHypothesis) : ∃ C : ℝ, ∀ N : ℕ, 2 ≤ N →
    (((Finset.range (N + 1)).filter (fun n => ¬ OppermannAt n)).card : ℝ) ≤ C * Real.log N ^ 3 :=
  card_not_legendre_le hRH
-- true statements, retyped: must be accepted
theorem ok_legendre (hRH : RiemannHypothesis) : ∃ C : ℝ, ∀ N : ℕ, 2 ≤ N →
    (((Finset.range (N + 1)).filter (fun n => ¬ LegendreAt n)).card : ℝ) ≤ C * Real.log N ^ 3 :=
  card_not_legendre_le hRH
theorem ok_oppermann (hRH : RiemannHypothesis) : ∃ C : ℝ, ∀ N : ℕ, 2 ≤ N →
    (((Finset.range (N + 1)).filter (fun x => ¬ OppermannAt x)).card : ℝ) ≤ C * Real.log N ^ 3 :=
  card_not_oppermann_le hRH
