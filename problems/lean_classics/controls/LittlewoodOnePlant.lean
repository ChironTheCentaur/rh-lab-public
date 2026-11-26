import LeanClassics.LittlewoodOne
-- Control for LittlewoodOne: every example before "Positive controls" MUST fail (lines are pinned in
-- controls/plant_littlewood_one.sh); the positive controls after it MUST NOT. Each is a near miss.
open Complex Real LeanClassics.LittlewoodOne
open scoped ArithmeticFunction.vonMangoldt

-- 1. ζ bounded on the 1-line (log log t dropped)
example (hRH : RiemannHypothesis) : ∃ C T : ℝ, ∀ t : ℝ, T ≤ t →
    ‖riemannZeta (1 + t * I)‖ ≤ C ∧ ‖riemannZeta (1 + t * I)‖⁻¹ ≤ C :=
  zeta_one_line_of_riemannHypothesis hRH
-- 2. the ζ bound without RH
example : ∃ C T : ℝ, ∀ t : ℝ, T ≤ t →
    ‖riemannZeta (1 + t * I)‖ ≤ C * Real.log (Real.log t) ∧
      ‖riemannZeta (1 + t * I)‖⁻¹ ≤ C * Real.log (Real.log t) :=
  zeta_one_line_of_riemannHypothesis
-- 3. ζ'/ζ bounded by C log log log t (one log too many)
example (hRH : RiemannHypothesis) : ∃ C T : ℝ, ∀ t : ℝ, T ≤ t →
    ‖deriv riemannZeta (1 + t * I) / riemannZeta (1 + t * I)‖ ≤ C * Real.log (Real.log (Real.log t)) :=
  logDeriv_one_line_of_riemannHypothesis hRH
-- 4. the ζ'/ζ bound for every t (no threshold T)
example (hRH : RiemannHypothesis) : ∃ C : ℝ, ∀ t : ℝ,
    ‖deriv riemannZeta (1 + t * I) / riemannZeta (1 + t * I)‖ ≤ C * Real.log (Real.log t) := by
  obtain ⟨C, T, h⟩ := logDeriv_one_line_of_riemannHypothesis hRH
  exact ⟨C, h⟩
-- 5. the sum bound at u = 1/2 (outside 1 ≤ u ≤ 2)
example (hRH : RiemannHypothesis) : ∃ E T : ℝ, ∀ t : ℝ, T ≤ t →
    ‖deriv riemannZeta ((1 / 2 : ℝ) + t * I) / riemannZeta ((1 / 2 : ℝ) + t * I)‖ ≤
      E + ∑ n ∈ Finset.range ⌈2 * Real.log t ^ (40 : ℝ)⌉₊, Λ n * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
  obtain ⟨E, T, -, -, h⟩ := logDeriv_le_sum hRH
  exact ⟨E, T, fun t ht => h (1 / 2) t (by norm_num) (by norm_num) ht⟩
-- 6. the sum cut at X = log⁴⁰ t instead of 2X
example (hRH : RiemannHypothesis) : ∃ E T : ℝ, 0 ≤ E ∧ 8 ≤ T ∧ ∀ u t : ℝ,
    1 ≤ u → u ≤ 2 → T ≤ t →
      ‖deriv riemannZeta (u + t * I) / riemannZeta (u + t * I)‖ ≤
        E + ∑ n ∈ Finset.range ⌈Real.log t ^ (40 : ℝ)⌉₊, Λ n * (n : ℝ) ^ (-u) :=
  logDeriv_le_sum hRH
-- 7. the |t| version with log log t (not |t|) on the right
example (hRH : RiemannHypothesis) : ∃ C T : ℝ, ∀ t : ℝ, T ≤ |t| →
    ‖riemannZeta (1 + t * I)‖ ≤ C * Real.log (Real.log t) ∧
      ‖riemannZeta (1 + t * I)‖⁻¹ ≤ C * Real.log (Real.log t) :=
  zeta_one_line_abs_of_riemannHypothesis hRH
-- 8. ζ'/ζ on the line Re s = 2 instead of 1 (a different statement)
example (hRH : RiemannHypothesis) : ∃ C T : ℝ, ∀ t : ℝ, T ≤ |t| →
    ‖deriv riemannZeta (2 + t * I) / riemannZeta (2 + t * I)‖ ≤ C * Real.log (Real.log |t|) :=
  logDeriv_one_line_abs_of_riemannHypothesis hRH

-- Positive controls: the true statements, retyped
example (hRH : RiemannHypothesis) : ∃ C T : ℝ, ∀ t : ℝ, T ≤ t →
    ‖riemannZeta (1 + t * I)‖ ≤ C * Real.log (Real.log t) ∧
      ‖riemannZeta (1 + t * I)‖⁻¹ ≤ C * Real.log (Real.log t) :=
  zeta_one_line_of_riemannHypothesis hRH
example (hRH : RiemannHypothesis) : ∃ C T : ℝ, ∀ t : ℝ, T ≤ t →
    ‖deriv riemannZeta (1 + t * I) / riemannZeta (1 + t * I)‖ ≤ C * Real.log (Real.log t) :=
  logDeriv_one_line_of_riemannHypothesis hRH
example (hRH : RiemannHypothesis) : ∃ E T : ℝ, 0 ≤ E ∧ 8 ≤ T ∧ ∀ u t : ℝ,
    1 ≤ u → u ≤ 2 → T ≤ t →
      ‖deriv riemannZeta (u + t * I) / riemannZeta (u + t * I)‖ ≤
        E + ∑ n ∈ Finset.range ⌈2 * Real.log t ^ (40 : ℝ)⌉₊, Λ n * (n : ℝ) ^ (-u) :=
  logDeriv_le_sum hRH
example (hRH : RiemannHypothesis) : ∃ C T : ℝ, ∀ t : ℝ, T ≤ |t| →
    ‖riemannZeta (1 + t * I)‖ ≤ C * Real.log (Real.log |t|) ∧
      ‖riemannZeta (1 + t * I)‖⁻¹ ≤ C * Real.log (Real.log |t|) :=
  zeta_one_line_abs_of_riemannHypothesis hRH
example (hRH : RiemannHypothesis) : ∃ C T : ℝ, ∀ t : ℝ, T ≤ |t| →
    ‖deriv riemannZeta (1 + t * I) / riemannZeta (1 + t * I)‖ ≤ C * Real.log (Real.log |t|) :=
  logDeriv_one_line_abs_of_riemannHypothesis hRH
