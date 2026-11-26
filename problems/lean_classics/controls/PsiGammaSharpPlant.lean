import LeanClassics.PsiGammaSharp
open LeanClassics.VonKochQ LeanClassics.PsiGammaSharp
-- Planted control for LeanClassics.PsiGammaSharp: errors expected at exactly lines 8 and 11.
-- P1: ‖k‖₁ ≤ M (the factor 2 dropped); P2: the Γ-term bound with 1/(2π) in place of 1/π. Neither follows.
theorem p1 {a η : ℝ} (hη : 0 < η) (ha : 0 ≤ a) : ∫ u, ‖k a η u‖ ≤ M a η := by
  have := integral_norm_k_sharp hη ha
  have hM : 0 < M a η := Real.exp_pos _
  linarith
theorem p2 {a η R : ℝ} (hη : 0 < η) (hR : 1 ≤ R) : ‖(1 / (2 * Real.pi) : ℂ) * ∫ r : ℝ, Zeta23.paperFT (k a η) r * (Zeta23.EF.gammaBracket r : ℂ)‖ ≤ (1 / (2 * Real.pi)) * ((∫ u, ‖k a η u‖) * L0 13 0 + (∫ u, ‖deriv (k a η) u‖) * (L0 13 0 * Real.log R + 13 * Real.log R ^ 2 / 2) + (∫ u, ‖deriv (deriv (k a η)) u‖) * ((L0 13 0 + 13 * (Real.log R + 1)) / R)) := by
  have := gamma_term_sharp (a := a) hη (by norm_num) le_rfl hR gammaBracket_le13
  linarith
-- Controls (must be accepted): the proved bounds, one plus 1, one with the repo's digamma constant 13.
theorem ok1 {a η : ℝ} (hη : 0 < η) (ha : 0 ≤ a) : ∫ u, ‖k a η u‖ ≤ 2 * M a η + 1 := by
  have := integral_norm_k_sharp hη ha
  linarith
theorem ok2 {a η R : ℝ} (hη : 0 < η) (hR : 1 ≤ R) : ‖(1 / (2 * Real.pi) : ℂ) * ∫ r : ℝ, Zeta23.paperFT (k a η) r * (Zeta23.EF.gammaBracket r : ℂ)‖ ≤ (1 / Real.pi) * ((∫ u, ‖k a η u‖) * L0 13 0 + (∫ u, ‖deriv (k a η) u‖) * (L0 13 0 * Real.log R + 13 * Real.log R ^ 2 / 2) + (∫ u, ‖deriv (deriv (k a η)) u‖) * ((L0 13 0 + 13 * (Real.log R + 1)) / R)) :=
  gamma_term_sharp hη (by norm_num) le_rfl hR gammaBracket_le13
