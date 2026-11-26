import LeanClassics.PsiHighTail
open LeanClassics.PsiHighTail LeanClassics.PsiHeightSplit Zeta23
-- Planted control for LeanClassics.PsiHighTail: errors expected at exactly lines 8 and 12.
-- P1: the conjugation factor 2 dropped; P2: the height floor lowered from 12 to 4. Neither follows.
theorem p1 {T : ℝ} (hT : 12 ≤ T) :
    ∑' ρ : zetaZeroConfig.carrier, highTerm T ρ ≤ tailB T := by
  have := tsum_highTerm_le hT
  linarith
theorem p2 {T : ℝ} (hT : 4 ≤ T) :
    ∑' ρ : zetaZeroConfig.carrier, highTerm T ρ ≤ 2 * tailB T := by
  have := tsum_highTerm_le (T := T)
  exact this hT
-- Controls (must be accepted): the proved bound plus 1, and one finite window sum.
theorem ok1 {T : ℝ} (hT : 12 ≤ T) :
    ∑' ρ : zetaZeroConfig.carrier, highTerm T ρ ≤ 2 * tailB T + 1 := by
  have := tsum_highTerm_le hT
  linarith
theorem ok2 {T : ℝ} (hT : 12 ≤ T) (n : ℕ) : LeanClassics.RvM.W LeanClassics.RvM.w2 T (Uj T n) ≤ tailB T :=
  W2_le hT n
