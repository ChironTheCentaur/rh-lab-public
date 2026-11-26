import LeanClassics.VonKochQSharp
open LeanClassics.VonKochQ LeanClassics.VonKochQSharp
-- Planted control for LeanClassics.VonKochQSharp: errors expected at exactly lines 6 and 9.
-- P1: ‖k′‖₁ ≤ 2M + 1 (one below the proved 2M + 2) must not follow; P2: the η-term 15/4 lowered to 3.
theorem p1 {a η : ℝ} (hη : 0 < η) (ha : 1 / 2 ≤ a) :
    ∫ u, ‖deriv (k a η) u‖ ≤ 2 * M a η + 1 := by have := I1_sharp hη ha; linarith
theorem p2 {a η : ℝ} (hη : 0 < η) (ha : 1 / 2 ≤ a) :
    ∫ u, ‖deriv (deriv (k a η)) u‖ ≤ (3 / 2 + 3 / η) * M a η + 17 := by
  have := I2_sharp hη ha; linarith
-- Controls (must be accepted): the proved bounds, slightly loosened.
theorem ok1 {a η : ℝ} (hη : 0 < η) (ha : 1 / 2 ≤ a) :
    ∫ u, ‖deriv (k a η) u‖ ≤ 2 * M a η + 3 := by have := I1_sharp hη ha; linarith
theorem ok2 {a η : ℝ} (hη : 0 < η) (ha : 1 / 2 ≤ a) :
    ∫ u, ‖deriv (deriv (k a η)) u‖ ≤ (3 / 2 + 15 / 4 / η) * M a η + 18 := by
  have := I2_sharp hη ha; linarith
