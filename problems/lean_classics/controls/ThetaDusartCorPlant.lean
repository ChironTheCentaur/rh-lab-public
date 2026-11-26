import LeanClassics.ThetaDusartCor
open LeanClassics.ThetaDusartCor LeanClassics.MertensThirdTheta Real
-- Planted control for LeanClassics.ThetaDusartCor: errors expected at exactly lines 6, 9 and 12.
-- P1: the gap constant lowered from 2a + 1 = 7 to 6 must not follow from prime_gap_three.
example (hθ : ThetaDusart 3 2000) {x : ℝ} (hx : 2000 ≤ x) :
    ∃ p : ℕ, p.Prime ∧ x < p ∧ (p : ℝ) ≤ x + 6 * x / log x ^ 2 := prime_gap_three hθ hx
-- P2: the pi(x) bound started below 4000 must not follow from primeCounting_gt_three.
example (hθ : ThetaDusart 3 2000) {x : ℝ} (hx : 3999 ≤ x) :
    x / log x < (Nat.primeCounting ⌊x⌋₊ : ℝ) := primeCounting_gt_three hθ hx
-- P3: the strict size condition a(2a+1) < log² Y weakened to ≤ must be rejected.
example {a Y x : ℝ} (ha : 0 ≤ a) (hY : 1 < Y) (hbig : a * (2 * a + 1) ≤ log Y ^ 2) (hθ : ThetaDusart a Y) (hx : Y ≤ x) :
    ∃ p : ℕ, p.Prime ∧ x < p ∧ (p : ℝ) ≤ x + (2 * a + 1) * x / log x ^ 2 := prime_gap_of_thetaDusart ha hY hbig hθ hx
-- Controls (must be accepted): the shipped statements.
example (hθ : ThetaDusart 3 2000) {x : ℝ} (hx : 2000 ≤ x) :
    ∃ p : ℕ, p.Prime ∧ x < p ∧ (p : ℝ) ≤ x + 7 * x / log x ^ 2 := prime_gap_three hθ hx
example (hθ : ThetaDusart 3 2000) {x : ℝ} (hx : 4000 ≤ x) :
    x / log x < (Nat.primeCounting ⌊x⌋₊ : ℝ) := primeCounting_gt_three hθ hx
