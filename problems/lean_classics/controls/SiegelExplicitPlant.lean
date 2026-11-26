import LeanClassics.SiegelExplicit
-- Control for SiegelExplicit: every example before "Positive controls" MUST fail (lines pinned in
-- controls/plant_siegel_explicit.sh); the retyped true statements after it MUST be accepted.
open LeanClassics.SiegelExplicit
-- 1. Liu constant with B_new rounded DOWN (874957019420098946/10^18): larger than cLiu, not what the proof gives
example (H : LiuDirichletHalfPlane) : ∀ (q : ℕ) [NeZero q], 3 ≤ q → ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive → χ ≠ 1 → (∀ a : ZMod q, (χ a).im = 0) → ∀ β : ℝ, 0 < β → β < 1 → χ.LFunction (β : ℂ) = 0 → (1 - 874957019420098946 / 10 ^ 18) * Real.log 3 ≤ (1 - β) * Real.log (q : ℝ) := real_zero_gap_of_liu H
-- 2. modulus 2 ≤ q instead of 3 ≤ q
example (H : LiuDirichletHalfPlane) : ∀ (q : ℕ) [NeZero q], 2 ≤ q → ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive → χ ≠ 1 → (∀ a : ZMod q, (χ a).im = 0) → ∀ β : ℝ, 0 < β → β < 1 → χ.LFunction (β : ℂ) = 0 → cLiu ≤ (1 - β) * Real.log (q : ℝ) := real_zero_gap_of_liu H
-- 3. 7/8 constant 1/7 instead of 1/8
example (H : OAIDirichletSevenEighths) : ∀ (q : ℕ) [NeZero q], 3 ≤ q → ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive → χ ≠ 1 → (∀ a : ZMod q, (χ a).im = 0) → ∀ β : ℝ, 0 < β → β < 1 → χ.LFunction (β : ℂ) = 0 → (1 / 7) * Real.log 3 ≤ (1 - β) * Real.log (q : ℝ) := real_zero_gap_of_oai H
-- 4. numeric bound 14/100 < cLiu (false: cLiu = 0.1373...)
example : (14 / 100 : ℝ) < cLiu := thirteen_hundredths_lt_cLiu
-- 5. the general half-plane step with log 2 in place of log 3
example {b : ℝ} (H : ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ), b < s.re → ¬(χ = 1 ∧ s = 1) → DirichletCharacter.LFunction χ s ≠ 0) {q : ℕ} [NeZero q] (hq : 3 ≤ q) (χ : DirichletCharacter ℂ q) {β : ℝ} (hβ1 : β < 1) (hz : DirichletCharacter.LFunction χ (β : ℂ) = 0) : (1 - b) * Real.log 4 ≤ (1 - β) * Real.log (q : ℝ) := real_zero_gap_of_halfPlane H hq χ hβ1 hz
-- Positive controls
example (H : LiuDirichletHalfPlane) : ∀ (q : ℕ) [NeZero q], 3 ≤ q → ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive → χ ≠ 1 → (∀ a : ZMod q, (χ a).im = 0) → ∀ β : ℝ, 0 < β → β < 1 → χ.LFunction (β : ℂ) = 0 → (1 - 874957019420098947 / 10 ^ 18) * Real.log 3 ≤ (1 - β) * Real.log (q : ℝ) := real_zero_gap_of_liu H
example (H : OAIDirichletSevenEighths) : ∀ (q : ℕ) [NeZero q], 3 ≤ q → ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive → χ ≠ 1 → (∀ a : ZMod q, (χ a).im = 0) → ∀ β : ℝ, 0 < β → β < 1 → χ.LFunction (β : ℂ) = 0 → (1 / 8) * Real.log 3 ≤ (1 - β) * Real.log (q : ℝ) := real_zero_gap_of_oai H
example : (13 / 100 : ℝ) < cLiu := thirteen_hundredths_lt_cLiu
