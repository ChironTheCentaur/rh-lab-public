import LeanClassics.SiegelWalfiszNamed
-- Control for SiegelWalfiszNamed: every example before "Positive controls" MUST fail (lines pinned in
-- controls/plant_siegel_walfisz_named.sh); the retyped true statements after it MUST be accepted.
open LeanClassics.SiegelWalfiszNamed LeanClassics.SiegelWalfiszAP LeanClassics.SiegelExplicit
-- 1. C0named off by one
example : C0named = 7135749734405 := C0named_eq
-- 2. the χ local-count constant 81 in place of 87 (A0chi ≈ 81.26)
example : A0chi ≤ 81 := A0chi_le
-- 3. digamma constant 12 in place of Cdchi = 13
example (κ : ℕ) (hκ : κ ≤ 1) (r : ℝ) : |(Complex.digamma (1 / 4 + (κ : ℂ) / 2 + Complex.I * r / 2)).re| ≤ 12 * Real.log (2 + |r|) := digammaBracket_named κ hκ r
-- 4. rung 2 with C0named − 1
example : ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), 1 < q → χ.IsPrimitive → ∀ b : ℝ, 1 / 2 ≤ b → b ≤ 1 → (∀ s : ℂ, b < s.re → DirichletCharacter.LFunction χ s ≠ 0) → ∀ x : ℝ, 16 ≤ x → ‖LeanClassics.SiegelWalfiszB.psiChi χ x‖ ≤ (C0named - 1) * (x ^ b * Real.log ((q : ℝ) * x) ^ 2) := psiChi_le_named
-- 5. rung 3 with exponent b − 1/100
example {b : ℝ} (hb2 : 1 / 2 ≤ b) (hb1 : b ≤ 1) (hz : DirichletZeroFree b) : ∀ (q : ℕ) [NeZero q] (a : ZMod q), IsUnit a → ∀ x : ℝ, 16 ≤ x → |psiAP q a x - x / q.totient| ≤ CAPnamed * (x ^ (b - 1 / 100) * Real.log ((q : ℝ) * x) ^ 2) := psiAP_le_named hb2 hb1 hz
-- 6. CAPnamed2 off by one
example : CAPnamed2 = 7308848332811 := CAPnamed2_eq
-- Positive controls
example : C0named = 7135749734406 := C0named_eq
example : CAPnamed2 = 7308848332812 := CAPnamed2_eq
example (H : LiuDirichletHalfPlane) : ∀ (q : ℕ) [NeZero q] (a : ZMod q), IsUnit a → ∀ x : ℝ, 16 ≤ x → |psiAP q a x - x / q.totient| ≤ CAPnamed * (x ^ (874957019420098947 / 10 ^ 18 : ℝ) * Real.log ((q : ℝ) * x) ^ 2) := psiAP_le_named_liu H
example : A0chi ≤ 87 := A0chi_le
