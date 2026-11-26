import LeanClassics.SiegelWalfiszAP
-- Control for SiegelWalfiszAP: every example before "Positive controls" MUST fail (lines pinned in
-- controls/plant_siegel_walfisz_ap.sh); the retyped true statements after it MUST be accepted.
open LeanClassics.SiegelWalfiszAP LeanClassics.SiegelExplicit
-- 1. exponent b − 1/100 in place of b
example {b : ℝ} (hb2 : 1 / 2 ≤ b) (hb1 : b ≤ 1) (hz : DirichletZeroFree b) : ∃ C : ℝ, ∀ (q : ℕ) [NeZero q] (a : ZMod q), IsUnit a → ∀ x : ℝ, 16 ≤ x → |psiAP q a x - x / q.totient| ≤ C * (x ^ (b - 1 / 100) * Real.log ((q : ℝ) * x) ^ 2) := psiAP_le hb2 hb1 hz
-- 2. main term x/q in place of x/φ(q)
example {b : ℝ} (hb2 : 1 / 2 ≤ b) (hb1 : b ≤ 1) (hz : DirichletZeroFree b) : ∃ C : ℝ, ∀ (q : ℕ) [NeZero q] (a : ZMod q), IsUnit a → ∀ x : ℝ, 16 ≤ x → |psiAP q a x - x / q| ≤ C * (x ^ b * Real.log ((q : ℝ) * x) ^ 2) := psiAP_le hb2 hb1 hz
-- 3. Liu exponent rounded DOWN
example (H : LiuDirichletHalfPlane) : ∃ C : ℝ, ∀ (q : ℕ) [NeZero q] (a : ZMod q), IsUnit a → ∀ x : ℝ, 16 ≤ x → |psiAP q a x - x / q.totient| ≤ C * (x ^ (874957019420098946 / 10 ^ 18 : ℝ) * Real.log ((q : ℝ) * x) ^ 2) := psiAP_le_of_liu H
-- 4. 6/7 in place of 7/8
example (H : OAIDirichletSevenEighths) : ∃ C : ℝ, ∀ (q : ℕ) [NeZero q] (a : ZMod q), IsUnit a → ∀ x : ℝ, 16 ≤ x → |psiAP q a x - x / q.totient| ≤ C * (x ^ (6 / 7 : ℝ) * Real.log ((q : ℝ) * x) ^ 2) := psiAP_le_of_oai H
-- 5. the unit hypothesis on a dropped
example {b : ℝ} (hb2 : 1 / 2 ≤ b) (hb1 : b ≤ 1) (hz : DirichletZeroFree b) : ∃ C : ℝ, ∀ (q : ℕ) [NeZero q] (a : ZMod q), ∀ x : ℝ, 16 ≤ x → |psiAP q a x - x / q.totient| ≤ C * (x ^ b * Real.log ((q : ℝ) * x) ^ 2) := psiAP_le hb2 hb1 hz
-- 6. non-coprime prime-power sum with coefficient 1 in place of 2 (false: q = N = 2)
example (q N : ℕ) (hq : q ≠ 0) : ∑ n ∈ (Finset.Ioc 0 N).filter (fun n => ¬ n.Coprime q), ArithmeticFunction.vonMangoldt n ≤ 1 * Real.log q * Real.log N := sum_not_coprime_le q N hq
-- Positive controls
example {b : ℝ} (hb2 : 1 / 2 ≤ b) (hb1 : b ≤ 1) (hz : DirichletZeroFree b) : ∃ C : ℝ, ∀ (q : ℕ) [NeZero q] (a : ZMod q), IsUnit a → ∀ x : ℝ, 16 ≤ x → |psiAP q a x - x / q.totient| ≤ C * (x ^ b * Real.log ((q : ℝ) * x) ^ 2) := psiAP_le hb2 hb1 hz
example (H : LiuDirichletHalfPlane) : ∃ C : ℝ, ∀ (q : ℕ) [NeZero q] (a : ZMod q), IsUnit a → ∀ x : ℝ, 16 ≤ x → |psiAP q a x - x / q.totient| ≤ C * (x ^ (874957019420098947 / 10 ^ 18 : ℝ) * Real.log ((q : ℝ) * x) ^ 2) := psiAP_le_of_liu H
example (H : OAIDirichletSevenEighths) : ∃ C : ℝ, ∀ (q : ℕ) [NeZero q] (a : ZMod q), IsUnit a → ∀ x : ℝ, 16 ≤ x → |psiAP q a x - x / q.totient| ≤ C * (x ^ (7 / 8 : ℝ) * Real.log ((q : ℝ) * x) ^ 2) := psiAP_le_of_oai H
example (q N : ℕ) (hq : q ≠ 0) : ∑ n ∈ (Finset.Ioc 0 N).filter (fun n => ¬ n.Coprime q), ArithmeticFunction.vonMangoldt n ≤ 2 * Real.log q * Real.log N := sum_not_coprime_le q N hq
