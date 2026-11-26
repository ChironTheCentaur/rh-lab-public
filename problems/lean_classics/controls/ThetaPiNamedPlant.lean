import LeanClassics.ThetaPiNamed
open LeanClassics.ThetaPiNamed LeanClassics.PsiSharpConst LeanClassics.QuasiRH LeanClassics.SBMGen
-- Control for ThetaPiNamed: every example before "Positive controls" MUST fail
-- (lines pinned in controls/plant_theta_pi_named.sh); the positive controls after it MUST NOT.
-- 1. the θ constant one smaller
example : Ctheta = 173098598404 := by rw [Ctheta_eq]
-- 2. θ bound with half the constant
example (H : OAIQuasiRH) (hlow : NoLowZeros) : ∀ t : ℝ, 2 ≤ t →
    |Chebyshev.theta t - t| ≤ 86549299202 * (t ^ (7 / 8 : ℝ) * Real.log t ^ 2) := by
  rw [show (86549299202 : ℝ) = Ctheta / 2 by norm_num [Ctheta_eq]]; exact theta_explicit_sharp_oai H hlow
-- 3. θ from ψ without the +1 for ψ − θ
example {b : ℝ} (h12 : 1 / 2 ≤ b) {A : ℝ} (hA : 100 ≤ A)
    (hψ : ∀ x : ℝ, 16 ≤ x → |Chebyshev.psi x - x| ≤ A * (x ^ b * Real.log x ^ 2)) :
    ∀ t : ℝ, 2 ≤ t → |Chebyshev.theta t - t| ≤ A * (t ^ b * Real.log t ^ 2) := theta_le_of h12 hA hψ
-- 4. Kpi78 with factor 2 in place of 3
example : Kpi78 = 2 * Ctheta := by rw [Kpi78]
-- 5. the 7/8 π bound with Kpi78 / 2
example (H : OAIQuasiRH) (hlow : NoLowZeros) : ∀ x : ℝ, 2 ≤ x →
    |(Nat.primeCounting ⌊x⌋₊ : ℝ) - ∫ t in (2 : ℝ)..x, 1 / Real.log t|
      ≤ 259647897607 * (x ^ (7 / 8 : ℝ) * Real.log x) := by
  rw [show (259647897607 : ℝ) = Kpi78 / 2 by norm_num [Kpi78_eq]]; exact primeCounting_explicit_sharp_oai H hlow
-- 6. Kpi78 at b = 1/2 (needs b ≥ 87/100)
example (hRH : RiemannHypothesis) (hlow : NoLowZeros) : ∀ x : ℝ, 2 ≤ x →
    |(Nat.primeCounting ⌊x⌋₊ : ℝ) - ∫ t in (2 : ℝ)..x, 1 / Real.log t|
      ≤ Kpi78 * (x ^ (1 / 2 : ℝ) * Real.log x) :=
  primeCounting_explicit_sharp (riemannHypothesis_iff_zeroFreeRight_half.1 hRH) (by norm_num) (by norm_num) hlow
-- 7. the gap constant one smaller
example : Cgap = 865492992025 := by rw [Cgap_eq]
-- 8. the gap range starting at 10^149
example (H : OAIQuasiRH) (hlow : NoLowZeros) : ∀ x : ℝ, 10 ^ 149 ≤ x →
    ∃ p : ℕ, p.Prime ∧ x < p ∧ (p : ℝ) ≤ x + Cgap * (x ^ (7 / 8 : ℝ) * Real.log x ^ 2) := by
  rw [show ((10 : ℝ) ^ 149) = X0gap by norm_num [X0gap]]; exact prime_gap_explicit_sharp_oai H hlow
-- 9. the gap at b = 9/10 (needs b ≤ 7/8)
example {b : ℝ} (hb : ZeroFreeRight (9 / 10)) (hlow : NoLowZeros) : ∀ x : ℝ, X0gap ≤ x →
    ∃ p : ℕ, p.Prime ∧ x < p ∧ (p : ℝ) ≤ x + Cgap * (x ^ (9 / 10 : ℝ) * Real.log x ^ 2) :=
  prime_gap_explicit_sharp hb (by norm_num) hlow
-- 10. no low-zero hypothesis
example (H : OAIQuasiRH) : ∀ t : ℝ, 2 ≤ t →
    |Chebyshev.theta t - t| ≤ Ctheta * (t ^ (7 / 8 : ℝ) * Real.log t ^ 2) := theta_explicit_sharp_oai H

-- Positive controls: the true statements, retyped with the numeral, are accepted.
example : Ctheta = 173098598405 := Ctheta_eq
example : Kpi78 = 519295795215 := Kpi78_eq
example : Cgap = 865492992026 := Cgap_eq
example (H : LiuHalfPlane) (hlow : NoLowZeros) : ∀ x : ℝ, 2 ≤ x →
    |(Nat.primeCounting ⌊x⌋₊ : ℝ) - ∫ t in (2 : ℝ)..x, 1 / Real.log t|
      ≤ 519295795215 * (x ^ (874957019420098947 / 10 ^ 18 : ℝ) * Real.log x) := by
  rw [← Kpi78_eq]; exact primeCounting_explicit_sharp_liu H hlow
example (H : OAIQuasiRH) (hlow : NoLowZeros) : ∀ x : ℝ, 10 ^ 150 ≤ x →
    ∃ p : ℕ, p.Prime ∧ x < p ∧ (p : ℝ) ≤ x + 865492992026 * (x ^ (7 / 8 : ℝ) * Real.log x ^ 2) := by
  rw [← Cgap_eq, show ((10 : ℝ) ^ 150) = X0gap by norm_num [X0gap]]; exact prime_gap_explicit_sharp_oai H hlow
