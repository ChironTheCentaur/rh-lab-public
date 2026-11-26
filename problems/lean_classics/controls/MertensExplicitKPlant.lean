import LeanClassics.MertensExplicitK
open LeanClassics.MertensExplicitK LeanClassics.MertensB LeanClassics.RHLindelof LeanClassics.SBMGen Complex
-- Control for MertensExplicitK: every example before "Positive controls" MUST fail
-- (lines pinned in controls/plant_mertens_explicit_k.sh); the positive controls after it MUST NOT.
-- 1. the growth constant one smaller (K = 4)
example {s : ℂ} (h0 : 1 / 2 ≤ s.re) (ht : 4 ≤ |s.im|) : ‖riemannZeta s‖ ≤ 4 * |s.im| := by
  have := norm_zeta_le_five h0 ht; linarith
-- 2. Z(5/4) bound one half smaller
example : LeanClassics.RHLindelof.Z (5 / 4) ≤ 6 := by
  have := Z_five_quarters_le; linarith
-- 3. no 1/2 ≤ Re s hypothesis
example {s : ℂ} (ht : 4 ≤ |s.im|) : ‖riemannZeta s‖ ≤ 5 * |s.im| := norm_zeta_le_five (by assumption) ht
-- 4. strip bound pushed to Re s ≤ 3
example {s : ℂ} (h0 : 1 / 2 ≤ s.re) (h3 : s.re ≤ 3) (ht : 2 ≤ |s.im|) : ‖riemannZeta s‖ ≤ 2 + 4 * |s.im| :=
  norm_zeta_le_strip h0 h3 ht
-- 5. the 1/ζ constant 45/2 replaced by 44/2
example {b : ℝ} (hH : ZeroFreeRight b) (hb₀ : 1 / 2 ≤ b) (hb₁ : b < 1) {δ : ℝ} (hδ0 : 0 < δ)
    (hδ : δ ≤ (1 - b) / 4) {t : ℝ} (ht : 6 ≤ t) {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ (2 - b) - 2 * δ) :
    ‖riemannZeta (((2 - r : ℝ) : ℂ) + t * I)‖⁻¹ ≤ 3 * Real.exp (4 * Real.log (44 / 2) +
      (4 * Real.log (44 / 2)) ^ (1 - thetaB b δ) * (6 * Real.log (30 * t) / δ) ^ (thetaB b δ)) :=
  inv_bound_explicit hH hb₀ hb₁ hδ0 hδ ht hr0 hr
-- 6. log(30 t) replaced by log(29 t)
example {b : ℝ} (hH : ZeroFreeRight b) (hb₀ : 1 / 2 ≤ b) (hb₁ : b < 1) {δ : ℝ} (hδ0 : 0 < δ)
    (hδ : δ ≤ (1 - b) / 4) {t : ℝ} (ht : 6 ≤ t) {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ (2 - b) - 2 * δ) :
    ‖riemannZeta (((2 - r : ℝ) : ℂ) + t * I)‖⁻¹ ≤ 3 * Real.exp (4 * Real.log (45 / 2) +
      (4 * Real.log (45 / 2)) ^ (1 - thetaB b δ) * (6 * Real.log (29 * t) / δ) ^ (thetaB b δ)) :=
  inv_bound_explicit hH hb₀ hb₁ hδ0 hδ ht hr0 hr
-- 7. 1/ζ bound with the range of r widened past 2 − b − 2δ
example {b : ℝ} (hH : ZeroFreeRight b) (hb₀ : 1 / 2 ≤ b) (hb₁ : b < 1) {δ : ℝ} (hδ0 : 0 < δ)
    (hδ : δ ≤ (1 - b) / 4) {t : ℝ} (ht : 6 ≤ t) {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ (2 - b) - δ) :
    ‖riemannZeta (((2 - r : ℝ) : ℂ) + t * I)‖⁻¹ ≤ 3 * Real.exp (4 * Real.log (45 / 2) +
      (4 * Real.log (45 / 2)) ^ (1 - thetaB b δ) * (6 * Real.log (30 * t) / δ) ^ (thetaB b δ)) :=
  inv_bound_explicit hH hb₀ hb₁ hδ0 hδ ht hr0 hr
-- Positive controls (MUST be accepted): the true statements, retyped.
example {s : ℂ} (h0 : 1 / 2 ≤ s.re) (ht : 4 ≤ |s.im|) : ‖riemannZeta s‖ ≤ 5 * |s.im| := norm_zeta_le_five h0 ht
example : LeanClassics.RHLindelof.Z (5 / 4) ≤ 13 / 2 := Z_five_quarters_le
example {s : ℂ} (h0 : 1 / 2 ≤ s.re) (h2 : s.re ≤ 2) (ht : 2 ≤ |s.im|) : ‖riemannZeta s‖ ≤ 2 + 4 * |s.im| :=
  norm_zeta_le_strip h0 h2 ht
example {b : ℝ} (hH : ZeroFreeRight b) (hb₀ : 1 / 2 ≤ b) (hb₁ : b < 1) {δ : ℝ} (hδ0 : 0 < δ)
    (hδ : δ ≤ (1 - b) / 4) {t : ℝ} (ht : 6 ≤ t) {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ (2 - b) - 2 * δ) :
    ‖riemannZeta (((2 - r : ℝ) : ℂ) + t * I)‖⁻¹ ≤ 3 * Real.exp (4 * Real.log (45 / 2) +
      (4 * Real.log (45 / 2)) ^ (1 - thetaB b δ) * (6 * Real.log (30 * t) / δ) ^ (thetaB b δ)) :=
  inv_bound_explicit hH hb₀ hb₁ hδ0 hδ ht hr0 hr
