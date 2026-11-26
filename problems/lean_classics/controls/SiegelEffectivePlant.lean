import LeanClassics.SiegelEffective
-- Control for SiegelEffective: every example before "Positive controls" MUST fail (lines pinned in
-- controls/plant_siegel_effective.sh); the retyped true statements after it MUST be accepted.
open LeanClassics.SiegelExplicit LeanClassics.SiegelEffective
-- 1. outer constant 4/(1-b)+2 in place of Dout b = 8/(1-b)+2
example {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b < 1) (H : LZeroFreeRight χ b) {η : ℝ} (hη0 : 0 < η) (hη : η ≤ 1 / 4) : (1 / 3 : ℝ) * Real.exp (-(Ain η ^ (1 - thetaE b η) * ((4 / (1 - b) + 2) * Real.log (24 * q)) ^ thetaE b η)) ≤ ‖χ.LFunction 1‖ := norm_LFunction_one_ge hχ hb0 hb1 H hη0 hη
-- 2. log (12 q) in place of log (24 q)
example {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b < 1) (H : LZeroFreeRight χ b) {η : ℝ} (hη0 : 0 < η) (hη : η ≤ 1 / 4) : (1 / 3 : ℝ) * Real.exp (-(Ain η ^ (1 - thetaE b η) * (Dout b * Real.log (12 * q)) ^ thetaE b η)) ≤ ‖χ.LFunction 1‖ := norm_LFunction_one_ge hχ hb0 hb1 H hη0 hη
-- 3. η ≤ 1/2 in place of η ≤ 1/4
example {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b < 1) (H : LZeroFreeRight χ b) {η : ℝ} (hη0 : 0 < η) (hη : η ≤ 1 / 2) : (1 / 3 : ℝ) * Real.exp (-(Ain η ^ (1 - thetaE b η) * (Dout b * Real.log (24 * q)) ^ thetaE b η)) ≤ ‖χ.LFunction 1‖ := norm_LFunction_one_ge hχ hb0 hb1 H hη0 hη
-- 4. q^(-ε/2) in place of q^(-ε)
example (H : LiuDirichletHalfPlane) {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) {ε : ℝ} (hε : 0 < ε) : Csieg bLiuD (1 / 4) ε * (q : ℝ) ^ (-ε / 2) ≤ ‖χ.LFunction 1‖ := norm_LFunction_one_ge_rpow_of_liu H hχ hε
-- 5. b ≤ 1 in place of b < 1
example {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (H : LZeroFreeRight χ b) {η : ℝ} (hη0 : 0 < η) (hη : η ≤ 1 / 4) : (1 / 3 : ℝ) * Real.exp (-(Ain η ^ (1 - thetaE b η) * (Dout b * Real.log (24 * q)) ^ thetaE b η)) ≤ ‖χ.LFunction 1‖ := norm_LFunction_one_ge hχ hb0 hb1 H hη0 hη
-- Positive controls
example {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b < 1) (H : LZeroFreeRight χ b) {η : ℝ} (hη0 : 0 < η) (hη : η ≤ 1 / 4) : (1 / 3 : ℝ) * Real.exp (-(Ain η ^ (1 - thetaE b η) * ((8 / (1 - b) + 2) * Real.log (24 * q)) ^ thetaE b η)) ≤ ‖χ.LFunction 1‖ := norm_LFunction_one_ge hχ hb0 hb1 H hη0 hη
example (H : LiuDirichletHalfPlane) {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) {ε : ℝ} (hε : 0 < ε) : Csieg bLiuD (1 / 4) ε * (q : ℝ) ^ (-ε) ≤ ‖χ.LFunction 1‖ := norm_LFunction_one_ge_rpow_of_liu H hχ hε
