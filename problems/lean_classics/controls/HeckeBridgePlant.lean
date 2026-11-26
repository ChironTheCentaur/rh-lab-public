import LeanClassics.Hecke.Bridge
-- Control for HeckeBridge.Bridge: every example before "Positive controls" MUST fail (lines are pinned
-- in controls/plant_hecke_bridge.sh); the positive controls after it MUST NOT.
open OAI.SevenEighths.HeckeFamily HeckeBridge

-- 1. 1/3 instead of 1/6
example (χ : Character) {s : ℂ} (hs : 1 < s.re) : HasSum (fun z : ℤ × ℤ => (if z = 0 then 0 else elementCoeff χ (coordinateElement z.1 z.2) * ((z.1 ^ 2 - z.1 * z.2 + z.2 ^ 2 : ℤ) : ℂ) ^ (-s)) / 3) (LFunction χ s) := hasSum_LFunction_int χ hs
-- 2. norm form X² + XY + Y²
example (χ : Character) {s : ℂ} (hs : 1 < s.re) : HasSum (fun z : ℤ × ℤ => (if z = 0 then 0 else elementCoeff χ (coordinateElement z.1 z.2) * ((z.1 ^ 2 + z.1 * z.2 + z.2 ^ 2 : ℤ) : ℂ) ^ (-s)) / 6) (LFunction χ s) := hasSum_LFunction_int χ hs
-- 3. exponent −2s on the norm form
example (χ : Character) {s : ℂ} (hs : 1 < s.re) : HasSum (fun z : ℤ × ℤ => (if z = 0 then 0 else elementCoeff χ (coordinateElement z.1 z.2) * ((z.1 ^ 2 - z.1 * z.2 + z.2 ^ 2 : ℤ) : ℂ) ^ (-2 * s)) / 6) (LFunction χ s) := hasSum_LFunction_int χ hs
-- 4. half-plane Re s > 1/2
example (χ : Character) {s : ℂ} (hs : 1 / 2 < s.re) : HasSum (fun z : ℤ × ℤ => (if z = 0 then 0 else elementCoeff χ (coordinateElement z.1 z.2) * ((z.1 ^ 2 - z.1 * z.2 + z.2 ^ 2 : ℤ) : ℂ) ^ (-s)) / 6) (LFunction χ s) := hasSum_LFunction_int χ hs
-- 5. O form with |φ z| instead of |φ z|²
open scoped Classical in
example (χ : Character) (φ : K →+* ℂ) {s : ℂ} (hs : 1 < s.re) : HasSum (fun z : O => (if z = 0 then 0 else elementCoeff χ z * ((‖φ z‖ : ℝ) : ℂ) ^ (-s)) / 6) (LFunction χ s) := hasSum_LFunction χ φ hs
-- 6. differentiable at s = 1 with no hypothesis
example (χ : Character) {s : ℂ} (h0 : s ≠ 0) : DifferentiableAt ℂ (LFunction χ) s := differentiableAt_LFunction χ h0
-- 7. nonvanishing claimed at s = 1 too
open scoped Classical in
example (H : ∀ (χ : Character) {s : ℂ}, (7 / 8 : ℝ) < s.re → ¬ (χ.residue = 1 ∧ s = 1) → LFunction χ s ≠ 0) (χ : Character) (φ : K →+* ℂ) {G : ℂ → ℂ} (hG : DifferentiableOn ℂ G ({0, 1} : Set ℂ)ᶜ) (hD : ∀ s : ℂ, 1 < s.re → HasSum (fun z : O => (if z = 0 then 0 else elementCoeff χ z * ((‖φ z‖ ^ 2 : ℝ) : ℂ) ^ (-s)) / 6) (G s)) {s : ℂ} (hs : (7 / 8 : ℝ) < s.re) : G s ≠ 0 := continuation_ne_zero_of_oai H χ φ hG hD hs
-- 8. lattice coefficient χ(X + Y) instead of χ(X + Yω)
example (χ : Character) {s : ℂ} (hs : 1 < s.re) : HasSum (fun z : ℤ × ℤ => (if z = 0 then 0 else elementCoeff χ ((z.1 + z.2 : ℤ) : O) * ((z.1 ^ 2 - z.1 * z.2 + z.2 ^ 2 : ℤ) : ℂ) ^ (-s)) / 6) (LFunction χ s) := hasSum_LFunction_int χ hs

-- Positive controls (retyped true statements; MUST be accepted)
example (χ : Character) {s : ℂ} (hs : 1 < s.re) : HasSum (fun z : ℤ × ℤ => (if z = 0 then 0 else elementCoeff χ (coordinateElement z.1 z.2) * ((z.1 ^ 2 - z.1 * z.2 + z.2 ^ 2 : ℤ) : ℂ) ^ (-s)) / 6) (LFunction χ s) := hasSum_LFunction_int χ hs
open scoped Classical in
example (χ : Character) (φ : K →+* ℂ) {s : ℂ} (hs : 1 < s.re) : HasSum (fun z : O => (if z = 0 then 0 else elementCoeff χ z * ((‖φ z‖ ^ 2 : ℝ) : ℂ) ^ (-s)) / 6) (LFunction χ s) := hasSum_LFunction χ φ hs
