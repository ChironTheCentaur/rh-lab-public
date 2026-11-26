import LeanClassics.SiegelWalfiszB
-- Control for SiegelWalfiszB: every example before "Positive controls" MUST fail (lines pinned in
-- controls/plant_siegel_walfisz_b.sh); the retyped true statements after it MUST be accepted.
open LeanClassics.SiegelWalfiszB LeanClassics.SiegelExplicit
-- 1. exponent b − 1/100 in place of b (a power saving the proof does not give)
example {q : ℕ} [NeZero q] (hq : 1 < q) (χ : DirichletCharacter ℂ q) (hprim : χ.IsPrimitive) {b : ℝ} (hb2 : 1 / 2 ≤ b) (hb1 : b ≤ 1) (hz : ∀ s : ℂ, b < s.re → DirichletCharacter.LFunction χ s ≠ 0) : ∃ C : ℝ, ∀ x : ℝ, 16 ≤ x → ‖psiChi χ x‖ ≤ C * (x ^ (b - 1 / 100) * Real.log x ^ 2) := psiChi_le hq χ hprim hb2 hb1 hz
-- 2. Liu exponent rounded DOWN (874957019420098946/10^18)
example (H : LiuDirichletHalfPlane) {q : ℕ} [NeZero q] (hq : 1 < q) (χ : DirichletCharacter ℂ q) (hprim : χ.IsPrimitive) : ∃ C : ℝ, ∀ x : ℝ, 16 ≤ x → ‖psiChi χ x‖ ≤ C * (x ^ (874957019420098946 / 10 ^ 18 : ℝ) * Real.log x ^ 2) := psiChi_le_of_liu H hq χ hprim
-- 3. 6/7 in place of 7/8 for the openai/math instance
example (H : OAIDirichletSevenEighths) {q : ℕ} [NeZero q] (hq : 1 < q) (χ : DirichletCharacter ℂ q) (hprim : χ.IsPrimitive) : ∃ C : ℝ, ∀ x : ℝ, 16 ≤ x → ‖psiChi χ x‖ ≤ C * (x ^ (6 / 7 : ℝ) * Real.log x ^ 2) := psiChi_le_of_oai H hq χ hprim
-- 4. primitivity dropped (the χ explicit formula needs it)
example {q : ℕ} [NeZero q] (hq : 1 < q) (χ : DirichletCharacter ℂ q) {b : ℝ} (hb2 : 1 / 2 ≤ b) (hb1 : b ≤ 1) (hz : ∀ s : ℂ, b < s.re → DirichletCharacter.LFunction χ s ≠ 0) : ∃ C : ℝ, ∀ x : ℝ, 16 ≤ x → ‖psiChi χ x‖ ≤ C * (x ^ b * Real.log x ^ 2) := psiChi_le hq χ hb2 hb1 hz
-- 5. zero-count constant 111 in place of 112
example (Z : Zeta23.ZeroConfig) {A₀ : ℝ} (hA₀ : 1 ≤ A₀) (hloc : ∀ t : ℝ, (Z.N t (t + 1) : ℝ) ≤ A₀ * Real.log (|t| + 3)) {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (s : Finset Z.carrier) : ∑ ρ ∈ s, (Z.mult ρ : ℝ) / (1 + |(ρ : ℂ).im|) ^ (1 + θ) ≤ 111 * A₀ / θ ^ 2 := sum_mult_div_le Z hA₀ hloc hθ0 hθ1 s
-- Positive controls
example {q : ℕ} [NeZero q] (hq : 1 < q) (χ : DirichletCharacter ℂ q) (hprim : χ.IsPrimitive) {b : ℝ} (hb2 : 1 / 2 ≤ b) (hb1 : b ≤ 1) (hz : ∀ s : ℂ, b < s.re → DirichletCharacter.LFunction χ s ≠ 0) : ∃ C : ℝ, ∀ x : ℝ, 16 ≤ x → ‖psiChi χ x‖ ≤ C * (x ^ b * Real.log x ^ 2) := psiChi_le hq χ hprim hb2 hb1 hz
example (H : LiuDirichletHalfPlane) {q : ℕ} [NeZero q] (hq : 1 < q) (χ : DirichletCharacter ℂ q) (hprim : χ.IsPrimitive) : ∃ C : ℝ, ∀ x : ℝ, 16 ≤ x → ‖psiChi χ x‖ ≤ C * (x ^ (874957019420098947 / 10 ^ 18 : ℝ) * Real.log x ^ 2) := psiChi_le_of_liu H hq χ hprim
example (H : OAIDirichletSevenEighths) {q : ℕ} [NeZero q] (hq : 1 < q) (χ : DirichletCharacter ℂ q) (hprim : χ.IsPrimitive) : ∃ C : ℝ, ∀ x : ℝ, 16 ≤ x → ‖psiChi χ x‖ ≤ C * (x ^ (7 / 8 : ℝ) * Real.log x ^ 2) := psiChi_le_of_oai H hq χ hprim
example {q : ℕ} (χ : DirichletCharacter ℂ q) (x : ℝ) : psiChi χ x = ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * χ (n : ZMod q) := rfl
