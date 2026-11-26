import LeanClassics.SiegelWalfiszUniform
-- Control for SiegelWalfiszUniform: every example before "Positive controls" MUST fail (lines pinned in
-- controls/plant_siegel_walfisz_uniform.sh); the retyped true statements after it MUST be accepted.
open LeanClassics.SiegelWalfiszB LeanClassics.SiegelWalfiszUniform LeanClassics.SiegelExplicit
-- 1. exponent b − 1/100 in place of b
example : ∃ C₀ : ℝ, ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), 1 < q → χ.IsPrimitive → ∀ b : ℝ, 1 / 2 ≤ b → b ≤ 1 → (∀ s : ℂ, b < s.re → DirichletCharacter.LFunction χ s ≠ 0) → ∀ x : ℝ, 16 ≤ x → ‖psiChi χ x‖ ≤ C₀ * (x ^ (b - 1 / 100) * Real.log ((q : ℝ) * x) ^ 2) := psiChi_le_uniform
-- 2. the q-dependence dropped: (log x)² in place of (log qx)²
example : ∃ C₀ : ℝ, ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), 1 < q → χ.IsPrimitive → ∀ b : ℝ, 1 / 2 ≤ b → b ≤ 1 → (∀ s : ℂ, b < s.re → DirichletCharacter.LFunction χ s ≠ 0) → ∀ x : ℝ, 16 ≤ x → ‖psiChi χ x‖ ≤ C₀ * (x ^ b * Real.log x ^ 2) := psiChi_le_uniform
-- 3. Liu exponent rounded DOWN
example (H : LiuDirichletHalfPlane) : ∃ C₀ : ℝ, ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), 1 < q → χ.IsPrimitive → ∀ x : ℝ, 16 ≤ x → ‖psiChi χ x‖ ≤ C₀ * (x ^ (874957019420098946 / 10 ^ 18 : ℝ) * Real.log ((q : ℝ) * x) ^ 2) := psiChi_le_uniform_of_liu H
-- 4. 6/7 in place of 7/8
example (H : OAIDirichletSevenEighths) : ∃ C₀ : ℝ, ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), 1 < q → χ.IsPrimitive → ∀ x : ℝ, 16 ≤ x → ‖psiChi χ x‖ ≤ C₀ * (x ^ (6 / 7 : ℝ) * Real.log ((q : ℝ) * x) ^ 2) := psiChi_le_uniform_of_oai H
-- 5. zero-count log q coefficient 15 in place of 16
example (Z : Zeta23.ZeroConfig) {A₀ Q : ℝ} (hA₀ : 1 ≤ A₀) (hQ : 1 ≤ Q) (hloc : ∀ t : ℝ, (Z.N t (t + 1) : ℝ) ≤ A₀ * Real.log (Q * (|t| + 3))) {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (s : Finset Z.carrier) : ∑ ρ ∈ s, (Z.mult ρ : ℝ) / (1 + |(ρ : ℂ).im|) ^ (1 + θ) ≤ 15 * A₀ * Real.log Q / θ + 112 * A₀ / θ ^ 2 := sum_mult_div_le_q Z hA₀ hQ hloc hθ0 hθ1 s
-- Positive controls
example : ∃ C₀ : ℝ, ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), 1 < q → χ.IsPrimitive → ∀ b : ℝ, 1 / 2 ≤ b → b ≤ 1 → (∀ s : ℂ, b < s.re → DirichletCharacter.LFunction χ s ≠ 0) → ∀ x : ℝ, 16 ≤ x → ‖psiChi χ x‖ ≤ C₀ * (x ^ b * Real.log ((q : ℝ) * x) ^ 2) := psiChi_le_uniform
example (H : LiuDirichletHalfPlane) : ∃ C₀ : ℝ, ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), 1 < q → χ.IsPrimitive → ∀ x : ℝ, 16 ≤ x → ‖psiChi χ x‖ ≤ C₀ * (x ^ (874957019420098947 / 10 ^ 18 : ℝ) * Real.log ((q : ℝ) * x) ^ 2) := psiChi_le_uniform_of_liu H
example (H : OAIDirichletSevenEighths) : ∃ C₀ : ℝ, ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), 1 < q → χ.IsPrimitive → ∀ x : ℝ, 16 ≤ x → ‖psiChi χ x‖ ≤ C₀ * (x ^ (7 / 8 : ℝ) * Real.log ((q : ℝ) * x) ^ 2) := psiChi_le_uniform_of_oai H
