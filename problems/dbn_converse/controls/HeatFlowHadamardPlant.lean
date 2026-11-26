import DbnConverse
-- Control for HeatFlowHadamard: the lines marked FAIL must each fail; nothing else may.
open DbnConverse DbnConverse.HeatFlow DbnConverse.HeatFlow.Hadamard DeBruijnNewman Complex.Hadamard Real

-- 1. growth with the decay constant halved (480 → 240)
example (t : ℝ) (z : ℂ) : ‖H t z‖ ≤ 240 * Real.exp ((|t| + 1) ^ 2 / 16) * Real.exp ((1 + ‖z‖) * Real.sqrt (1 + ‖z‖)) := growth_H t z -- FAIL
-- 2. order claimed at most 1/2 from the 3/2 theorem
example (t : ℝ) : EntireOfOrderAtMost (1 / 2) (H t) := entireOfOrderAtMost_H t -- FAIL
-- 3. Hadamard product with P of degree 0 (no linear term) from the theorem
example (t : ℝ) : ∃ P : Polynomial ℂ, P.degree ≤ 0 ∧ ∀ z : ℂ, H t z = Complex.exp (P.eval z) * divisorCanonicalProduct 1 (H t) (Set.univ : Set ℂ) z := hadamard_H t -- FAIL
-- 4. genus-zero product (no compensators) from the theorem
example (t : ℝ) : ∃ P : Polynomial ℂ, P.degree ≤ 1 ∧ ∀ z : ℂ, H t z = Complex.exp (P.eval z) * divisorCanonicalProduct 0 (H t) (Set.univ : Set ℂ) z := hadamard_H t -- FAIL
-- 5. ∑ ‖z_k‖⁻¹ summable (false for order 1 with N(T) ~ T log T) from the theorem
example (t : ℝ) : Summable (fun p : divisorZeroIndex₀ (H t) (Set.univ : Set ℂ) => ‖divisorZeroIndex₀_val p‖⁻¹ ^ (1 : ℕ)) := summable_inv_sq_zeros t -- FAIL
-- 6. log-derivative without the compensators 1/z_k
example (t : ℝ) : ∃ P : Polynomial ℂ, P.degree ≤ 1 ∧ ∀ z : ℂ, H t z ≠ 0 → deriv (H t) z / H t z = P.derivative.eval z + ∑' p : divisorZeroIndex₀ (H t) (Set.univ : Set ℂ), 1 / (z - divisorZeroIndex₀_val p) := logDeriv_H_eq t -- FAIL
-- 7. log-derivative at a zero (hypothesis H z ≠ 0 dropped)
example (t : ℝ) : ∃ P : Polynomial ℂ, P.degree ≤ 1 ∧ ∀ z : ℂ, deriv (H t) z / H t z = P.derivative.eval z + ∑' p : divisorZeroIndex₀ (H t) (Set.univ : Set ℂ), (1 / (z - divisorZeroIndex₀_val p) + 1 / divisorZeroIndex₀_val p) := logDeriv_H_eq t -- FAIL
-- 8. u³ ≤ (π/8) e^{4u}
example {u : ℝ} (hu : 0 ≤ u) : u ^ 3 ≤ π / 8 * Real.exp (4 * u) := cube_le_exp hu -- FAIL
-- passing controls
example (t : ℝ) : EntireOfOrderAtMost (3 / 2) (H t) := entireOfOrderAtMost_H t
example (t : ℝ) : ∃ P : Polynomial ℂ, P.degree ≤ 1 ∧ ∀ z : ℂ, H t z = Complex.exp (P.eval z) * divisorCanonicalProduct 1 (H t) (Set.univ : Set ℂ) z := hadamard_H t
