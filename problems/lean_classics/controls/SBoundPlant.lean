import LeanClassics.SBoundGaps
-- Control for SBound*: every example before "Positive controls" MUST fail
-- (lines pinned in controls/plant_sbound.sh); the positive controls after it MUST NOT.
open Complex LeanClassics.SBound

-- 1. one log log too many in the denominator: log T / (log log T)²
example (hRH : RiemannHypothesis) : ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T → riemannZeta (1 / 2 + T * I) ≠ 0 →
    |S T| ≤ C * (Real.log T / Real.log (Real.log T) ^ 2) := S_bound hRH
-- 2. unconditional (no RH hypothesis)
example : ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T → riemannZeta (1 / 2 + T * I) ≠ 0 →
    |S T| ≤ C * (Real.log T / Real.log (Real.log T)) := S_bound
-- 3. at every height, including the ordinates of zeros
example (hRH : RiemannHypothesis) : ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T →
    |S T| ≤ C * (Real.log T / Real.log (Real.log T)) := S_bound hRH
-- 4. gaps O(1 / (log log T)²)
example (hRH : RiemannHypothesis) : ∃ A T₀ : ℝ, 0 < A ∧ ∀ T : ℝ, T₀ ≤ T →
    ∃ ρ : ℂ, riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ T < ρ.im ∧
      ρ.im ≤ T + A / Real.log (Real.log T) ^ 2 := zero_gap hRH
-- 5. absorption with (σ − 1/2) log x ≥ 4 (it needs 8)
example (hRH : RiemannHypothesis) {s : ℂ} (hs : 1 / 2 < s.re) (hs1 : s ≠ 1) {x : ℝ}
    (hx : 1 < x) (hδ : 4 ≤ (s.re - 1 / 2) * Real.log x) :
    ‖logDeriv riemannZeta s‖ ≤ 2 * ‖logDeriv riemannZeta (s + 2)‖ + 2 * ‖Ax x s‖ / Real.log x
      + 2 * ‖Rr s‖ + (‖1 / s‖ + ‖1 / (s - 1)‖ + ‖logDeriv Gammaℝ s‖) := absorb hRH hs hs1 hx hδ
-- 6. the segment bound with π/2 in place of π
example (hRH : RiemannHypothesis) {T δ : ℝ} (hT : 2 ≤ T) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (h0 : riemannZeta (pt T (1 / 2)) ≠ 0) :
    |∫ σ in (1 / 2 : ℝ)..(1 / 2 + δ), (logDeriv riemannZeta (pt T σ)).im|
      ≤ δ * (‖logDeriv riemannZeta (pt T (1 / 2 + δ))‖ + 2 + 2 * (Real.log (T + 3) + 5))
        + Real.pi / 2 * δ * Pv (pt T (1 / 2 + δ)) := abs_integral_segment_le hRH hT hδ0 hδ1 h0
-- 7. the explicit constant 13M + 123 (it is 13M + 124)
example (hRH : RiemannHypothesis) {M : ℝ}
    (hM : ∀ z : ℂ, 2 ≤ z.re → ‖logDeriv riemannZeta z‖ ≤ M) {x T : ℝ} (hx : 1 < x)
    (hℓ : 8 ≤ Real.log x) (hT : 2 ≤ T) (h0 : riemannZeta (pt T (1 / 2)) ≠ 0) :
    |∫ σ in (1 / 2 : ℝ)..2, (logDeriv riemannZeta (σ + T * I)).im|
      ≤ (13 * M + 123) * (x * Real.log x + (Real.log (T + 3) + 5) / Real.log x) :=
  abs_integral_le_explicit hRH hM hx hℓ hT h0
-- 8. the exponential integral ≤ 1/(2ℓ) (it is ≤ 1/ℓ)
example {ℓ σ₁ : ℝ} (hℓ : 0 < ℓ) (h1 : 1 / 2 ≤ σ₁) :
    ∫ σ in σ₁..2, Real.exp (-(ℓ * (σ - 1 / 2))) ≤ 1 / (2 * ℓ) := integral_exp_le hℓ h1
-- 9. the vertical side |arg ζ(2 + iT)| ≤ π/4 (it is < π/2)
example (T : ℝ) : |(I * (∫ t in (0 : ℝ)..T, logDeriv riemannZeta (2 + t * I))).im| ≤ Real.pi / 4 :=
  abs_vertical_le T

-- Positive controls: the true statements, retyped, are accepted.
example (hRH : RiemannHypothesis) : ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T → riemannZeta (1 / 2 + T * I) ≠ 0 →
    |S T| ≤ C * (Real.log T / Real.log (Real.log T)) := S_bound hRH
example (hRH : RiemannHypothesis) : ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T →
    riemannZeta (1 / 2 + T * I) ≠ 0 →
    |(I * (∫ t in (0 : ℝ)..T, deriv riemannZeta (2 + t * I) / riemannZeta (2 + t * I))
      - ∫ σ in (1 / 2 : ℝ)..2, deriv riemannZeta (σ + T * I) / riemannZeta (σ + T * I)).im
        / Real.pi| ≤ C * (Real.log T / Real.log (Real.log T)) := riemannHypothesis_S_bound hRH
example (hRH : RiemannHypothesis) : ∃ A T₀ : ℝ, 0 < A ∧ ∀ T : ℝ, T₀ ≤ T →
    ∃ ρ : ℂ, riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ T < ρ.im ∧
      ρ.im ≤ T + A / Real.log (Real.log T) := zero_gap hRH
example (T : ℝ) : S T = LeanClassics.S1.S T := S_eq_S1 T
example {ℓ σ₁ : ℝ} (hℓ : 0 < ℓ) (h1 : 1 / 2 ≤ σ₁) :
    ∫ σ in σ₁..2, Real.exp (-(ℓ * (σ - 1 / 2))) ≤ 1 / ℓ := integral_exp_le hℓ h1
example (T : ℝ) : |(I * (∫ t in (0 : ℝ)..T, logDeriv riemannZeta (2 + t * I))).im| ≤ Real.pi / 2 :=
  abs_vertical_le T
