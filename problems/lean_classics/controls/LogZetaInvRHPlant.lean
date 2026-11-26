import LeanClassics.LogZetaInvRH
-- Control for LogZetaInvRH: every example before "Positive controls" MUST fail
-- (lines pinned in controls/plant_logzeta_inv_rh.sh); the positive controls after it MUST NOT.
open Complex LeanClassics.SBound LeanClassics.LogZetaInvRH

-- 1. one log log too many in the denominator: log T / (log log T)²
example (hRH : RiemannHypothesis) : ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T → ∀ σ : ℝ, 1 / 2 + 16 / Real.log (Real.log T) ≤ σ →
    |Real.log ‖riemannZeta (σ + T * I)‖| ≤ C * (Real.log T / Real.log (Real.log T) ^ 2) := abs_log_norm_zeta_le hRH
-- 2. unconditional (no RH hypothesis)
example : ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T → ∀ σ : ℝ, 1 / 2 + 16 / Real.log (Real.log T) ≤ σ →
    |Real.log ‖riemannZeta (σ + T * I)‖| ≤ C * (Real.log T / Real.log (Real.log T)) := abs_log_norm_zeta_le
-- 3. on the line itself (false: log |1/ζ| → +∞ at a zero)
example (hRH : RiemannHypothesis) : ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T → ∀ σ : ℝ, 1 / 2 ≤ σ →
    Real.log ‖(riemannZeta (σ + T * I))⁻¹‖ ≤ C * (Real.log T / Real.log (Real.log T)) := log_norm_inv_zeta_le hRH
-- 4. the explicit constant 13M + 123 (it is 13M + 124)
example (hRH : RiemannHypothesis) {M : ℝ}
    (hM : ∀ z : ℂ, 2 ≤ z.re → ‖logDeriv riemannZeta z‖ ≤ M) {x T σ : ℝ} (hx : 1 < x)
    (hℓ : 8 ≤ Real.log x) (hT : 2 ≤ T) (hσ : 1 / 2 + 8 / Real.log x ≤ σ) :
    |Real.log ‖riemannZeta (pt T σ)‖|
      ≤ 2 + (13 * M + 123) * (x * Real.log x + (Real.log (T + 3) + 5) / Real.log x) :=
  abs_log_norm_le_explicit hRH hM hx hℓ hT hσ
-- 5. a retyped hypothesis: start point 1/2 + 4/ℓ (what is proved needs 1/2 + 8/ℓ)
example (hRH : RiemannHypothesis) {M : ℝ}
    (hM : ∀ z : ℂ, 2 ≤ z.re → ‖logDeriv riemannZeta z‖ ≤ M) {x T σ₁ : ℝ} (hx : 1 < x)
    (hℓ : 8 ≤ Real.log x) (hT : 2 ≤ T) (h1 : 1 / 2 + 4 / Real.log x ≤ σ₁) (h2 : σ₁ ≤ 2) :
    ‖∫ σ in σ₁..2, logDeriv riemannZeta (pt T σ)‖
      ≤ (13 * M + 124) * (x * Real.log x + (Real.log (T + 3) + 5) / Real.log x) :=
  norm_integral_le_explicit hRH hM hx hℓ hT h1 h2
-- 6. |log |ζ(s)|| ≤ 2/5 on Re s ≥ 2 (false at s = 2: log ζ(2) = log(π²/6) ≈ 0.498)
example {s : ℂ} (hs : 2 ≤ s.re) : |Real.log ‖riemannZeta s‖| ≤ 2 / 5 := abs_log_norm_le_two hs
-- 7. the exponential form with exponent C log T / (log log T)²
example (hRH : RiemannHypothesis) : ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T → ∀ σ : ℝ, 1 / 2 + 16 / Real.log (Real.log T) ≤ σ →
      ‖(riemannZeta (σ + T * I))⁻¹‖ ≤ Real.exp (C * (Real.log T / Real.log (Real.log T) ^ 2)) ∧
      ‖riemannZeta (σ + T * I)‖ ≤ Real.exp (C * (Real.log T / Real.log (Real.log T))) :=
  norm_inv_zeta_le_exp hRH
-- 8. the fixed-σ big-O at σ = 1/2
example (hRH : RiemannHypothesis) :
    (fun T : ℝ => Real.log ‖(riemannZeta (((1 / 2 : ℝ) : ℂ) + T * I))⁻¹‖) =O[Filter.atTop]
      fun T => Real.log T / Real.log (Real.log T) :=
  log_norm_inv_zeta_isBigO (σ := 1 / 2) hRH (by norm_num)

-- Positive controls: the true statements, retyped, are accepted.
example (hRH : RiemannHypothesis) : ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T → ∀ σ : ℝ, 1 / 2 + 16 / Real.log (Real.log T) ≤ σ →
    |Real.log ‖riemannZeta (σ + T * I)‖| ≤ C * (Real.log T / Real.log (Real.log T)) := abs_log_norm_zeta_le hRH
example (hRH : RiemannHypothesis) : ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T → ∀ σ : ℝ, 1 / 2 + 16 / Real.log (Real.log T) ≤ σ →
    Real.log ‖(riemannZeta (σ + T * I))⁻¹‖ ≤ C * (Real.log T / Real.log (Real.log T)) := log_norm_inv_zeta_le hRH
example (hRH : RiemannHypothesis) : ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T → ∀ σ : ℝ, 1 / 2 + 16 / Real.log (Real.log T) ≤ σ →
      ‖(riemannZeta (σ + T * I))⁻¹‖ ≤ Real.exp (C * (Real.log T / Real.log (Real.log T))) ∧
      ‖riemannZeta (σ + T * I)‖ ≤ Real.exp (C * (Real.log T / Real.log (Real.log T))) :=
  norm_inv_zeta_le_exp hRH
example (hRH : RiemannHypothesis) : ∃ C T₀ : ℝ, ∀ t : ℝ, T₀ ≤ |t| →
    ∀ σ : ℝ, 1 / 2 + 16 / Real.log (Real.log |t|) ≤ σ →
      |Real.log ‖riemannZeta (σ + t * I)‖| ≤ C * (Real.log |t| / Real.log (Real.log |t|)) :=
  abs_log_norm_zeta_le_abs hRH
example (hRH : RiemannHypothesis) :
    (fun T : ℝ => Real.log ‖(riemannZeta (((3 / 4 : ℝ) : ℂ) + T * I))⁻¹‖) =O[Filter.atTop]
      fun T => Real.log T / Real.log (Real.log T) :=
  log_norm_inv_zeta_isBigO (σ := 3 / 4) hRH (by norm_num)
example {s : ℂ} (hs : 2 ≤ s.re) : |Real.log ‖riemannZeta s‖| ≤ 2 := abs_log_norm_le_two hs
