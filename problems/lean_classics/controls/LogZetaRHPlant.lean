import LeanClassics.LogZetaRH
-- Control for LogZetaRH: every example before "Positive controls" MUST fail
-- (lines pinned in controls/plant_logzeta_rh.sh); the positive controls after it MUST NOT.
open Complex LeanClassics.SBound LeanClassics.LogZetaRH

-- 1. one log log too many in the denominator: log T / (log log T)²
example (hRH : RiemannHypothesis) : ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T →
    Real.log ‖riemannZeta (1 / 2 + T * I)‖ ≤ C * (Real.log T / Real.log (Real.log T) ^ 2) := log_norm_zeta_half_le hRH
-- 2. unconditional (no RH hypothesis)
example : ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T →
    Real.log ‖riemannZeta (1 / 2 + T * I)‖ ≤ C * (Real.log T / Real.log (Real.log T)) := log_norm_zeta_half_le
-- 3. two-sided (false: log |ζ| → −∞ at a zero)
example (hRH : RiemannHypothesis) : ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T →
    |Real.log ‖riemannZeta (1 / 2 + T * I)‖| ≤ C * (Real.log T / Real.log (Real.log T)) := log_norm_zeta_half_le hRH
-- 4. the explicit constant 13M + 123 (it is 13M + 124)
example (hRH : RiemannHypothesis) {M : ℝ}
    (hM : ∀ z : ℂ, 2 ≤ z.re → ‖logDeriv riemannZeta z‖ ≤ M) {x T : ℝ} (hx : 1 < x)
    (hℓ : 8 ≤ Real.log x) (hT : 2 ≤ T) (h0 : riemannZeta (pt T (1 / 2)) ≠ 0) :
    Real.log ‖riemannZeta (pt T (1 / 2))‖
      ≤ 1 + (13 * M + 123) * (x * Real.log x + (Real.log (T + 3) + 5) / Real.log x) :=
  log_norm_le_explicit hRH hM hx hℓ hT h0
-- 5. the one-sided bound with + 5 (it is + 6)
example (hRH : RiemannHypothesis) {T σ : ℝ} (hT : 2 ≤ T) (hσ : 1 / 2 < σ) (hσ4 : σ ≤ 4) :
    -(logDeriv riemannZeta (pt T σ)).re ≤ Real.log (T + 3) + 5 := neg_re_logDeriv_le hRH hT hσ hσ4
-- 6. log |ζ(2 + iT)| ≤ 0 (false at T = 0: log ζ(2) ≈ 0.497)
example (T : ℝ) : Real.log ‖riemannZeta (pt T 2)‖ ≤ 0 := log_norm_two_le T
-- 7. the exponential form with exponent C log T / (log log T)²
example (hRH : RiemannHypothesis) : ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T →
    ‖riemannZeta (1 / 2 + T * I)‖ ≤ Real.exp (C * (Real.log T / Real.log (Real.log T) ^ 2)) :=
  norm_zeta_half_le_exp hRH

-- Positive controls: the true statements, retyped, are accepted.
example (hRH : RiemannHypothesis) : ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T →
    Real.log ‖riemannZeta (1 / 2 + T * I)‖ ≤ C * (Real.log T / Real.log (Real.log T)) :=
  log_norm_zeta_half_le hRH
example (hRH : RiemannHypothesis) : ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T →
    ‖riemannZeta (1 / 2 + T * I)‖ ≤ Real.exp (C * (Real.log T / Real.log (Real.log T))) :=
  norm_zeta_half_le_exp hRH
example (hRH : RiemannHypothesis) : ∃ C T₀ : ℝ, ∀ t : ℝ, T₀ ≤ |t| →
    Real.log ‖riemannZeta (1 / 2 + t * I)‖ ≤ C * (Real.log |t| / Real.log (Real.log |t|)) :=
  log_norm_zeta_half_le_abs hRH
example (hRH : RiemannHypothesis) :
    (fun T : ℝ => Real.posLog ‖riemannZeta (1 / 2 + T * I)‖) =O[Filter.atTop]
      fun T => Real.log T / Real.log (Real.log T) :=
  posLog_norm_zeta_half_isBigO hRH
example (T : ℝ) : Real.log ‖riemannZeta (pt T 2)‖ ≤ 1 := log_norm_two_le T
