import DeBruijnNewman
-- Control for the de Bruijn–Newman files: the lines marked FAIL must each fail; nothing else may.
-- Each failing example states a near miss of a headline statement and tries to close it with the proof.
open DeBruijnNewman Complex

-- 1. the constant 1/8 replaced by 1/4
example (z : ℂ) : H 0 z = xi ((1 + I * z) / 2) / 4 := H_zero_eq z -- FAIL
-- 2. the variable change s = (1 + iz)/2 replaced by (1 + z)/2
example (z : ℂ) : H 0 z = xi ((1 + z) / 2) / 8 := H_zero_eq z -- FAIL
-- 3. Φ odd instead of even
example (u : ℝ) : Φ (-u) = -Φ u := Φ_neg u -- FAIL
-- 4. t = 1 in place of t = 0
example : RiemannHypothesis ↔ ∀ z : ℂ, H 1 z = 0 → z.im = 0 := riemannHypothesis_iff_H_zero_real_zeros -- FAIL
-- 5. strict inequality Λ < 0
example (h : RiemannHypothesis) : deBruijnNewmanConstant < 0 := deBruijnNewmanConstant_le_zero h -- FAIL
-- 6. the Mellin identity with 2 in place of 4
example {s : ℂ} (hs : 1 < s.re) : ∫ u : ℝ, (Φ u : ℂ) * Complex.exp ((2 * s - 1) * u) =
    s * (s - 1) / 2 * completedRiemannZeta s / 2 := integral_Φ_mul_exp hs -- FAIL
-- 7. the hypothesis 1 < Re s dropped
example {s : ℂ} : ∫ u : ℝ, (Φ u : ℂ) * Complex.exp ((2 * s - 1) * u) =
    s * (s - 1) / 2 * completedRiemannZeta s / 4 := integral_Φ_mul_exp -- FAIL
-- 8. the heat equation with the wrong sign (forward heat equation)
example (t : ℝ) (z : ℂ) : HasDerivAt (fun s => H s z) (deriv (deriv (H t)) z) t := hasDerivAt_H_time t z -- FAIL
-- 9. reflection without the conjugate on the right
example (t : ℝ) (z : ℂ) : H t ((starRingEnd ℂ) z) = H t z := H_conj t z -- FAIL
-- 10. Φ negative instead of positive on [0, ∞)
example {u : ℝ} (hu : 0 ≤ u) : Φ u < 0 := Φ_pos hu -- FAIL
-- 11. H_t(0) claimed to vanish
example (t : ℝ) : H t 0 = 0 := H_zero_ne_zero t -- FAIL
-- 12. H_s converging to H_{t+1} instead of H_t
example (t : ℝ) : TendstoLocallyUniformly (fun s => H s) (H (t + 1)) (nhds t) := tendstoLocallyUniformly_H t -- FAIL
-- 13. the de Bruijn–Newman set claimed open
example : IsOpen deBruijnNewmanSet := isClosed_deBruijnNewmanSet -- FAIL

-- Positive controls: the true statements, retyped, are accepted.
example (z : ℂ) : H 0 z = xi ((1 + I * z) / 2) / 8 := H_zero_eq z
example (u : ℝ) : Φ (-u) = Φ u := Φ_neg u
example : RiemannHypothesis ↔ ∀ z : ℂ, H 0 z = 0 → z.im = 0 := riemannHypothesis_iff_H_zero_real_zeros
example (h : RiemannHypothesis) : deBruijnNewmanConstant ≤ 0 := deBruijnNewmanConstant_le_zero h
example {s : ℂ} (hs : 1 < s.re) : ∫ u : ℝ, (Φ u : ℂ) * Complex.exp ((2 * s - 1) * u) =
    s * (s - 1) / 2 * completedRiemannZeta s / 4 := integral_Φ_mul_exp hs
example : RiemannHypothesis ↔ ∀ s : ℂ, xi s = 0 → s.re = 1 / 2 := riemannHypothesis_iff_xi_zeros
example (t : ℝ) (z : ℂ) : HasDerivAt (fun s => H s z) (-deriv (deriv (H t)) z) t := hasDerivAt_H_time t z
example (t : ℝ) (z : ℂ) : H t ((starRingEnd ℂ) z) = (starRingEnd ℂ) (H t z) := H_conj t z
example {u : ℝ} (hu : 0 ≤ u) : 0 < Φ u := Φ_pos hu
example (t : ℝ) : H t 0 ≠ 0 := H_zero_ne_zero t
example (t : ℝ) : TendstoLocallyUniformly (fun s => H s) (H t) (nhds t) := tendstoLocallyUniformly_H t
example : IsClosed deBruijnNewmanSet := isClosed_deBruijnNewmanSet

-- Assembly controls (Assembly.lean).
-- 14. the up-set hypothesis replaced by a down-set hypothesis
example (hdn : ∀ s t : ℝ, t ∈ deBruijnNewmanSet → s ≤ t → s ∈ deBruijnNewmanSet)
    (hcl : IsClosed deBruijnNewmanSet) (hΛ : deBruijnNewmanConstant ≤ 0) : RiemannHypothesis :=
  riemannHypothesis_of_deBruijnNewmanConstant_le_zero hdn hcl hΛ -- FAIL
-- 15. Λ ≤ 1 in place of Λ ≤ 0
example (hup : ∀ s t : ℝ, s ∈ deBruijnNewmanSet → s ≤ t → t ∈ deBruijnNewmanSet)
    (hcl : IsClosed deBruijnNewmanSet) (hΛ : deBruijnNewmanConstant ≤ 1) : RiemannHypothesis :=
  riemannHypothesis_of_deBruijnNewmanConstant_le_zero hup hcl hΛ -- FAIL
-- positive control
example (hup : ∀ s t : ℝ, s ∈ deBruijnNewmanSet → s ≤ t → t ∈ deBruijnNewmanSet)
    (hcl : IsClosed deBruijnNewmanSet) : RiemannHypothesis ↔ deBruijnNewmanConstant ≤ 0 :=
  riemannHypothesis_iff_deBruijnNewmanConstant_le_zero hup hcl
-- Closed.lean assembly controls.
-- 16. the up-set hypothesis replaced by a down-set hypothesis, closedness discharged
example (hdn : ∀ s t : ℝ, t ∈ deBruijnNewmanSet → s ≤ t → s ∈ deBruijnNewmanSet)
    (hΛ : deBruijnNewmanConstant ≤ 0) : RiemannHypothesis :=
  riemannHypothesis_of_deBruijnNewmanConstant_le_zero_of_upSet hdn hΛ -- FAIL
-- positive control
example (hup : ∀ s t : ℝ, s ∈ deBruijnNewmanSet → s ≤ t → t ∈ deBruijnNewmanSet) :
    RiemannHypothesis ↔ deBruijnNewmanConstant ≤ 0 :=
  riemannHypothesis_iff_deBruijnNewmanConstant_le_zero_of_upSet hup
