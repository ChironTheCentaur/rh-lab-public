import LeanClassics.ZeroReciprocalSq
-- Control for ZeroReciprocal / ZeroReciprocalSq: every example before "Positive controls" MUST fail
-- (lines pinned in controls/plant_zero_recip.sh); the positive controls after it MUST NOT.
open Real Set MeasureTheory Filter LeanClassics.ZeroRecip LeanClassics.RvM Zeta23

-- 1. main term log²(T/2π)/(2π) instead of /(4π)
example : ∃ A C T₀ : ℝ, ∀ T ≥ T₀,
    |(∑ᶠ ρ ∈ {ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im ∧ ρ.im ≤ T},
        ((analyticOrderAt riemannZeta ρ).toNat : ℝ) / ρ.im)
      - (Real.log (T / (2 * π)) ^ 2 / (2 * π) + A)| ≤ C * Real.log T / T := sum_mult_div_im_eq
-- 2. error O(1/T) instead of O(log T / T)
example : ∃ A C T₀ : ℝ, ∀ T ≥ T₀,
    |(∑ᶠ ρ ∈ {ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im ∧ ρ.im ≤ T},
        ((analyticOrderAt riemannZeta ρ).toNat : ℝ) / ρ.im)
      - (Real.log (T / (2 * π)) ^ 2 / (4 * π) + A)| ≤ C / T := sum_mult_div_im_eq
-- 3. tail main term (log(T/2π) − 1)/(2πT) instead of + 1
example : ∃ C T₀ : ℝ, ∀ T ≥ T₀,
    |(∑' ρ : {ρ : ℂ // riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im},
        ((analyticOrderAt riemannZeta ρ.1).toNat : ℝ) / ρ.1.im ^ 2)
      - (∑ᶠ ρ ∈ {ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im ∧ ρ.im ≤ T},
          ((analyticOrderAt riemannZeta ρ).toNat : ℝ) / ρ.im ^ 2)
      - (Real.log (T / (2 * π)) - 1) / (2 * π * T)| ≤ C * Real.log T / T ^ 2 :=
  tsum_sub_sum_mult_div_im_sq
-- 4. tail error O(1/T²) instead of O(log T / T²)
example : ∃ C T₀ : ℝ, ∀ T ≥ T₀,
    |(∑' ρ : {ρ : ℂ // riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im},
        ((analyticOrderAt riemannZeta ρ.1).toNat : ℝ) / ρ.1.im ^ 2)
      - (∑ᶠ ρ ∈ {ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im ∧ ρ.im ≤ T},
          ((analyticOrderAt riemannZeta ρ).toNat : ℝ) / ρ.im ^ 2)
      - (Real.log (T / (2 * π)) + 1) / (2 * π * T)| ≤ C / T ^ 2 :=
  tsum_sub_sum_mult_div_im_sq
-- 5. Abel summation with + ∫ instead of − ∫
example {c T : ℝ} (hcT : c ≤ T) {φ φ' : ℝ → ℝ}
    (hφ : ∀ t ∈ Icc c T, HasDerivAt φ (φ' t) t) (hφ' : ContinuousOn φ' (Icc c T)) :
    W (fun ρ => (zeroMult ρ : ℝ) * φ ρ.im) c T
      = (Ncount c T : ℝ) * φ T + ∫ t in c..T, (Ncount c t : ℝ) * φ' t := window_sum_eq hcT hφ hφ'
-- 6. ∫_a^∞ log t/t² = log a / a (drops the + 1)
example {a : ℝ} (ha : 1 ≤ a) : ∫ t in Ioi a, Real.log t / t ^ 2 = Real.log a / a := (logTail2 ha).2
-- 7. ∫_a^∞ log t/t³ = (2 log a + 1)/(2a²) (factor 2)
example {a : ℝ} (ha : 1 ≤ a) :
    ∫ t in Ioi a, Real.log t / t ^ 3 = (2 * Real.log a + 1) / (2 * a ^ 2) := (logTail3 ha).2
-- 8. H₁′ = F/t instead of F/t²
example {t : ℝ} (ht : 0 < t) : HasDerivAt H1 (F t / t) t := hasDerivAt_H1 ht

-- Positive controls: the true statements, retyped, are accepted.
example : ∃ A C T₀ : ℝ, ∀ T ≥ T₀,
    |(∑ᶠ ρ ∈ {ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im ∧ ρ.im ≤ T},
        ((analyticOrderAt riemannZeta ρ).toNat : ℝ) / ρ.im)
      - (Real.log (T / (2 * π)) ^ 2 / (4 * π) + A)| ≤ C * Real.log T / T := sum_mult_div_im_eq
example : ∃ C T₀ : ℝ, ∀ T ≥ T₀,
    |(∑' ρ : {ρ : ℂ // riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im},
        ((analyticOrderAt riemannZeta ρ.1).toNat : ℝ) / ρ.1.im ^ 2)
      - (∑ᶠ ρ ∈ {ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im ∧ ρ.im ≤ T},
          ((analyticOrderAt riemannZeta ρ).toNat : ℝ) / ρ.im ^ 2)
      - (Real.log (T / (2 * π)) + 1) / (2 * π * T)| ≤ C * Real.log T / T ^ 2 :=
  tsum_sub_sum_mult_div_im_sq
example {a : ℝ} (ha : 1 ≤ a) : ∫ t in Ioi a, Real.log t / t ^ 2 = (Real.log a + 1) / a := (logTail2 ha).2
example {a : ℝ} (ha : 1 ≤ a) :
    ∫ t in Ioi a, Real.log t / t ^ 3 = (2 * Real.log a + 1) / (4 * a ^ 2) := (logTail3 ha).2
