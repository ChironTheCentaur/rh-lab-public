import LeanClassics.ZeroDensityAlmostAll
-- Control for the Bohr–Landau files: every example before "Positive controls" MUST fail (lines are
-- pinned in controls/plant_density.sh); the positive controls after it MUST NOT.
open Complex Real Set MeasureTheory Filter LeanClassics.Density Zeta23

-- 1. density at σ = 1/2 itself (false: N(1/2; 0, T) = N(T) ≍ T log T)
example {σ : ℝ} (hσ : 1 / 2 ≤ σ) : ∃ C : ℝ, ∀ T : ℝ, 3 ≤ T → (Nsigma σ 0 T : ℝ) ≤ C * T :=
  bohr_landau hσ
-- 2. a bounded count instead of O(T)
example {σ : ℝ} (hσ : 1 / 2 < σ) : ∃ C : ℝ, ∀ T : ℝ, 3 ≤ T → (Nsigma σ 0 T : ℝ) ≤ C :=
  bohr_landau hσ
-- 3. the reflection sending Re ≥ σ to Re ≥ 1 − σ
example (σ T₁ T₂ : ℝ) : Nsigma σ T₁ T₂ = Nsigma (1 - σ) T₁ T₂ := nsigma_reflect σ T₁ T₂
-- 4. "almost all zeros near the line" at ε = 0
example {ε : ℝ} (hε : 0 ≤ ε) :
    Tendsto (fun T => (Noff ε T : ℝ) / (Ncount 0 T : ℝ)) atTop (nhds 0) :=
  almost_all_zeros_near_line hε
-- 5. the mean square for σ₁ = 1/2
example {σ₁ σ₂ : ℝ} (h₁ : 1 / 2 ≤ σ₁) : ∃ C : ℝ, ∀ σ ∈ Icc σ₁ σ₂, ∀ X : ℝ, 1 ≤ X →
    ∫ t in (1 : ℝ)..X, ‖riemannZeta ((σ : ℂ) + t * I)‖ ^ 2 ≤ C * X :=
  integral_norm_sq_zeta_le h₁
-- 6. the Plancherel tail bound with π/4 instead of π/2
example {σ : ℝ} (hσ : 1 / 2 ≤ σ) {N : ℝ} (hN : 0 < N) {a b : ℝ} (hab : a ≤ b) :
    ∫ t in a..b, ‖tailFn N σ t‖ ^ 2 ≤ π / 4 * N ^ (-(2 * σ)) :=
  integral_norm_sq_tail_le hσ hN hab
-- 7. the frequency gap 1/(r + 1) instead of 1/(r + 2) (false at s = r + 1)
example {r s : ℕ} (h : r ≠ s) :
    1 / ((r : ℝ) + 1) ≤ |-Real.log ((r : ℝ) + 1) - -Real.log ((s : ℝ) + 1)| :=
  log_sep h
-- 8. the pointwise Jensen bound with log 2 instead of log 6
example {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 2) {t : ℝ} (ht : 2 ≤ t) (F : Finset ℂ)
    (hF : ∀ ρ ∈ F, 1 / 2 + δ ≤ ρ.re ∧ ρ.re < 1 ∧ |ρ.im - t| ≤ δ / 3) :
    2 * δ / 9 * ∑ ρ ∈ F, (zeroMult ρ : ℝ) ≤
      circleAverage (fun z => ‖riemannZeta z‖ ^ 2 / 2) (2 + t * I) (3 / 2 - δ / 3) +
        Real.log 2 :=
  count_le hδ hδ' ht F hF
-- 9. the Montgomery–Vaughan mean value with 13 instead of 26
example {ι : Type} [Fintype ι] [DecidableEq ι] (x : ι → ℂ) {freq δ : ι → ℝ}
    (hinj : Function.Injective freq) (hδ : ∀ r, 0 < δ r)
    (hsep : ∀ r s, r ≠ s → δ r ≤ |freq r - freq s|) {a b : ℝ} :
    ∫ t in a..b, ‖∑ r, x r * cexp ((freq r : ℂ) * t * I)‖ ^ 2 ≤
      (b - a) * ∑ r, ‖x r‖ ^ 2 + 13 * ∑ r, ‖x r‖ ^ 2 / δ r :=
  integral_norm_sq_sum_le x hinj hδ hsep

-- Positive controls: the true statements, retyped
example {σ : ℝ} (hσ : 1 / 2 < σ) : ∃ C : ℝ, ∀ T : ℝ, 3 ≤ T → (Nsigma σ 0 T : ℝ) ≤ C * T :=
  bohr_landau hσ
example (σ T₁ T₂ : ℝ) : NsigmaLeft σ T₁ T₂ = Nsigma σ T₁ T₂ := nsigma_reflect σ T₁ T₂
example {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun T => (Noff ε T : ℝ) / (Ncount 0 T : ℝ)) atTop (nhds 0) :=
  almost_all_zeros_near_line hε
example {σ₁ σ₂ : ℝ} (h₁ : 1 / 2 < σ₁) : ∃ C : ℝ, ∀ σ ∈ Icc σ₁ σ₂, ∀ X : ℝ, 1 ≤ X →
    ∫ t in (1 : ℝ)..X, ‖riemannZeta ((σ : ℂ) + t * I)‖ ^ 2 ≤ C * X :=
  integral_norm_sq_zeta_le h₁
example {σ : ℝ} (hσ : 1 / 2 ≤ σ) {N : ℝ} (hN : 0 < N) {a b : ℝ} (hab : a ≤ b) :
    ∫ t in a..b, ‖tailFn N σ t‖ ^ 2 ≤ π / 2 * N ^ (-(2 * σ)) :=
  integral_norm_sq_tail_le hσ hN hab
example {r s : ℕ} (h : r ≠ s) :
    1 / ((r : ℝ) + 2) ≤ |-Real.log ((r : ℝ) + 1) - -Real.log ((s : ℝ) + 1)| :=
  log_sep h
example (σ T₁ T₂ : ℝ) :
    Nsigma σ T₁ T₂ = ∑ᶠ ρ ∈ zerosIn T₁ T₂ ∩ {ρ | σ ≤ ρ.re}, zeroMult ρ := rfl
example (ε T : ℝ) :
    Noff ε T = ∑ᶠ ρ ∈ zerosIn 0 T ∩ {ρ | ε ≤ |ρ.re - 1 / 2|}, zeroMult ρ := rfl
example (ρ : ℂ) : zeroMult ρ = (analyticOrderAt riemannZeta ρ).toNat := rfl
example (T₁ T₂ : ℝ) : zerosIn T₁ T₂ =
    {ρ | (riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1) ∧ T₁ < ρ.im ∧ ρ.im ≤ T₂} := rfl
