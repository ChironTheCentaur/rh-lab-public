import LeanClassics.DensityExplicit
-- Control for DensityExplicit: every example before "Positive controls" MUST fail (lines are pinned in
-- controls/plant_density_explicit.sh); the positive controls after it MUST NOT.
open Complex Real Set LeanClassics.Density LeanClassics.DensityExplicit Zeta23

-- 1. a smaller Bohr–Landau constant (540 → 500)
example {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 2) {T : ℝ} (hT : 3 ≤ T) :
    (Nsigma (1 / 2 + δ) 3 T : ℝ) ≤ 27 * (500 + 6 / δ) / (4 * δ ^ 2) * T :=
  Nsigma_three_le_explicit hδ hδ' hT
-- 2. δ = 0 allowed (density at σ = 1/2 is false: N(1/2; 3, T) ≍ T log T)
example {δ : ℝ} (hδ : 0 ≤ δ) (hδ' : δ ≤ 1 / 2) {T : ℝ} (hT : 3 ≤ T) :
    (Nsigma (1 / 2 + δ) 3 T : ℝ) ≤ Kdens δ * T :=
  Nsigma_three_le_explicit hδ hδ' hT
-- 3. the box bound with σ ≥ 1/2 only
example {δ σ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 2) (hσ : 1 / 2 ≤ σ) {T : ℝ} (hT : 3 ≤ T) :
    (Nsigma σ T (2 * T) : ℝ) ≤ 2 * Kdens δ * T :=
  Nsigma_box_le hδ hδ' hσ hT
-- 4. the box bound without the factor 2
example {δ σ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 2) (hσ : 1 / 2 + δ ≤ σ) {T : ℝ} (hT : 3 ≤ T) :
    (Nsigma σ T (2 * T) : ℝ) ≤ Kdens δ * T :=
  Nsigma_box_le hδ hδ' hσ hT
-- 5. the window count from below with 2π instead of 4π
example {T : ℝ} (hT : Real.exp 10 ≤ T) : T * Real.log T / (2 * π) ≤ (Ncount T (2 * T) : ℝ) :=
  Ncount_dyadic_ge hT
-- 6. the window count from below from height e⁵
example {T : ℝ} (hT : Real.exp 5 ≤ T) : T * Real.log T / (4 * π) ≤ (Ncount T (2 * T) : ℝ) :=
  Ncount_dyadic_ge hT
-- 7. the fraction with 4π instead of 8π
example {δ σ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 2) (hσ : 1 / 2 + δ ≤ σ) {T : ℝ}
    (hT : Real.exp 10 ≤ T) :
    (Nsigma σ T (2 * T) : ℝ) ≤ 4 * π * Kdens δ / Real.log T * (Ncount T (2 * T) : ℝ) :=
  Nsigma_box_le_frac hδ hδ' hσ hT
-- 8. at most half from log T ≥ 8π K(δ)
example {δ σ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 2) (hσ : 1 / 2 + δ ≤ σ) {T : ℝ}
    (hT : Real.exp 10 ≤ T) (hTK : 8 * π * Kdens δ ≤ Real.log T) :
    (Nsigma σ T (2 * T) : ℝ) ≤ (Ncount T (2 * T) : ℝ) / 2 :=
  Nsigma_box_le_half hδ hδ' hσ hT hTK
-- 9. ζ(s) ≤ 1/(s − 1) instead of s/(s − 1)
example {s : ℝ} (hs : 1 < s) : ∑' n : ℕ, ((n : ℝ) + 1) ^ (-s) ≤ 1 / (s - 1) :=
  tsum_rpow_neg_le hs
-- 10. the explicit mean square with 416 + 8
example {σ₁ σ₂ : ℝ} (h₁ : 1 / 2 < σ₁) {σ : ℝ} (hσ : σ ∈ Icc σ₁ σ₂) {X : ℝ} (hX : 1 ≤ X) :
    ∫ t in (1 : ℝ)..X, ‖riemannZeta ((σ : ℂ) + t * I)‖ ^ 2 ≤
      (4 * ∑' n : ℕ, ((n : ℝ) + 1) ^ (-(2 * σ₁)) + 416 + 8 + 2 * π * (σ₂ ^ 2 + 1)) * X :=
  integral_norm_sq_zeta_le_explicit h₁ hσ hX

-- Positive controls: the true statements, retyped.
example {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 2) {T : ℝ} (hT : 3 ≤ T) :
    (Nsigma (1 / 2 + δ) 3 T : ℝ) ≤ 27 * (540 + 6 / δ) / (4 * δ ^ 2) * T :=
  Nsigma_three_le_explicit hδ hδ' hT
example {δ σ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 2) (hσ : 1 / 2 + δ ≤ σ) {T : ℝ} (hT : 3 ≤ T) :
    (Nsigma σ T (2 * T) : ℝ) ≤ 2 * Kdens δ * T :=
  Nsigma_box_le hδ hδ' hσ hT
example {T : ℝ} (hT : Real.exp 10 ≤ T) : T * Real.log T / (4 * π) ≤ (Ncount T (2 * T) : ℝ) :=
  Ncount_dyadic_ge hT
example {δ σ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 2) (hσ : 1 / 2 + δ ≤ σ) {T : ℝ}
    (hT : Real.exp 10 ≤ T) :
    (Nsigma σ T (2 * T) : ℝ) ≤ 8 * π * Kdens δ / Real.log T * (Ncount T (2 * T) : ℝ) :=
  Nsigma_box_le_frac hδ hδ' hσ hT
example {δ σ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 2) (hσ : 1 / 2 + δ ≤ σ) {T : ℝ}
    (hT : Real.exp 10 ≤ T) (hTK : 16 * π * Kdens δ ≤ Real.log T) :
    (Nsigma σ T (2 * T) : ℝ) ≤ (Ncount T (2 * T) : ℝ) / 2 :=
  Nsigma_box_le_half hδ hδ' hσ hT hTK
