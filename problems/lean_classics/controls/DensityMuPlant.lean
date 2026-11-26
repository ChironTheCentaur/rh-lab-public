import LeanClassics.DensityMu
-- Control for DensityMu: every example before "Positive controls" MUST fail (lines are pinned in
-- controls/plant_densitymu.sh); the positive controls after it MUST NOT.
open Complex Real Set Filter Asymptotics LeanClassics.Density LeanClassics.DensityMu

-- 1. convexity exponent 2 − 2σ (one μ dropped)
example (σ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    (fun T : ℝ => (Nsigma σ 0 T : ℝ)) =O[atTop] fun T : ℝ => T ^ (2 - 2 * σ + ε) :=
  Nsigma_isBigO_convexity σ hε
-- 2. convexity bound with no ε
example (σ : ℝ) :
    (fun T : ℝ => (Nsigma σ 0 T : ℝ)) =O[atTop] fun T : ℝ => T ^ (5 / 2 - 2 * σ) :=
  Nsigma_isBigO_convexity σ one_pos
-- 3. μ-theorem with μ instead of 2μ
example {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1 / 2)
    (hMu : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ t : ℝ, 3 ≤ |t| →
      ‖riemannZeta (1 / 2 + t * I)‖ ≤ C * |t| ^ (μ + ε)) (σ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    (fun T : ℝ => (Nsigma σ 0 T : ℝ)) =O[atTop] fun T : ℝ => T ^ (2 * (1 - σ) + μ + ε) :=
  Nsigma_isBigO_of_mu hμ0 hμ1 hMu σ hε
-- 4. μ-theorem without the hypothesis μ ≤ 1/2
example {μ : ℝ} (hμ0 : 0 ≤ μ)
    (hMu : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ t : ℝ, 3 ≤ |t| →
      ‖riemannZeta (1 / 2 + t * I)‖ ≤ C * |t| ^ (μ + ε)) (σ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    (fun T : ℝ => (Nsigma σ 0 T : ℝ)) =O[atTop] fun T : ℝ => T ^ (2 * (1 - σ) + 2 * μ + ε) :=
  Nsigma_isBigO_of_mu hμ0 (by linarith) hMu σ hε
-- 5. sup bound carried to σ ∈ [1/2, 1] with exponent μ/2
example {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1 / 2)
    (hMu : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ t : ℝ, 3 ≤ |t| →
      ‖riemannZeta (1 / 2 + t * I)‖ ≤ C * |t| ^ (μ + ε)) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, ∀ σ : ℝ, 1 / 2 ≤ σ → σ ≤ 1 → ∀ t : ℝ, 3 ≤ |t| →
      ‖riemannZeta (σ + t * I)‖ ≤ C * |t| ^ (μ / 2 + ε) :=
  zeta_bound_of_mu hμ0 hμ1 hMu hε
-- 6. convexity in μ-form with μ = 1/5
example (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, ∀ t : ℝ, 3 ≤ |t| → ‖riemannZeta (1 / 2 + t * I)‖ ≤ C * |t| ^ (1 / 5 + ε) :=
  half_convexity_mu ε hε
-- 7. dyadic count valid down to σ = 1/2
example {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1 / 2)
    (hMu : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ t : ℝ, 3 ≤ |t| →
      ‖riemannZeta (1 / 2 + t * I)‖ ≤ C * |t| ^ (μ + ε))
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) {σ : ℝ} (hσ : 1 / 2 ≤ σ) (hσ1 : σ ≤ 1) :
    ∃ C T₁ : ℝ, 1 ≤ T₁ ∧ ∀ T : ℝ, T₁ ≤ T →
      (Nsigma σ T (2 * T) : ℝ) ≤ C * T ^ (2 * (1 - σ) + 2 * μ + ε) :=
  Nsigma_dyadic_le_mu hμ0 hμ1 hMu hε hε1 hσ hσ1
-- 8. line bound for (s − 1)ζ with exponent e instead of 1 + e
example {σ₁ e C : ℝ} (h1 : 1 / 2 ≤ σ₁) (h2 : σ₁ ≤ 1) (he : 0 ≤ e)
    (hC : ∀ t : ℝ, 3 ≤ |t| → ‖riemannZeta (σ₁ + t * I)‖ ≤ C * |t| ^ e) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ u : ℝ, ‖riemannZeta₁ ((σ₁ : ℂ) + u * I)‖ ≤ K * (|u| + 3) ^ e :=
  norm_Z1_line_of_bound h1 h2 he hC

-- Positive controls
example (σ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    (fun T : ℝ => (Nsigma σ 0 T : ℝ)) =O[atTop] fun T : ℝ => T ^ (5 / 2 - 2 * σ + ε) :=
  Nsigma_isBigO_convexity σ hε
example {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1 / 2)
    (hMu : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ t : ℝ, 3 ≤ |t| →
      ‖riemannZeta (1 / 2 + t * I)‖ ≤ C * |t| ^ (μ + ε)) (σ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    (fun T : ℝ => (Nsigma σ 0 T : ℝ)) =O[atTop] fun T : ℝ => T ^ (2 * (1 - σ) + 2 * μ + ε) :=
  Nsigma_isBigO_of_mu hμ0 hμ1 hMu σ hε
example (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, ∀ t : ℝ, 3 ≤ |t| → ‖riemannZeta (1 / 2 + t * I)‖ ≤ C * |t| ^ (1 / 4 + ε) :=
  half_convexity_mu ε hε
