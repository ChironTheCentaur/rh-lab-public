import LeanClassics.DensityHyp
-- Control for DensityHyp*: every example before "Positive controls" MUST fail (lines are pinned in
-- controls/plant_densityhyp.sh); the positive controls after it MUST NOT.
open Complex Real Set Filter Asymptotics LeanClassics.Density LeanClassics.DensityHyp

-- 1. the density hypothesis with no ε
example (hLH : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ t : ℝ, 3 ≤ |t| →
      ‖riemannZeta (1 / 2 + t * I)‖ ≤ C * |t| ^ ε) (σ : ℝ) :
    (fun T : ℝ => (Nsigma σ 0 T : ℝ)) =O[atTop] fun T : ℝ => T ^ (2 * (1 - σ)) :=
  densityHypothesis_of_lindelof hLH σ one_pos
-- 2. exponent (1 − σ) + ε instead of 2(1 − σ) + ε
example (hLH : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ t : ℝ, 3 ≤ |t| →
      ‖riemannZeta (1 / 2 + t * I)‖ ≤ C * |t| ^ ε) (σ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    (fun T : ℝ => (Nsigma σ 0 T : ℝ)) =O[atTop] fun T : ℝ => T ^ ((1 - σ) + ε) :=
  densityHypothesis_of_lindelof hLH σ hε
-- 3. right-line bound with N^{2 − Re s}
example {N : ℕ} (hN : 1 ≤ N) {s : ℂ} (hs : 3 ≤ s.re) :
    ‖riemannZeta s * moll N s - 1‖ ≤ 2 * (N : ℝ) ^ (2 - s.re) :=
  norm_zeta_mul_moll_sub_one_le hN hs
-- 4. right-line bound from Re s ≥ 2
example {N : ℕ} (hN : 1 ≤ N) {s : ℂ} (hs : 2 ≤ s.re) :
    ‖riemannZeta s * moll N s - 1‖ ≤ 2 * (N : ℝ) ^ (3 - s.re) :=
  norm_zeta_mul_moll_sub_one_le hN hs
-- 5. three-lines with the two weights swapped
example {F : ℂ → ℂ} (hF : Differentiable ℂ F) {l u B : ℝ} (hlu : l < u)
    (hB : ∀ z : ℂ, l ≤ z.re → z.re ≤ u → ‖F z‖ ≤ B) {a b : ℝ} (hab : a ≤ b) {J₁ J₂ : ℝ}
    (hJ₁ : 0 < J₁) (hJ₂ : 0 < J₂)
    (h₁ : ∀ τ : ℝ, ∫ t in a..b, ‖F (l + (t + τ) * I)‖ ^ 2 ≤ J₁)
    (h₂ : ∀ τ : ℝ, ∫ t in a..b, ‖F (u + (t + τ) * I)‖ ^ 2 ≤ J₂)
    {σ : ℝ} (hσ : l ≤ σ) (hσ' : σ ≤ u) :
    ∫ t in a..b, ‖F (σ + t * I)‖ ^ 2 ≤
      J₁ ^ ((σ - l) / (u - l)) * J₂ ^ (1 - (σ - l) / (u - l)) :=
  integral_sq_le_interp hF hlu hB hab hJ₁ hJ₂ h₁ h₂ hσ hσ'
-- 6. mollifier mean square with 26 N instead of 52 N
example {σ : ℝ} (hσ : 1 / 2 < σ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℕ) (a b : ℝ), a ≤ b →
      ∫ t in a..b, ‖moll N ((σ : ℂ) + t * I)‖ ^ 2 ≤ C * (b - a) + 26 * N :=
  integral_norm_sq_moll_le hσ
-- 7. window count with κ/3 instead of κ/6
example {N : ℕ} (hN2 : 2 ≤ N) {σ κ T Λ : ℝ} (hκ : 0 < κ) (hκ' : κ ≤ 1 / 4)
    (hσ : 1 / 2 ≤ σ) (hσ1 : σ ≤ 1) (hT : 20 ≤ T)
    (hΛ : ∀ σ' ∈ Icc (σ - 2 * κ) 11,
      ∫ u in (T - 7)..(2 * T + 7), ‖fN N ((σ' : ℂ) + u * I)‖ ^ 2 ≤ Λ) :
    κ / 3 * (2 * κ) * (Nsigma σ T (2 * T) : ℝ) ≤
      Λ + (T + 1) * (2 * (2 * (N : ℝ) ^ ((3 : ℝ) - 5)) ^ 2) :=
  Nsigma_window_le hN2 hκ hκ' hσ hσ1 hT hΛ
-- 8. Gaussian modulus with + (u − T₀)²
example (T₀ W σ u : ℝ) (hW : W ≠ 0) :
    ‖gW T₀ W ((σ : ℂ) + u * I)‖ = Real.exp ((σ ^ 2 + (u - T₀) ^ 2) / W ^ 2) :=
  norm_gW T₀ W σ u hW
-- 9. dyadic window count with ε/2
example (hLH : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ t : ℝ, 3 ≤ |t| →
      ‖riemannZeta (1 / 2 + t * I)‖ ≤ C * |t| ^ ε)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) {σ : ℝ} (hσ : 1 / 2 + ε / 4 ≤ σ) (hσ1 : σ ≤ 1) :
    ∃ C T₁ : ℝ, 1 ≤ T₁ ∧ ∀ T : ℝ, T₁ ≤ T →
      (Nsigma σ T (2 * T) : ℝ) ≤ C * T ^ (2 * (1 - σ) + ε / 2) :=
  Nsigma_dyadic_le hLH hε hε1 hσ hσ1
-- 10. no zeros with Re ρ ≥ 1/2
example {σ : ℝ} (hσ : 1 / 2 ≤ σ) (T₁ T₂ : ℝ) : Nsigma σ T₁ T₂ = 0 :=
  Nsigma_eq_zero_of_one_le hσ T₁ T₂

-- Positive controls
example (hLH : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ t : ℝ, 3 ≤ |t| →
      ‖riemannZeta (1 / 2 + t * I)‖ ≤ C * |t| ^ ε) (σ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    (fun T : ℝ => (Nsigma σ 0 T : ℝ)) =O[atTop] fun T : ℝ => T ^ (2 * (1 - σ) + ε) :=
  densityHypothesis_of_lindelof hLH σ hε
example {N : ℕ} (hN : 1 ≤ N) {s : ℂ} (hs : 3 ≤ s.re) :
    ‖riemannZeta s * moll N s - 1‖ ≤ 2 * (N : ℝ) ^ (3 - s.re) :=
  norm_zeta_mul_moll_sub_one_le hN hs
example {σ : ℝ} (hσ : 1 / 2 < σ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℕ) (a b : ℝ), a ≤ b →
      ∫ t in a..b, ‖moll N ((σ : ℂ) + t * I)‖ ^ 2 ≤ C * (b - a) + 52 * N :=
  integral_norm_sq_moll_le hσ
example (T₀ W σ u : ℝ) (hW : W ≠ 0) :
    ‖gW T₀ W ((σ : ℂ) + u * I)‖ = Real.exp ((σ ^ 2 - (u - T₀) ^ 2) / W ^ 2) :=
  norm_gW T₀ W σ u hW
example {σ : ℝ} (hσ : 1 ≤ σ) (T₁ T₂ : ℝ) : Nsigma σ T₁ T₂ = 0 :=
  Nsigma_eq_zero_of_one_le hσ T₁ T₂
