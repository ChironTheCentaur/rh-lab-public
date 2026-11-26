import LeanClassics.CarlsonMean
-- Control for CarlsonMean: every example before "Positive controls" MUST fail (lines are pinned in
-- controls/plant_carlson_mean.sh); the positive controls after it MUST NOT.
open Complex Real Set LeanClassics.Density LeanClassics.DensityHyp LeanClassics.Carlson LeanClassics.CarlsonMean

-- 1. a smaller constant (320 → 300)
example {κ σ : ℝ} (hκ : 0 < κ) (hκ4 : κ ≤ 1 / 4) (hσ : 1 / 2 + 4 * κ ≤ σ) (hσ1 : σ ≤ 1) {T : ℝ}
    (hT : (4 : ℝ) ^ (1 / κ) ≤ T) :
    (Nsigma σ T (2 * T) : ℝ) ≤ 3 / κ ^ 2 * (300 * ((1 + 2 * κ) / (2 * κ)) ^ 4 + 1585) * T ^ (1 - κ ^ 2) :=
  Nsigma_box_le_mean hκ hκ4 hσ hσ1 hT
-- 2. a larger saving
example {κ σ : ℝ} (hκ : 0 < κ) (hκ4 : κ ≤ 1 / 4) (hσ : 1 / 2 + 4 * κ ≤ σ) (hσ1 : σ ≤ 1) {T : ℝ}
    (hT : (4 : ℝ) ^ (1 / κ) ≤ T) :
    (Nsigma σ T (2 * T) : ℝ) ≤ Kmean κ * T ^ (1 - 2 * κ ^ 2) :=
  Nsigma_box_le_mean hκ hκ4 hσ hσ1 hT
-- 3. Ramanujan sum with exponent 3 instead of 4
example {s : ℝ} (hs : 1 < s) (L : ℕ) :
    ∑ n ∈ Finset.Icc 1 L, (ArithmeticFunction.sigma 0 n : ℝ) ^ 2 * (n : ℝ) ^ (-s) ≤ (s / (s - 1)) ^ 3 :=
  sum_sigma_sq_rpow_le hs L
-- 4. the same at s = 1 allowed
example {s : ℝ} (hs : 1 ≤ s) (L : ℕ) :
    ∑ n ∈ Finset.Icc 1 L, (ArithmeticFunction.sigma 0 n : ℝ) ^ 2 * (n : ℝ) ^ (-s) ≤ (s / (s - 1)) ^ 4 :=
  sum_sigma_sq_rpow_le hs L
-- 5. d(mn) = d(m) d(n) claimed as ≥
example (m n : ℕ) :
    ArithmeticFunction.sigma 0 m * ArithmeticFunction.sigma 0 n ≤ ArithmeticFunction.sigma 0 (m * n) :=
  sigma_zero_mul_le m n
-- 6. the mean square with 26 instead of 52
example {θ σ' : ℝ} (hθ : 0 < θ) (hθ1 : θ < 1) (hσ : 1 / 2 + θ ≤ σ') {N X : ℕ} (hX : 1 ≤ X) (hXN : X ≤ N)
    {a b : ℝ} (hab : a ≤ b) :
    ∫ u in a..b, ‖dir N ((σ' : ℂ) + u * I) * moll X ((σ' : ℂ) + u * I) - 1‖ ^ 2 ≤
      (b - a) * (((1 + θ) / θ) ^ 4 * (X : ℝ) ^ (-θ)) + 26 * ((1 + θ) / θ) ^ 4 * (((N * X : ℕ) : ℝ)) ^ (1 - θ) :=
  integral_dirMoll_le_mean hθ hθ1 hσ hX hXN hab
-- 7. the zeta-sum bound with 1/(s − 1)
example {s : ℝ} (hs : 1 < s) (L : ℕ) : ∑ a ∈ Finset.Icc 1 L, (a : ℝ) ^ (-s) ≤ 1 / (s - 1) :=
  sum_rpow_Icc_le hs L

-- Positive controls: the true statements, retyped.
example {κ σ : ℝ} (hκ : 0 < κ) (hκ4 : κ ≤ 1 / 4) (hσ : 1 / 2 + 4 * κ ≤ σ) (hσ1 : σ ≤ 1) {T : ℝ}
    (hT : (4 : ℝ) ^ (1 / κ) ≤ T) :
    (Nsigma σ T (2 * T) : ℝ) ≤ 3 / κ ^ 2 * (320 * ((1 + 2 * κ) / (2 * κ)) ^ 4 + 1585) * T ^ (1 - κ ^ 2) :=
  Nsigma_box_le_mean hκ hκ4 hσ hσ1 hT
example {σ : ℝ} (hσ : 1 / 2 < σ) (hσ1 : σ ≤ 1) {T : ℝ} (hT : (4 : ℝ) ^ (4 / (σ - 1 / 2)) ≤ T) :
    (Nsigma σ T (2 * T) : ℝ) ≤ Kmean ((σ - 1 / 2) / 4) * T ^ (1 - (σ - 1 / 2) ^ 2 / 16) :=
  Nsigma_box_le_mean_sigma hσ hσ1 hT
example {s : ℝ} (hs : 1 < s) (L : ℕ) :
    ∑ n ∈ Finset.Icc 1 L, (ArithmeticFunction.sigma 0 n : ℝ) ^ 2 * (n : ℝ) ^ (-s) ≤ (s / (s - 1)) ^ 4 :=
  sum_sigma_sq_rpow_le hs L
example {θ σ' : ℝ} (hθ : 0 < θ) (hθ1 : θ < 1) (hσ : 1 / 2 + θ ≤ σ') {N X : ℕ} (hX : 1 ≤ X) (hXN : X ≤ N)
    {a b : ℝ} (hab : a ≤ b) :
    ∫ u in a..b, ‖dir N ((σ' : ℂ) + u * I) * moll X ((σ' : ℂ) + u * I) - 1‖ ^ 2 ≤
      (b - a) * (((1 + θ) / θ) ^ 4 * (X : ℝ) ^ (-θ)) + 52 * ((1 + θ) / θ) ^ 4 * (((N * X : ℕ) : ℝ)) ^ (1 - θ) :=
  integral_dirMoll_le_mean hθ hθ1 hσ hX hXN hab
