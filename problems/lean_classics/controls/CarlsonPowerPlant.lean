import LeanClassics.CarlsonPower
-- Control for CarlsonPower: every example before "Positive controls" MUST fail (lines are pinned in
-- controls/plant_carlson_power.sh); the positive controls after it MUST NOT.
open Complex Real Set Filter Asymptotics LeanClassics.Density LeanClassics.Carlson LeanClassics.CarlsonPower
  LeanClassics.DivisorBound

-- 1. a smaller constant (624 → 600)
example {κ σ : ℝ} (hκ : 0 < κ) (hκ4 : κ ≤ 1 / 4) (hσ : 1 / 2 + 4 * κ ≤ σ) (hσ1 : σ ≤ 1) {T : ℝ}
    (hT : (4 : ℝ) ^ (1 / κ) ≤ T) :
    (Nsigma σ T (2 * T) : ℝ) ≤ 3 / κ ^ 2 * ((4 / κ + 600) * divC κ ^ 2 + 1585) * T ^ (1 - κ ^ 2) :=
  Nsigma_box_le_power hκ hκ4 hσ hσ1 hT
-- 2. a larger saving (κ² → 2κ²)
example {κ σ : ℝ} (hκ : 0 < κ) (hκ4 : κ ≤ 1 / 4) (hσ : 1 / 2 + 4 * κ ≤ σ) (hσ1 : σ ≤ 1) {T : ℝ}
    (hT : (4 : ℝ) ^ (1 / κ) ≤ T) :
    (Nsigma σ T (2 * T) : ℝ) ≤ Kpow κ * T ^ (1 - 2 * κ ^ 2) :=
  Nsigma_box_le_power hκ hκ4 hσ hσ1 hT
-- 3. a lower starting height (4^{1/κ} → 2^{1/κ})
example {κ σ : ℝ} (hκ : 0 < κ) (hκ4 : κ ≤ 1 / 4) (hσ : 1 / 2 + 4 * κ ≤ σ) (hσ1 : σ ≤ 1) {T : ℝ}
    (hT : (2 : ℝ) ^ (1 / κ) ≤ T) :
    (Nsigma σ T (2 * T) : ℝ) ≤ Kpow κ * T ^ (1 - κ ^ 2) :=
  Nsigma_box_le_power hκ hκ4 hσ hσ1 hT
-- 4. σ closer to the line (4κ → 2κ)
example {κ σ : ℝ} (hκ : 0 < κ) (hκ4 : κ ≤ 1 / 4) (hσ : 1 / 2 + 2 * κ ≤ σ) (hσ1 : σ ≤ 1) {T : ℝ}
    (hT : (4 : ℝ) ^ (1 / κ) ≤ T) :
    (Nsigma σ T (2 * T) : ℝ) ≤ Kpow κ * T ^ (1 - κ ^ 2) :=
  Nsigma_box_le_power hκ hκ4 hσ hσ1 hT
-- 5. κ up to 1/2
example {κ σ : ℝ} (hκ : 0 < κ) (hκ4 : κ ≤ 1 / 2) (hσ : 1 / 2 + 4 * κ ≤ σ) (hσ1 : σ ≤ 1) {T : ℝ}
    (hT : (4 : ℝ) ^ (1 / κ) ≤ T) :
    (Nsigma σ T (2 * T) : ℝ) ≤ Kpow κ * T ^ (1 - κ ^ 2) :=
  Nsigma_box_le_power hκ hκ4 hσ hσ1 hT
-- 6. the cumulative exponent with /8 instead of /16
example {σ : ℝ} (hσ : 1 / 2 < σ) :
    (fun T : ℝ => (Nsigma σ 0 T : ℝ)) =O[atTop] fun T : ℝ => T ^ (1 - (σ - 1 / 2) ^ 2 / 8) :=
  Nsigma_isBigO_power hσ
-- 7. the tail without the factor 1/θ
example {C θ : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1) {X : ℕ} (hX : 1 ≤ X) :
    ∑' k : ℕ, gMaj C θ (k + X) ≤ C ^ 2 * (X : ℝ) ^ (-θ) :=
  tsum_gMaj_le hθ hθ1 hX
-- 8. the telescoping step with 2θ
example {θ x : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1) (hx : 1 ≤ x) :
    2 * θ * (x + 1) ^ (-θ - 1) ≤ x ^ (-θ) - (x + 1) ^ (-θ) :=
  rpow_neg_step hθ hθ1 hx
-- 9. the divisor bound with n^{ε/2}
example {ε : ℝ} (hε : 0 < ε) (n : ℕ) (hn : n ≠ 0) :
    (ArithmeticFunction.sigma 0 n : ℝ) ≤ divC ε * (n : ℝ) ^ (ε / 2) :=
  sigma_zero_le_divC hε n hn
-- 10. the window mean square with 52 · 2 → 52
example {C θ : ℝ} (hθ : 0 < θ) (hθ2 : θ ≤ 1 / 2)
    (hC : ∀ n : ℕ, n ≠ 0 → (ArithmeticFunction.sigma 0 n : ℝ) ≤ C * (n : ℝ) ^ (θ / 2))
    {X : ℕ} (hX : 1 ≤ X) {T : ℝ} (hT14 : 14 ≤ T) (hTX : (X : ℝ) ≤ T) {σ' : ℝ}
    (hσθ : 1 / 2 + θ ≤ σ') (hσ11 : σ' ≤ 11) :
    ∫ u in (T - 7)..(2 * T + 7), ‖LeanClassics.DensityHyp.fN X ((σ' : ℂ) + u * I)‖ ^ 2 ≤
      2 * ((T + 14) * ∑' k : ℕ, gMaj C θ (k + X)) +
        (52 * C ^ 2 * ((3 * (X : ℝ)) ^ (1 - θ) / (1 - θ)) + 9 * π * (X : ℝ) ^ 2) * T ^ (1 - θ) +
        6 * (X : ℝ) ^ 2 * (26 + 121 * (π / 2)) :=
  fN_window_le_of hθ hθ2 hC hX hT14 hTX hσθ hσ11

-- Positive controls: the true statements, retyped.
example {κ σ : ℝ} (hκ : 0 < κ) (hκ4 : κ ≤ 1 / 4) (hσ : 1 / 2 + 4 * κ ≤ σ) (hσ1 : σ ≤ 1) {T : ℝ}
    (hT : (4 : ℝ) ^ (1 / κ) ≤ T) :
    (Nsigma σ T (2 * T) : ℝ) ≤ 3 / κ ^ 2 * ((4 / κ + 624) * divC κ ^ 2 + 1585) * T ^ (1 - κ ^ 2) :=
  Nsigma_box_le_power hκ hκ4 hσ hσ1 hT
example {σ : ℝ} (hσ : 1 / 2 < σ) (hσ1 : σ ≤ 1) {T : ℝ} (hT : (4 : ℝ) ^ (4 / (σ - 1 / 2)) ≤ T) :
    (Nsigma σ T (2 * T) : ℝ) ≤ Kpow ((σ - 1 / 2) / 4) * T ^ (1 - (σ - 1 / 2) ^ 2 / 16) :=
  Nsigma_box_le_power_sigma hσ hσ1 hT
example {σ : ℝ} (hσ : 1 / 2 < σ) :
    (fun T : ℝ => (Nsigma σ 0 T : ℝ)) =O[atTop] fun T : ℝ => T ^ (1 - (σ - 1 / 2) ^ 2 / 16) :=
  Nsigma_isBigO_power hσ
example {C θ : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1) {X : ℕ} (hX : 1 ≤ X) :
    ∑' k : ℕ, gMaj C θ (k + X) ≤ C ^ 2 * (X : ℝ) ^ (-θ) / θ :=
  tsum_gMaj_le hθ hθ1 hX
example {ε : ℝ} (hε : 0 < ε) (n : ℕ) (hn : n ≠ 0) :
    (ArithmeticFunction.sigma 0 n : ℝ) ≤ divC ε * (n : ℝ) ^ ε :=
  sigma_zero_le_divC hε n hn
example {C θ : ℝ} (hθ : 0 < θ) (hθ2 : θ ≤ 1 / 2)
    (hC : ∀ n : ℕ, n ≠ 0 → (ArithmeticFunction.sigma 0 n : ℝ) ≤ C * (n : ℝ) ^ (θ / 2))
    {X : ℕ} (hX : 1 ≤ X) {T : ℝ} (hT14 : 14 ≤ T) (hTX : (X : ℝ) ≤ T) {σ' : ℝ}
    (hσθ : 1 / 2 + θ ≤ σ') (hσ11 : σ' ≤ 11) :
    ∫ u in (T - 7)..(2 * T + 7), ‖LeanClassics.DensityHyp.fN X ((σ' : ℂ) + u * I)‖ ^ 2 ≤
      2 * ((T + 14) * ∑' k : ℕ, gMaj C θ (k + X)) +
        (52 * C ^ 2 * ((3 * (X : ℝ)) ^ (1 - θ) / (1 - θ)) * 2 + 9 * π * (X : ℝ) ^ 2) * T ^ (1 - θ) +
        6 * (X : ℝ) ^ 2 * (26 + 121 * (π / 2)) :=
  fN_window_le_of hθ hθ2 hC hX hT14 hTX hσθ hσ11
