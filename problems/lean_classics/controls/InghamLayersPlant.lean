import LeanClassics.InghamLayers
-- Control for InghamLayers: every example before "Positive controls" MUST fail (lines pinned in
-- controls/plant_inghamlayers.sh); the positive controls after it MUST NOT.
open LeanClassics.InghamLayers LeanClassics.InghamZeroSum LeanClassics.SBMGen Zeta23

-- 1. the layer indicator with a strict inequality
example {jh β : ℝ} (hjh : 0 < jh) : (if jh ≤ max (β - 1 / 2) 0 then (1 : ℝ) else 0) = (if 1 / 2 + jh < β then 1 else 0) := ind_layer hjh
-- 2. the layer indicator at jh = 0 (the on-line zeros are not a layer)
example (β : ℝ) : (if (0 : ℝ) ≤ max (β - 1 / 2) 0 then (1 : ℝ) else 0) = (if 1 / 2 + 0 ≤ β then 1 else 0) := ind_layer (le_refl _)
-- 3. the dyadic bound without the factor 4
example {T t : ℝ} (hT : 0 < T) {K : ℕ} (htK : t ≤ 2 ^ K * T) : T ^ 2 / (T ^ 2 + t ^ 2) ≤ ∑ k ∈ Finset.range (K + 1), (1 / 4 : ℝ) ^ k * (if t ≤ 2 ^ k * T then 1 else 0) := w_le_dyadic hT htK
-- 4. one layer with the boundary exponent e = 2 allowed
example {σ T Kc e : ℝ} (hT : 0 < T) (he : e ≤ 2) (hK : ∀ U, T ≤ U → (LeanClassics.Density.Nsigma σ 0 U : ℝ) ≤ Kc * U ^ e) : ∑' ρ : UZ, um ρ * wS σ T ρ.1 ≤ 4 * (Kc * T ^ e) * (1 - 2 ^ e / 4)⁻¹ := upper_layer_le hT he hK
-- 5. the layer sum starting at j = 0
example {u h Λ : ℝ} (hu : 0 ≤ u) (hh : 0 < h) (hΛ : 0 ≤ Λ) {J : ℕ} (huJ : u < (J + 1) * h) : Real.exp (u * Λ) ≤ Real.exp (h * Λ) + ∑ j ∈ Finset.Icc 0 J, Real.exp ((j + 1) * h * Λ) * (if (j : ℝ) * h ≤ u then 1 else 0) := exp_layer hu hh hΛ huJ
-- 6. the carrier layer without the conjugate factor 2
example {σ T Kc e : ℝ} (hT : 0 < T) (he : e < 2) (hK : ∀ U, T ≤ U → (LeanClassics.Density.Nsigma σ 0 U : ℝ) ≤ Kc * U ^ e) : ∑' ρ : zetaZeroConfig.carrier, (zeroMult (ρ : ℂ) : ℝ) * wS σ T ρ ≤ 4 * (Kc * T ^ e) * (1 - 2 ^ e / 4)⁻¹ := carrier_layer_le hT he hK
-- 7. the main theorem with ε = 1/2 allowed
example {b : ℝ} (hb : ZeroFreeRight b) {h ε : ℝ} (hh : 0 < h) (hε : 0 < ε) (hε1 : ε ≤ 1 / 2) := tsum_wOff_le hb hh hε hε1

-- Positive controls: the true statements, retyped, are accepted.
example {jh β : ℝ} (hjh : 0 < jh) : (if jh ≤ max (β - 1 / 2) 0 then (1 : ℝ) else 0) = (if 1 / 2 + jh ≤ β then 1 else 0) := ind_layer hjh
example {T t : ℝ} (hT : 0 < T) {K : ℕ} (htK : t ≤ 2 ^ K * T) : T ^ 2 / (T ^ 2 + t ^ 2) ≤ ∑ k ∈ Finset.range (K + 1), 4 * (1 / 4 : ℝ) ^ k * (if t ≤ 2 ^ k * T then 1 else 0) := w_le_dyadic hT htK
example {σ T Kc e : ℝ} (hT : 0 < T) (he : e < 2) (hK : ∀ U, T ≤ U → (LeanClassics.Density.Nsigma σ 0 U : ℝ) ≤ Kc * U ^ e) : ∑' ρ : UZ, um ρ * wS σ T ρ.1 ≤ 4 * (Kc * T ^ e) * (1 - 2 ^ e / 4)⁻¹ := upper_layer_le hT he hK
example {u h Λ : ℝ} (hu : 0 ≤ u) (hh : 0 < h) (hΛ : 0 ≤ Λ) {J : ℕ} (huJ : u < (J + 1) * h) : Real.exp (u * Λ) ≤ Real.exp (h * Λ) + ∑ j ∈ Finset.Icc 1 J, Real.exp ((j + 1) * h * Λ) * (if (j : ℝ) * h ≤ u then 1 else 0) := exp_layer hu hh hΛ huJ
example {σ T Kc e : ℝ} (hT : 0 < T) (he : e < 2) (hK : ∀ U, T ≤ U → (LeanClassics.Density.Nsigma σ 0 U : ℝ) ≤ Kc * U ^ e) : ∑' ρ : zetaZeroConfig.carrier, (zeroMult (ρ : ℂ) : ℝ) * wS σ T ρ ≤ 2 * (4 * (Kc * T ^ e) * (1 - 2 ^ e / 4)⁻¹) := carrier_layer_le hT he hK
example {b : ℝ} (hb : ZeroFreeRight b) {h ε : ℝ} (hh : 0 < h) (hε : 0 < ε) (hε1 : ε < 1 / 2) := tsum_wOff_le hb hh hε hε1
