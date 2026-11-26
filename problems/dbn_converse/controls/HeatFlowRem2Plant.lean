import DbnConverse
-- Control for HeatFlowRem2: the lines marked FAIL must each fail; nothing else may.
open DbnConverse.HeatFlow.Rem2 DbnConverse.HeatFlow.C1 DbnConverse.HeatFlow.C0 DbnConverse.HeatFlow.Saddle
open DbnConverse.HeatFlow.Approx DbnConverse.HeatFlow.Phase DbnConverse.HeatFlow Real Complex Set MeasureTheory
-- 1. arg bound with 3|r||q| in place of 4|r||q|
example {r q : ℝ} (hr : |r| ≤ 1 / 100) : Complex.arg (⟨1 + r + q, q⟩ : ℂ) - q - (r + q) * q ≤ -q ^ 2 / 4 + 3 * |r| * |q| := arg_bound hr -- FAIL
-- 2. second-order part of h with half the quartic term
example {a : ℝ} (ha : 0 < a) (u : ℝ) {z : ℂ} (hz : ‖z‖ ≤ a / 2) : ‖hU a u z - h1 u z / a‖ ≤ (|u| * ‖z‖ ^ 2 + π * ‖z‖ ^ 4 / 2) / a ^ 2 := norm_h2_le ha u hz -- FAIL
-- 3. pointwise bound with a³ in place of a²
example {a u ρ : ℝ} (ha : 69000 ≤ a) (hu : |u| ≤ 100) (hρ : |ρ| ≤ 1) (τ : ℝ) : ‖Fr a u ρ τ‖ ≤ gR u τ / a ^ 3 := norm_Fr_le ha hu hρ τ -- FAIL
-- 4. the constant with 90 in place of 91
example (u : ℝ) : Kint u ≤ 90 + 40 * |u| + 13 / 2 * u ^ 2 := Kint_le u -- FAIL
-- 5. the Q_N corollary below a = 69000
example {T' : ℝ} (hT : 0 < T') {u : ℝ} (ha : 60000 ≤ aOf T') (hu : |u| ≤ 100) : ‖Qr ⌊aOf T'⌋₊ T' u - C0int (rhoOf ⌊aOf T'⌋₊ (aOf T')) - C1int (rhoOf ⌊aOf T'⌋₊ (aOf T')) u / aOf T'‖ ≤ (91 + 40 * |u| + 13 / 2 * u ^ 2) / aOf T' ^ 2 := norm_Qr_floor_sub_C1_le' hT ha hu -- FAIL
-- 6. the far-region exponent with πτ²/2 in place of πτ²/4
example {a u ρ τ : ℝ} (ha : 69000 ≤ a) (hρ : |ρ| ≤ 1) : (2 * π * I * zOf ρ τ ^ 2 + hU a u (zOf ρ τ)).re ≤ |u| * (Zf τ / a + 2) - π * τ ^ 2 / 2 + 4 * π * hh * |τ| := re_E_le ha hρ -- FAIL
-- 7. far region with 2e^{−τ²/2} in place of 3e^{−τ²/2}
example {a u ρ τ : ℝ} (ha : 69000 ≤ a) (hu : |u| ≤ 100) (hρ : |ρ| ≤ 1) (hZ : a / 40 < Zf τ) : ‖Fr a u ρ τ‖ * a ^ 2 ≤ 2 * Real.exp (-(1 / 2) * τ ^ 2) := norm_Fr_le_far ha hu hρ hZ -- FAIL
-- 8. the identity with + C1int/a
example {a u ρ : ℝ} (hF : Integrable (Fr a u ρ)) : cexp (π / 8 * I) * (∫ τ : ℝ, saddleF a u ρ τ) - C0int ρ + C1int ρ u / a = cexp (π / 8 * I) * ∫ τ : ℝ, Fr a u ρ τ := saddle_sub_eq hF -- FAIL
-- passing controls
example {r q : ℝ} (hr : |r| ≤ 1 / 100) : Complex.arg (⟨1 + r + q, q⟩ : ℂ) - q - (r + q) * q ≤ -q ^ 2 / 4 + 4 * |r| * |q| := arg_bound hr
example {a : ℝ} (ha : 0 < a) (u : ℝ) {z : ℂ} (hz : ‖z‖ ≤ a / 2) : ‖hU a u z - h1 u z / a‖ ≤ (|u| * ‖z‖ ^ 2 + π * ‖z‖ ^ 4) / a ^ 2 := norm_h2_le ha u hz
example {a u ρ : ℝ} (ha : 69000 ≤ a) (hu : |u| ≤ 100) (hρ : |ρ| ≤ 1) (τ : ℝ) : ‖Fr a u ρ τ‖ ≤ gR u τ / a ^ 2 := norm_Fr_le ha hu hρ τ
example (u : ℝ) : Kint u ≤ 91 + 40 * |u| + 13 / 2 * u ^ 2 := Kint_le u
example {T' : ℝ} (hT : 0 < T') {u : ℝ} (ha : 69000 ≤ aOf T') (hu : |u| ≤ 100) : ‖Qr ⌊aOf T'⌋₊ T' u - C0int (rhoOf ⌊aOf T'⌋₊ (aOf T')) - C1int (rhoOf ⌊aOf T'⌋₊ (aOf T')) u / aOf T'‖ ≤ (91 + 40 * |u| + 13 / 2 * u ^ 2) / aOf T' ^ 2 := norm_Qr_floor_sub_C1_le' hT ha hu
example {a u ρ : ℝ} (hF : Integrable (Fr a u ρ)) : cexp (π / 8 * I) * (∫ τ : ℝ, saddleF a u ρ τ) - C0int ρ - C1int ρ u / a = cexp (π / 8 * I) * ∫ τ : ℝ, Fr a u ρ τ := saddle_sub_eq hF
