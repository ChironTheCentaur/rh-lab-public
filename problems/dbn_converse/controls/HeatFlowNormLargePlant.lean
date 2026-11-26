import DbnConverse
-- Control for HeatFlowNormLarge: the lines marked FAIL must each fail; nothing else may.
open DbnConverse.HeatFlow.NormLarge DbnConverse.HeatFlow.NormIneq DbnConverse.HeatFlow.Rem2 DbnConverse.HeatFlow.C0
open DbnConverse.HeatFlow.Saddle DbnConverse.HeatFlow.AriasNorm DbnConverse.HeatFlow.Phase DbnConverse.HeatFlow Real Complex
-- 1. the line bound with 71/100 in place of 7/10
example {a ρ : ℝ} (ha : 69000 ≤ a) (hρ : |ρ| ≤ 1) (τ : ℝ) : 71 / 100 ≤ ‖1 + zOf ρ τ / (a : ℂ)‖ := norm_w_ge ha hρ τ -- FAIL
-- 2. the u >= 0 exponent with 2/7 in place of 3/7
example {a u ρ τ : ℝ} (ha : 69000 ≤ a) (hρ : |ρ| ≤ 1) (hu : 0 ≤ u) : (2 * π * I * zOf ρ τ ^ 2 + hU a u (zOf ρ τ)).re ≤ 2 / 7 * u - π * τ ^ 2 / 4 + 4 * π * hh * |τ| := re_E_le_pos ha hρ hu -- FAIL
-- 3. the Gaussian saddle bound with 141 in place of 142
example {a u ρ : ℝ} (ha : 69000 ≤ a) (hρ : |ρ| ≤ 1) (τ : ℝ) : ‖saddleF a u ρ τ‖ ≤ Real.exp (3 * |u| + 141 + u ^ 2 / 10 ^ 9) / 2 * Real.exp (-(1 / 2) * τ ^ 2) := norm_saddleF_le_gauss ha hρ τ -- FAIL
-- 4. the u <= -97 case without the 1/2
example {T' : ℝ} (hT : 0 < T') (ha : 69000 ≤ aOf T') {u : ℝ} (hu : u ≤ -97) : ‖Qr ⌊aOf T'⌋₊ T' u‖ ≤ ariasB' (aOf T') u := norm_Qr_neg hT ha hu -- FAIL
-- 5. the pointwise u >= 0 bound for u <= 0
example {a u ρ : ℝ} (ha : 69000 ≤ a) (hu : u ≤ 0) (hρ : |ρ| ≤ 1) (τ : ℝ) : ‖saddleF a u ρ τ - C0F ρ τ‖ ≤ Dpos u τ / a := norm_sub_C0F_le ha hu hρ τ -- FAIL
-- 6. the integral bound with 0.1 in place of 0.2
example {u : ℝ} (hu : 100 ≤ u) : ∫ τ : ℝ, Dpos u τ ≤ 0.1 * Real.exp (Real.log 9 * u) := integral_Dpos_le hu -- FAIL
-- 7. the u >= 100 case from u >= 99
example {T' : ℝ} (hT : 0 < T') (ha : 69000 ≤ aOf T') {u : ℝ} (hu : 99 ≤ u) : ‖Qr ⌊aOf T'⌋₊ T' u‖ ≤ 1 / 2 + ariasB' (aOf T') u := norm_Qr_pos hT ha hu -- FAIL
-- 8. AriasNorm with 1/3 in place of 1/2
example : ∀ T' : ℝ, 0 < T' → 69000 ≤ aOf T' → ∀ u : ℝ, ‖Qr ⌊aOf T'⌋₊ T' u‖ ≤ 1 / 3 + ariasB' (aOf T') u := ariasNorm -- FAIL
-- passing controls
example {a ρ : ℝ} (ha : 69000 ≤ a) (hρ : |ρ| ≤ 1) (τ : ℝ) : 7 / 10 ≤ ‖1 + zOf ρ τ / (a : ℂ)‖ := norm_w_ge ha hρ τ
example {u : ℝ} (hu : 100 ≤ u) : ∫ τ : ℝ, Dpos u τ ≤ 0.2 * Real.exp (Real.log 9 * u) := integral_Dpos_le hu
example : AriasNorm := ariasNorm
example : AriasNormLarge := ariasNormLarge
