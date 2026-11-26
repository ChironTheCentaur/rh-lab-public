import DbnConverse
-- Control for HeatFlowNormIneq: the lines marked FAIL must each fail; nothing else may.
open DbnConverse.HeatFlow.NormIneq DbnConverse.HeatFlow.Rem2 DbnConverse.HeatFlow.C1 DbnConverse.HeatFlow.C0
open DbnConverse.HeatFlow.Saddle DbnConverse.HeatFlow.AriasNorm DbnConverse.HeatFlow.Phase DbnConverse.HeatFlow Real Complex
-- 1. the deficit with 30/100000 in place of 29/100000
example {ρ : ℝ} (hρ : |ρ| ≤ 999 / 1000) : ‖C0int ρ‖ ≤ 1 / 2 - 30 / 100000 := norm_C0int_le_sub hρ -- FAIL
-- 2. the crude C1 bound with 4.4 in place of 4.49
example {ρ : ℝ} (hρ : |ρ| ≤ 1) (u : ℝ) : ‖C1int ρ u‖ ≤ 4.4 + 2.432 * |u| := norm_C1int_le_crude hρ u -- FAIL
-- 3. the edge C1 bound with 0.05 in place of 0.055
example {ρ : ℝ} (h0 : 999 / 1000 ≤ |ρ|) (h1 : |ρ| ≤ 1) (u : ℝ) : ‖C1int ρ u‖ ≤ 0.05 + 0.1254 * |u| := norm_C1int_le_edge h0 h1 u -- FAIL
-- 4. |B| at rho = 1 with 0.1 in place of 0.1101
example : ‖(E0 1 + (Real.sqrt 2 : ℂ) / 2) / 4‖ ≤ 0.1 := norm_B_one -- FAIL
-- 5. |A| at rho = 1 with 0.017 in place of 0.018
example : ‖-(Real.sqrt 2 : ℂ) / 16 - I * π * E0 1 / 12 - 11 * I * (Real.sqrt 2 : ℂ) * π / 192‖ ≤ 0.017 := norm_A_one -- FAIL
-- 6. the symmetry with (-1)^(k+1)
example (k : ℕ) (ρ : ℝ) : Mom k (-ρ) = (-1) ^ (k + 1) * Mom k ρ := Mom_neg k ρ -- FAIL
-- 7. the 2-D inequality without ariasB'
example {a u ρ : ℝ} (ha : 69000 ≤ a) (hρ : |ρ| ≤ 1) : ‖C0int ρ + C1int ρ u / a‖ + (91 + 40 * |u| + 13 / 2 * u ^ 2) / a ^ 2 ≤ 1 / 2 := norm_C0_add_C1_le ha hρ -- FAIL
-- 8. AriasNormSmall on |u| <= 101
example : ∀ T' : ℝ, 0 < T' → 69000 ≤ aOf T' → ∀ u : ℝ, |u| ≤ 101 → ‖Qr ⌊aOf T'⌋₊ T' u‖ ≤ 1 / 2 + ariasB' (aOf T') u := ariasNormSmall -- FAIL
-- passing controls
example {ρ : ℝ} (hρ : |ρ| ≤ 999 / 1000) : ‖C0int ρ‖ ≤ 1 / 2 - 29 / 100000 := norm_C0int_le_sub hρ
example {ρ : ℝ} (hρ : |ρ| ≤ 1) (u : ℝ) : ‖C1int ρ u‖ ≤ 4.49 + 2.432 * |u| := norm_C1int_le_crude hρ u
example {ρ : ℝ} (h0 : 999 / 1000 ≤ |ρ|) (h1 : |ρ| ≤ 1) (u : ℝ) : ‖C1int ρ u‖ ≤ 0.055 + 0.1254 * |u| := norm_C1int_le_edge h0 h1 u
example (k : ℕ) (ρ : ℝ) : Mom k (-ρ) = (-1) ^ k * Mom k ρ := Mom_neg k ρ
example {a u ρ : ℝ} (ha : 69000 ≤ a) (hρ : |ρ| ≤ 1) : ‖C0int ρ + C1int ρ u / a‖ + (91 + 40 * |u| + 13 / 2 * u ^ 2) / a ^ 2 ≤ 1 / 2 + ariasB' a u := norm_C0_add_C1_le ha hρ
example : ∀ T' : ℝ, 0 < T' → 69000 ≤ aOf T' → ∀ u : ℝ, |u| ≤ 100 → ‖Qr ⌊aOf T'⌋₊ T' u‖ ≤ 1 / 2 + ariasB' (aOf T') u := ariasNormSmall
