import DbnConverse
-- Control for HeatFlowReflectRho: the lines marked FAIL must each fail; nothing else may.
open DbnConverse.HeatFlow.ReflectRho DbnConverse.HeatFlow.PointBounds DbnConverse.HeatFlow.Assembly DbnConverse.HeatFlow.Perturb
local notation "p" => DbnConverse.HeatFlow.Certificate.p
-- 1. Σ n^e without the last term N^e
example {e : ℝ} (he : 0 < e) (N : ℕ) : ∑ n ∈ Finset.Icc 1 N, (n : ℝ) ^ e ≤ (N : ℝ) ^ (e + 1) / (e + 1) := sum_rpow_le he N -- FAIL
-- 2. G₀ ≤ N^{−p} with no 1.01 factor
example {t x : ℝ} (ht : 0 ≤ t) (ht5 : t ≤ 1 / 5) (hx : X ≤ x) : DbnConverse.HeatFlow.PointBounds.G0 t x p ≤ (Nz t x : ℝ) ^ (-p) := G0_le ht ht5 hx -- FAIL
-- 3. bU ≤ log N + 1.5 (true constant is π/2 ≈ 1.5708)
example {t x : ℝ} (ht : 0 ≤ t) (ht5 : t ≤ 1 / 5) (hx : X ≤ x) : bU t x ≤ Real.log (Nz t x) + 1.5 := bU_le ht ht5 hx -- FAIL
-- 4. the heat gain with HB's e taken at t (not t⁻) plus 0.1
example {tm t x : ℝ} (htm : 0 ≤ tm) (htmt : tm ≤ t) (ht5 : t ≤ 1 / 5) (hx : X ≤ x) {n : ℕ} (hn1 : 1 ≤ n) (hn : n ≤ Nz t x) : hw t n * (n : ℝ) ^ (-σA t x) ≤ (n : ℝ) ^ (eR tm - 1 / 10) := hw_rpow_le htm htmt ht5 hx hn1 hn -- FAIL
-- 5. ρ₀' without the factor 1.01
example {tm t x : ℝ} (htm : 0 ≤ tm) (htmt : tm ≤ t) (ht5 : t ≤ 1 / 5) (hx : X ≤ x) : DbnConverse.HeatFlow.PointBounds.G0 t x p * Aj t (Nz t x) (σA t x) 0 ≤ Φ 0 (eR tm) Ns := (rho_bounds htm htmt ht5 hx).1 -- FAIL
-- 6. ρ₁' with (1 + c₁) dropped
example {tm t x : ℝ} (htm : 0 ≤ tm) (htmt : tm ≤ t) (ht5 : t ≤ 1 / 5) (hx : X ≤ x) : DbnConverse.HeatFlow.PointBounds.G1 t x * Aj t (Nz t x) (σA t x) 0 + DbnConverse.HeatFlow.PointBounds.G0 t x p * (c1 * Aj t (Nz t x) (σA t x) 1) ≤ 1.01 * Φ 1 (eR tm) Ns := (rho_bounds htm htmt ht5 hx).2.1 -- FAIL
-- 7. monotone in N the wrong way
example {m : ℕ} {e Ns' N : ℝ} (hNs : 0 < Ns') (hN : Ns' ≤ N) (hA : 0 < Real.log Ns' + K1) (he : 0 < e) (hc : m / (Real.log Ns' + K1) + (e + 1 - p) ≤ 0) : Φ m e Ns' ≤ Φ m e N := by have := Phi_anti hNs hN hA he hc; exact this -- FAIL
-- 8. N_* = 69099
example : Ns = 69099 := by norm_num [Ns] -- FAIL
-- passing controls
example {e : ℝ} (he : 0 < e) (N : ℕ) : ∑ n ∈ Finset.Icc 1 N, (n : ℝ) ^ e ≤ (N : ℝ) ^ (e + 1) / (e + 1) + (N : ℝ) ^ e := sum_rpow_le he N
example {tm t x : ℝ} (htm : 0 ≤ tm) (htmt : tm ≤ t) (ht5 : t ≤ 1 / 5) (hx : X ≤ x) : DbnConverse.HeatFlow.PointBounds.G0 t x p * Aj t (Nz t x) (σA t x) 0 ≤ rho0 tm := (rho_bounds htm htmt ht5 hx).1
