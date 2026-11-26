import DbnConverse
-- Control for HeatFlowSaddle: the lines marked FAIL must each fail; nothing else may.
open DbnConverse.HeatFlow.Saddle DbnConverse.HeatFlow.Approx DbnConverse.HeatFlow.Phase
open DbnConverse.HeatFlow Real Complex Set MeasureTheory
-- 1. the saddle form without the e^{iπ/8} phase
example {T' : ℝ} (hT : 0 < T') (N : ℕ) (u : ℝ) : Qr N T' u = ∫ τ : ℝ, saddleF (aOf T') u (rhoOf N (aOf T')) τ := Qr_saddle hT N u -- FAIL
-- 2. the saddle form with T' ≥ 0 only
example {T' : ℝ} (hT : 0 ≤ T') (N : ℕ) (u : ℝ) : Qr N T' u = cexp (π / 8 * I) * ∫ τ : ℝ, saddleF (aOf T') u (rhoOf N (aOf T')) τ := Qr_saddle hT N u -- FAIL
-- 3. the saddle form with ρ = 1 + 2(a − N) (wrong sign) is not the theorem
example {T' : ℝ} (hT : 0 < T') (N : ℕ) (u : ℝ) : Qr N T' u = cexp (π / 8 * I) * ∫ τ : ℝ, saddleF (aOf T') u (1 + 2 * (aOf T' - N)) τ := Qr_saddle hT N u -- FAIL
-- 4. the h_u bound beyond ‖z‖ ≤ a/2
example {a : ℝ} (ha : 0 < a) (u : ℝ) {z : ℂ} (hz : ‖z‖ ≤ a) : ‖hU a u z‖ ≤ (3 * |u| * ‖z‖ / 2 + 4 * π * ‖z‖ ^ 3 / 3) / a := norm_hU_le ha u hz -- FAIL
-- 5. the h_u bound with the cubic coefficient halved
example {a : ℝ} (ha : 0 < a) (u : ℝ) {z : ℂ} (hz : ‖z‖ ≤ a / 2) : ‖hU a u z‖ ≤ (3 * |u| * ‖z‖ / 2 + 2 * π * ‖z‖ ^ 3 / 3) / a := norm_hU_le ha u hz -- FAIL
-- 6. the cubic log remainder at ‖x‖ = 1
example {x : ℂ} (hx : ‖x‖ ≤ 1) : ‖Complex.log (1 + x) - x + x ^ 2 / 2‖ ≤ ‖x‖ ^ 3 / (3 * (1 - ‖x‖)) := norm_log_cubic_le hx -- FAIL
-- 7. the line point at τ = 0 equals 0 (false: it is N + 1/2)
example (N : ℕ) : ((N : ℂ) + 1 / 2 + η * (0 : ℝ)) = 0 := w_ne N 0 -- FAIL
-- 8. the denominator without the (−1)^N
example (N : ℕ) (τ : ℝ) : cexp (π * I * ((N : ℂ) + 1 / 2 + η * τ)) - cexp (-(π * I * ((N : ℂ) + 1 / 2 + η * τ))) = 2 * I * Complex.cos (π * η * τ) := den_eq N τ -- FAIL
-- passing controls
example {T' : ℝ} (hT : 0 < T') (N : ℕ) (u : ℝ) : Qr N T' u = cexp (π / 8 * I) * ∫ τ : ℝ, saddleF (aOf T') u (rhoOf N (aOf T')) τ := Qr_saddle hT N u
example {T' : ℝ} (hT : 0 < T') (N : ℕ) (u : ℝ) : ‖Qr N T' u‖ = ‖∫ τ : ℝ, saddleF (aOf T') u (rhoOf N (aOf T')) τ‖ := norm_Qr_saddle hT N u
example {a : ℝ} (ha : 0 < a) (u : ℝ) {z : ℂ} (hz : ‖z‖ ≤ a / 2) : ‖hU a u z‖ ≤ (3 * |u| * ‖z‖ / 2 + 4 * π * ‖z‖ ^ 3 / 3) / a := norm_hU_le ha u hz
