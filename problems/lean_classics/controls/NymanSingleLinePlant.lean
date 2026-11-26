import LeanClassics.NymanSingleLine
-- Control for NymanSingleLine: every example before "Positive controls" MUST fail (lines pinned in
-- controls/plant_nyman_single_line.sh); the positive controls after it MUST NOT.
open MeasureTheory Set LeanClassics.SBMGen LeanClassics.NymanSingleLine

-- 1. the line may sit ON the proved half-plane's edge (σ = b₀)
example {b₀ : ℝ} (h₀ : ZeroFreeRight b₀) (hb₀1 : b₀ < 1) {σ : ℝ} (hb₀σ : b₀ ≤ σ) (hσ1 : σ < 1) {b : ℝ} (hb : 1 / 2 ≤ b) (hbσ : b < σ) : ZeroFreeRight b ↔ NymanRateLine σ b := zeroFreeRight_iff_nymanRateLine h₀ hb₀1 hb₀σ hσ1 hb hbσ
-- 2. b = σ allowed
example {b₀ : ℝ} (h₀ : ZeroFreeRight b₀) (hb₀1 : b₀ < 1) {σ : ℝ} (hb₀σ : b₀ < σ) (hσ1 : σ < 1) {b : ℝ} (hb : 1 / 2 ≤ b) (hbσ : b ≤ σ) : ZeroFreeRight b ↔ NymanRateLine σ b := zeroFreeRight_iff_nymanRateLine h₀ hb₀1 hb₀σ hσ1 hb hbσ
-- 3. the rate for a half-plane 1/8 further left than b
example {b₀ : ℝ} (h₀ : ZeroFreeRight b₀) (hb₀1 : b₀ < 1) {σ : ℝ} (hb₀σ : b₀ < σ) (hσ1 : σ < 1) {b : ℝ} (hb : 1 / 2 ≤ b) (hbσ : b < σ) : ZeroFreeRight b ↔ NymanRateLine σ (b - 1 / 8) := zeroFreeRight_iff_nymanRateLine h₀ hb₀1 hb₀σ hσ1 hb hbσ
-- 4. RH iff the rate for b = 1/4
example {b₀ : ℝ} (h₀ : ZeroFreeRight b₀) (hb₀1 : b₀ < 1) {σ : ℝ} (hb₀σ : b₀ < σ) (hσ1 : σ < 1) : RiemannHypothesis ↔ NymanRateLine σ (1 / 4) := riemannHypothesis_iff_nymanRateLine h₀ hb₀1 hb₀σ hσ1
-- 5. RH iff the rate, expanded, with exponent −(2σ−1) − η (one η too strong)
example {b₀ : ℝ} (h₀ : ZeroFreeRight b₀) (hb₀1 : b₀ < 1) {σ : ℝ} (hb₀σ : b₀ < σ) (hσ1 : σ < 1) : RiemannHypothesis ↔ ∀ η : ℝ, 0 < η → ∃ C : ℝ, ∀ M : ℕ, 1 ≤ M → ∃ c : Fin M → ℂ, ∑ k : Fin M, c k * ((1 / ((k : ℝ) + 1) : ℝ) : ℂ) = 0 ∧ ∫ x in Ioc (0 : ℝ) 1, ‖1 - ∑ k : Fin M, c k * ((Int.fract ((1 / ((k : ℝ) + 1)) / x) : ℝ) : ℂ)‖ ^ 2 * x ^ (2 * σ - 1) ≤ C * (M : ℝ) ^ (-(2 * (σ - 1 / 2)) - η) := riemannHypothesis_iff_nymanRateLine h₀ hb₀1 hb₀σ hσ1
-- 6. a proved half-plane forces b₀ ≥ 1 (false: the tracker gives b₀ < 1)
example {b₀ : ℝ} (h₀ : ZeroFreeRight b₀) : 1 ≤ b₀ := half_le_of_zeroFreeRight h₀
-- 7. the QRH1 instance on lines 3/4 < σ
example (H : LeanClassics.QuasiRH.OAIQuasiRH) {σ : ℝ} (hσ : 3 / 4 < σ) (hσ1 : σ < 1) : RiemannHypothesis ↔ NymanRateLine σ (1 / 2) := riemannHypothesis_iff_nymanRateLine_of_oai H hσ hσ1
-- 8. the Liu instance on lines 3/4 < σ
example (H : LeanClassics.QuasiRH.LiuHalfPlane) {σ : ℝ} (hσ : 3 / 4 < σ) (hσ1 : σ < 1) : RiemannHypothesis ↔ NymanRateLine σ (1 / 2) := riemannHypothesis_iff_nymanRateLine_of_liu H hσ hσ1
-- 9. SOME line, with no proved half-plane left of it (σ > 1/2 only)
example {b₀ : ℝ} (h₀ : ZeroFreeRight b₀) (hb₀1 : b₀ < 1) : RiemannHypothesis ↔ ∃ σ : ℝ, 1 / 2 < σ ∧ σ < 1 ∧ NymanRateLine σ (1 / 2) := riemannHypothesis_iff_exists_nymanRateLine h₀ hb₀1

-- Positive controls: the true statements, retyped, are accepted.
example {b₀ : ℝ} (h₀ : ZeroFreeRight b₀) (hb₀1 : b₀ < 1) {σ : ℝ} (hb₀σ : b₀ < σ) (hσ1 : σ < 1) {b : ℝ} (hb : 1 / 2 ≤ b) (hbσ : b < σ) : ZeroFreeRight b ↔ NymanRateLine σ b := zeroFreeRight_iff_nymanRateLine h₀ hb₀1 hb₀σ hσ1 hb hbσ
example {b₀ : ℝ} (h₀ : ZeroFreeRight b₀) (hb₀1 : b₀ < 1) {σ : ℝ} (hb₀σ : b₀ < σ) (hσ1 : σ < 1) : RiemannHypothesis ↔ ∀ η : ℝ, 0 < η → ∃ C : ℝ, ∀ M : ℕ, 1 ≤ M → ∃ c : Fin M → ℂ, ∑ k : Fin M, c k * ((1 / ((k : ℝ) + 1) : ℝ) : ℂ) = 0 ∧ ∫ x in Ioc (0 : ℝ) 1, ‖1 - ∑ k : Fin M, c k * ((Int.fract ((1 / ((k : ℝ) + 1)) / x) : ℝ) : ℂ)‖ ^ 2 * x ^ (2 * σ - 1) ≤ C * (M : ℝ) ^ (-(2 * (σ - 1 / 2)) + η) := riemannHypothesis_iff_nymanRateLine h₀ hb₀1 hb₀σ hσ1
example {b₀ : ℝ} (h₀ : ZeroFreeRight b₀) : 1 / 2 ≤ b₀ := half_le_of_zeroFreeRight h₀
example {b₀ : ℝ} (h₀ : ZeroFreeRight b₀) (hb₀1 : b₀ < 1) : RiemannHypothesis ↔ ∃ σ : ℝ, b₀ < σ ∧ σ < 1 ∧ NymanRateLine σ (1 / 2) := riemannHypothesis_iff_exists_nymanRateLine h₀ hb₀1
example (H : LeanClassics.QuasiRH.OAIQuasiRH) {σ : ℝ} (hσ : 7 / 8 < σ) (hσ1 : σ < 1) : RiemannHypothesis ↔ NymanRateLine σ (1 / 2) := riemannHypothesis_iff_nymanRateLine_of_oai H hσ hσ1
example (H : LeanClassics.QuasiRH.LiuHalfPlane) {σ : ℝ} (hσ : LeanClassics.QuasiRH.bLiu < σ) (hσ1 : σ < 1) : RiemannHypothesis ↔ NymanRateLine σ (1 / 2) := riemannHypothesis_iff_nymanRateLine_of_liu H hσ hσ1
