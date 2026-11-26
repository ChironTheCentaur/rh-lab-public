import LeanClassics.Backlund
-- Control for Backlund*: every example before "Positive controls" MUST fail
-- (lines pinned in controls/plant_backlund.sh); the positive controls after it MUST NOT.
open Complex Filter Asymptotics LeanClassics.Density LeanClassics.Backlund

-- 1. O(log T) in place of o(log T) (the iff is with little-o)
example : LindelofHyp ↔ ∀ σ : ℝ, 1 / 2 < σ →
    (fun T : ℝ => (Nsigma σ T (T + 1) : ℝ)) =O[atTop] Real.log := lindelof_iff_backlundCount
-- 2. σ = 1/2 included
example : LindelofHyp ↔ ∀ σ : ℝ, 1 / 2 ≤ σ →
    (fun T : ℝ => (Nsigma σ T (T + 1) : ℝ)) =o[atTop] Real.log := lindelof_iff_backlundCount
-- 3. o(1) in place of o(log T)
example (h : LindelofHyp) : ∀ σ : ℝ, 1 / 2 < σ →
    (fun T : ℝ => (Nsigma σ T (T + 1) : ℝ)) =o[atTop] (fun _ => (1 : ℝ)) :=
  backlundCount_of_lindelof h
-- 4. the Lindelöf bound with exponent 0
example (h : BacklundCount) : ∃ C : ℝ, ∀ t : ℝ, 3 ≤ |t| →
    ‖riemannZeta (1 / 2 + t * I)‖ ≤ C := lindelof_of_backlundCount h
-- 5. Jensen constant 4δ/9 (it is 2δ/9)
example {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 2) {t : ℝ} (ht : 2 ≤ t) {M : ℝ}
    (hM : 1 ≤ M) (hMb : ∀ z ∈ Metric.sphere (2 + t * I) (3 / 2 - δ / 3), ‖riemannZeta z‖ ≤ M)
    (F : Finset ℂ) (hF : ∀ ρ ∈ F, 1 / 2 + δ ≤ ρ.re ∧ ρ.re < 1 ∧ |ρ.im - t| ≤ δ / 3) :
    4 * δ / 9 * ∑ ρ ∈ F, (Zeta23.zeroMult ρ : ℝ) ≤ Real.log M + Real.log 6 :=
  count_le_log hδ hδ' ht hM hMb F hF
-- 6. Nsigma_add without a ≤ b
example {σ a b c : ℝ} (hbc : b ≤ c) : Nsigma σ a c = Nsigma σ a b + Nsigma σ b c :=
  Nsigma_add hbc
-- 7. the zero-free disc is the big one (g ≠ 0 on |z − c| ≤ R)
example {f : ℂ → ℂ} {c : ℂ} {r R : ℝ} (hrR : r < R)
    (hf : AnalyticOnNhd ℂ f (Metric.closedBall c R))
    (hfin : ∀ u ∈ Metric.closedBall c R, analyticOrderAt f u ≠ ⊤) :
    ∃ (S : Finset ℂ) (g : ℂ → ℂ), (∀ u ∈ S, u ∈ Metric.closedBall c r ∧ f u = 0) ∧
      AnalyticOnNhd ℂ g (Metric.ball c R) ∧ (∀ z ∈ Metric.closedBall c R, g z ≠ 0) ∧
      ∀ z ∈ Metric.ball c R, f z = (∏ u ∈ S, (z - u) ^ (analyticOrderAt f u).toNat) * g z :=
  factor_zeros hrR hf hfin
-- 8. the line bound on Re s = 1/2 + δ (it is 1/2 + 2δ)
example (hB : BacklundCount) {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 4) {ε : ℝ} (hε : 0 < ε) :
    ∃ T : ℝ, 6 ≤ T ∧ ∀ t : ℝ, T ≤ t →
      ‖riemannZeta (((1 / 2 + δ : ℝ) : ℂ) + t * I)‖ ≤ 2 * t ^ ε :=
  zeta_line_bound_of_count hB hδ0 hδ hε

-- Positive controls: the true statements, retyped
example : LindelofHyp ↔ ∀ σ : ℝ, 1 / 2 < σ →
    (fun T : ℝ => (Nsigma σ T (T + 1) : ℝ)) =o[atTop] Real.log := lindelof_iff_backlundCount
example (h : BacklundCount) : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ t : ℝ, 3 ≤ |t| →
    ‖riemannZeta (1 / 2 + t * I)‖ ≤ C * |t| ^ ε := lindelof_of_backlundCount h
example {σ a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) : Nsigma σ a c = Nsigma σ a b + Nsigma σ b c :=
  Nsigma_add hab hbc
example (hB : BacklundCount) {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 4) {ε : ℝ} (hε : 0 < ε) :
    ∃ T : ℝ, 6 ≤ T ∧ ∀ t : ℝ, T ≤ t →
      ‖riemannZeta (((1 / 2 + 2 * δ : ℝ) : ℂ) + t * I)‖ ≤ 2 * t ^ ε :=
  zeta_line_bound_of_count hB hδ0 hδ hε
