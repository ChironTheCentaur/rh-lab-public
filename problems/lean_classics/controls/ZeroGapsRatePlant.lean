import LeanClassics.ZeroGapsRate
-- Control for ZeroGapsRate: every example before "Positive controls" MUST fail
-- (lines pinned in controls/plant_zero_gaps_rate.sh); the positive controls after it MUST NOT.
open Filter LeanClassics.ZeroGaps LeanClassics.ZeroGapsRate

-- 1. the RH-strength rate A / log log T (one log fewer)
example : ∃ A : ℝ, 0 < A ∧ ∃ T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T → ∃ ρ : ℂ, riemannZeta ρ = 0 ∧ 0 < ρ.re ∧
    ρ.re < 1 ∧ T < ρ.im ∧ ρ.im ≤ T + A / Real.log (Real.log T) := riemannZeta_zero_in_window_rate
-- 2. the zero claimed on the critical line (the theorem gives only 0 < Re ρ < 1)
example : ∃ A : ℝ, 0 < A ∧ ∃ T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T → ∃ ρ : ℂ, riemannZeta ρ = 0 ∧
    ρ.re = 1 / 2 ∧ T < ρ.im ∧ ρ.im ≤ T + A / Real.log (Real.log (Real.log T)) :=
  riemannZeta_zero_in_window_rate
-- 3. every A > 0 (the constant is fixed, not arbitrary)
example : ∀ A : ℝ, 0 < A → ∃ T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T → ∃ ρ : ℂ, riemannZeta ρ = 0 ∧ 0 < ρ.re ∧
    ρ.re < 1 ∧ T < ρ.im ∧ ρ.im ≤ T + A / Real.log (Real.log (Real.log T)) :=
  riemannZeta_zero_in_window_rate
-- 4. δ below the threshold A / log log log T
example : ∀ᶠ T in atTop, ∀ δ : ℝ, Aconst / Real.log (Real.log (Real.log T)) / 2 ≤ δ → δ ≤ 1 / 4 →
    ∃ ρ : ℂ, riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im - T| ≤ δ := eventually_zero_near_rate
-- 5. the step constant 24 replaced by 23
example {ε : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1) :
    (4 * ε) ^ (1 - θ₀) * (6 * (3 + ε)) ^ θ₀ ≤ 23 * ε ^ (1 - θ₀) := step_le h0 h1
-- 6. the induction factor 25 replaced by 26
example {e : ℝ} (he : 0 < e) (k : ℕ) : 26 * bnd e k ^ (1 - θ₀) ≤ bnd e (k + 1) := bnd_succ he k
-- 7. the step count (nSteps δ + 1) ≤ 10/δ (it is ≤ 11/δ)
example {δ : ℝ} (h0 : 0 < δ) (h : δ ≤ 1 / 4) : ((nSteps δ + 1 : ℕ) : ℝ) ≤ 10 / δ :=
  nSteps_succ_le h0 h
-- 8. the final bound b_{K+1} ≤ δ/16 (it is ≤ δ/8)
example : ∃ T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T → ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 4 →
    bnd (Real.log 3 / Real.log T) (nSteps δ + 1) ≤ δ / 16 → ¬ NoZeroNear T δ :=
  exists_zero_near_of_bnd

-- Positive controls: the true statements, retyped, are accepted.
example : ∃ A : ℝ, 0 < A ∧ ∃ T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T → ∃ ρ : ℂ, riemannZeta ρ = 0 ∧ 0 < ρ.re ∧
    ρ.re < 1 ∧ T < ρ.im ∧ ρ.im ≤ T + A / Real.log (Real.log (Real.log T)) :=
  riemannZeta_zero_in_window_rate
example : ∃ A : ℝ, 0 < A ∧ ∃ T₀ : ℝ, ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 →
    T₀ ≤ ρ.im → ∃ ρ' : ℂ, riemannZeta ρ' = 0 ∧ 0 < ρ'.re ∧ ρ'.re < 1 ∧ ρ.im < ρ'.im ∧
      ρ'.im ≤ ρ.im + A / Real.log (Real.log (Real.log ρ.im)) := riemannZeta_zero_gap_rate
example : ∀ᶠ T in atTop, ∀ δ : ℝ, Aconst / Real.log (Real.log (Real.log T)) ≤ δ → δ ≤ 1 / 4 →
    ∃ ρ : ℂ, riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im - T| ≤ δ := eventually_zero_near_rate
example {ε : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1) :
    (4 * ε) ^ (1 - θ₀) * (6 * (3 + ε)) ^ θ₀ ≤ 24 * ε ^ (1 - θ₀) := step_le h0 h1
example {e : ℝ} (he : 0 < e) (k : ℕ) : 25 * bnd e k ^ (1 - θ₀) ≤ bnd e (k + 1) := bnd_succ he k
example : 0 < Aconst := Aconst_pos
