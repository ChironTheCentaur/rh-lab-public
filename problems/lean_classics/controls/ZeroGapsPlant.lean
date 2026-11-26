import LeanClassics.ZeroGaps
-- Control for ZeroGaps: every example before "Positive controls" MUST fail
-- (lines pinned in controls/plant_zero_gaps.sh); the positive controls after it MUST NOT.
open Filter LeanClassics.ZeroGaps

-- 1. an empty window T < Im ρ ≤ T (δ = 0)
example : ∃ T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T → ∃ ρ : ℂ, riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧
    T < ρ.im ∧ ρ.im ≤ T := riemannZeta_zero_in_short_window (δ := 1) one_pos
-- 2. the zero claimed on the critical line (the theorem gives only 0 < Re ρ < 1)
example {δ : ℝ} (hδ : 0 < δ) : ∃ T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T → ∃ ρ : ℂ, riemannZeta ρ = 0 ∧
    ρ.re = 1 / 2 ∧ T < ρ.im ∧ ρ.im ≤ T + δ := riemannZeta_zero_in_short_window hδ
-- 3. every T, not only large T
example {δ : ℝ} (hδ : 0 < δ) : ∀ T : ℝ, ∃ ρ : ℂ, riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧
    T < ρ.im ∧ ρ.im ≤ T + δ := riemannZeta_zero_in_short_window hδ
-- 4. one threshold for every δ (quantifiers swapped)
example : ∃ T₀ : ℝ, ∀ δ : ℝ, 0 < δ → ∀ T : ℝ, T₀ ≤ T → ∃ ρ : ℂ, riemannZeta ρ = 0 ∧ 0 < ρ.re ∧
    ρ.re < 1 ∧ T < ρ.im ∧ ρ.im ≤ T + δ := riemannZeta_zero_in_short_window one_pos
-- 5. the open window T < Im ρ < T + δ replaced by the lower half T − δ < Im ρ ≤ T
example {δ : ℝ} (hδ : 0 < δ) : ∃ T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T → ∃ ρ : ℂ, riemannZeta ρ = 0 ∧
    0 < ρ.re ∧ ρ.re < 1 ∧ T - δ < ρ.im ∧ ρ.im ≤ T - δ / 2 := riemannZeta_zero_in_short_window hδ
-- 6. the three-circles exponent below 1/2 (it is log 4 / log 6 ≈ 0.774)
example : θ₀ < 1 / 2 := theta0_lt_one
-- 7. the step length at most δ/8 (it is at most δ/4)
example {δ : ℝ} (hδ : 0 < δ) : stepLen δ ≤ δ / 8 := stepLen_le hδ

-- Positive controls: the true statements, retyped, are accepted.
example {δ : ℝ} (hδ : 0 < δ) : ∃ T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T → ∃ ρ : ℂ, riemannZeta ρ = 0 ∧
    0 < ρ.re ∧ ρ.re < 1 ∧ T < ρ.im ∧ ρ.im ≤ T + δ := riemannZeta_zero_in_short_window hδ
example {δ : ℝ} (hδ : 0 < δ) : ∃ T₀ : ℝ, ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 →
    T₀ ≤ ρ.im → ∃ ρ' : ℂ, riemannZeta ρ' = 0 ∧ 0 < ρ'.re ∧ ρ'.re < 1 ∧ ρ.im < ρ'.im ∧
      ρ'.im ≤ ρ.im + δ := riemannZeta_zero_gap_lt hδ
example {δ : ℝ} (hδ : 0 < δ) : ∀ᶠ T in atTop, ∃ ρ : ℂ, riemannZeta ρ = 0 ∧ 0 < ρ.re ∧
    ρ.re < 1 ∧ T < ρ.im ∧ ρ.im ≤ T + δ := eventually_zero_in_window hδ
example : θ₀ < 1 := theta0_lt_one
example {δ : ℝ} (hδ : 0 < δ) : stepLen δ ≤ δ / 4 := stepLen_le hδ
