import LeanClassics.NthZero
-- Control for NthZero: every example before "Positive controls" MUST fail
-- (lines pinned in controls/plant_nth_zero.sh); the positive controls after it MUST NOT.
open Filter Topology Asymptotics LeanClassics.NthZero LeanClassics.RvM Zeta23

-- 1. γ_n log n / (πn) → 1 (drops the factor 2)
example : Tendsto (fun n : ℕ =>
      sInf {T : ℝ | n ≤ ∑ᶠ ρ ∈ {ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im ∧
        ρ.im ≤ T}, (analyticOrderAt riemannZeta ρ).toNat}
        * Real.log n / (Real.pi * n)) atTop (𝓝 1) := nth_zero_asymptotic
-- 2. limit 2 instead of 1
example : Tendsto (fun n : ℕ =>
      sInf {T : ℝ | n ≤ ∑ᶠ ρ ∈ {ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im ∧
        ρ.im ≤ T}, (analyticOrderAt riemannZeta ρ).toNat}
        * Real.log n / (2 * Real.pi * n)) atTop (𝓝 2) := nth_zero_asymptotic
-- 3. γ_n ~ 2πn (drops the log)
example : (fun n : ℕ =>
      sInf {T : ℝ | n ≤ ∑ᶠ ρ ∈ {ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im ∧
        ρ.im ≤ T}, (analyticOrderAt riemannZeta ρ).toNat})
      ~[atTop] (fun n : ℕ => 2 * Real.pi * n) := nth_zero_isEquivalent
-- 4. counting zeros with Im ρ < T instead of ≤ T
example : (fun n : ℕ =>
      sInf {T : ℝ | n ≤ ∑ᶠ ρ ∈ {ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im ∧
        ρ.im < T}, (analyticOrderAt riemannZeta ρ).toNat})
      ~[atTop] (fun n : ℕ => 2 * Real.pi * n / Real.log n) := nth_zero_isEquivalent
-- 5. h(T) > 0 for T > 0 (false below 1)
example {T : ℝ} (hT : 0 < T) : 0 < h T := h_pos hT
-- 6. F(T)/h(T) → 1/2
example : Tendsto (fun T => F T / h T) atTop (𝓝 (1 / 2)) := tendsto_F_div_h

-- Positive controls: the true statements, retyped, are accepted.
example : Tendsto (fun n : ℕ =>
      sInf {T : ℝ | n ≤ ∑ᶠ ρ ∈ {ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im ∧
        ρ.im ≤ T}, (analyticOrderAt riemannZeta ρ).toNat}
        * Real.log n / (2 * Real.pi * n)) atTop (𝓝 1) := nth_zero_asymptotic
example : (fun n : ℕ =>
      sInf {T : ℝ | n ≤ ∑ᶠ ρ ∈ {ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im ∧
        ρ.im ≤ T}, (analyticOrderAt riemannZeta ρ).toNat})
      ~[atTop] (fun n : ℕ => 2 * Real.pi * n / Real.log n) := nth_zero_isEquivalent
example {T : ℝ} (hT : 1 < T) : 0 < h T := h_pos hT
example : Tendsto (fun T => F T / h T) atTop (𝓝 1) := tendsto_F_div_h
