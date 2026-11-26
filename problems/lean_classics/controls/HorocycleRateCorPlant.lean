import LeanClassics.HorocycleRateCor
/-! Planted control for `LeanClassics.HorocycleRateCor` (run by `controls/plant_horocycle_rate_cor.sh`).
Errors must occur at exactly the planted lines listed in the script; the positive control after them must be
accepted. Each plant changes one thing the proof relies on. -/

open Real Set Filter MeasureTheory
open scoped ContDiff
open LeanClassics.HorocycleTotient LeanClassics.HorocycleUnfold LeanClassics.HorocycleRateCor

noncomputable section

-- P1: rate one power of X better than proved (X^(b-3+eps))
example {b : ℝ} (h : ZeroFreeRight b) (hb1 : b < 1) {ψ : ℝ → ℝ} (hs : ContDiff ℝ ∞ ψ) {a B : ℝ} (ha : 0 < a)
    (hB : 0 < B) (hb : ∀ v, ψ v ≠ 0 → a ≤ v ∧ v ≤ B) : ∃ c₁ c₀ : ℝ, ∀ ε > 0,
      (fun X : ℝ => (∫ x in (0:ℝ)..1, Eh ψ x (1 / X ^ 2)) - ψ (1 / X ^ 2) - c₁ - c₀ * X⁻¹)
        =O[atTop] fun X : ℝ => X ^ (b - 3 + ε) := horocycle_rate h hb1 hs ha hB hb

-- P2: support of ψ allowed to reach 0 (a = 0): g_ψ smoothness is what fails
example {ψ : ℝ → ℝ} (hs : ContDiff ℝ ∞ ψ) {B : ℝ} (hB : 0 < B) (hb : ∀ v, ψ v ≠ 0 → 0 ≤ v ∧ v ≤ B) :
    ContDiff ℝ ∞ (gW ψ) ∧ HasCompactSupport (gW ψ) := gW_smooth hs le_rfl hB hb

-- P3: only continuity of ψ assumed
example {ψ : ℝ → ℝ} (hs : Continuous ψ) {a B : ℝ} (ha : 0 < a) (hB : 0 < B)
    (hb : ∀ v, ψ v ≠ 0 → a ≤ v ∧ v ≤ B) :
    ContDiff ℝ ∞ (gW ψ) ∧ HasCompactSupport (gW ψ) := gW_smooth hs ha hB hb

-- positive control (must be accepted)
example {b : ℝ} (h : ZeroFreeRight b) (hb1 : b < 1) {ψ : ℝ → ℝ} (hs : ContDiff ℝ ∞ ψ) {a B : ℝ} (ha : 0 < a)
    (hB : 0 < B) (hb : ∀ v, ψ v ≠ 0 → a ≤ v ∧ v ≤ B) : ∃ c₁ c₀ : ℝ, ∀ ε > 0,
      (fun X : ℝ => (∫ x in (0:ℝ)..1, Eh ψ x (1 / X ^ 2)) - ψ (1 / X ^ 2) - c₁ - c₀ * X⁻¹)
        =O[atTop] fun X : ℝ => X ^ (b - 2 + ε) := horocycle_rate h hb1 hs ha hB hb
