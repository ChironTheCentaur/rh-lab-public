import LeanClassics.HorocycleRate
/-! Planted control for `LeanClassics.HorocycleRate` (run by `controls/plant_horocycle_rate.sh`).
Errors must occur at exactly the planted lines listed in the script; the positive controls after them must be
accepted. Each plant changes one thing the proof relies on. -/

open Real Set Filter MeasureTheory
open scoped ContDiff
open LeanClassics.HorocycleTotient LeanClassics.HorocycleRate

noncomputable section

-- P1: Möbius weight μ(d) instead of μ(d)/d
example {g : ℝ → ℝ} {A : ℝ} (hA0 : 0 ≤ A) (hA : ∀ x, A < x → g x = 0) {X : ℝ} (hX : 0 < X) {N : ℕ}
    (hN : A * X < N) : T g X = ∑ d ∈ Finset.range N, muR d * (G g (X / d) - g 0) := T_eq_sum_G hA0 hA hX hN

-- P2: trapezoid endpoint correction with the wrong sign
example {h : ℝ → ℝ} {A : ℝ} (hs : ContDiff ℝ ∞ h) (hA0 : 0 < A) (hA : ∀ x, A < x → h x = 0) {Y : ℝ}
    (hY : 0 < Y) : |G h Y + h 0 / 2 - Y * ∫ x in (0:ℝ)..A, h x| ≤
      (1 / 8) * (∫ x in (0:ℝ)..A, |deriv (deriv h) x|) / Y := G_trap hs hA0 hA hY

-- P3: Dirichlet tail at s = r (no room)
example {C r : ℝ} (hr : 0 < r) (hM : ∀ t, 1 ≤ t → |Mert t| ≤ C * t ^ r) :
    ∃ K : ℝ, ∀ x, 1 ≤ x → |∑ k ∈ Finset.Icc 0 ⌊x⌋₊, (k : ℝ) ^ (-r) * muR k - Ldir r| ≤ K * x ^ (r - r) :=
  dirichlet_tail le_rfl hr hM

-- P4: the rate claimed one power better than proved
example {b : ℝ} (h : ZeroFreeRight b) (hb1 : b < 1) : ∀ g : ℝ → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g →
    ∃ c₁ c₀ : ℝ, ∀ ε > 0, (fun X => T g X - c₁ * X - c₀) =O[atTop] fun X : ℝ => X ^ (b - 2 + ε) :=
  phiRate_of_zeroFreeRight h hb1

-- P5: the hypothesis b < 1 dropped
example {b : ℝ} (h : ZeroFreeRight b) : PhiRate b := phiRate_of_zeroFreeRight h (by assumption)

-- positive controls (must be accepted)
example {b : ℝ} (h : ZeroFreeRight b) (hb1 : b < 1) : PhiRate b := phiRate_of_zeroFreeRight h hb1
example {g : ℝ → ℝ} {A : ℝ} (hA0 : 0 ≤ A) (hA : ∀ x, A < x → g x = 0) {X : ℝ} (hX : 0 < X) {N : ℕ}
    (hN : A * X < N) : T g X = ∑ d ∈ Finset.range N, muR d / d * (G g (X / d) - g 0) := T_eq_sum_G hA0 hA hX hN
