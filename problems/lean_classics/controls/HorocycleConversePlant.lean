import LeanClassics.HorocycleConverse
/-! Planted control for `LeanClassics.HorocycleConverse` (run by `controls/plant_horocycle_converse.sh`).
Errors must occur at exactly the planted lines listed in the script; the positive control after them must be
accepted. Each plant changes one thing the proof relies on. -/

open Complex Real Set Filter MeasureTheory
open LeanClassics.HorocycleTotient LeanClassics.HorocycleRate

noncomputable section

-- P1: the hypothesis 0 ≤ b dropped
example {b : ℝ} (h : PhiRate b) : ZeroFreeRight b := zeroFreeRight_of_phiRate (by assumption) h

-- P2: dilation factor 1 − 2^{−ρ} instead of 1 − 2^{ρ−1}
example {W : ℝ → ℝ} (hW : TestWeight W) (ρ : ℂ) :
    mellin (Wc (dil W)) ρ = mellin (Wc W) ρ * (1 - (1 / 2 : ℂ) ^ ρ) := mellin_dil hW ρ

-- P3: the factor at Re ρ = 1 allowed
example {ρ : ℂ} (hρ1 : ρ.re ≤ 1) : 1 - (1 / 2 : ℂ) ^ (1 - ρ) ≠ 0 := one_sub_half_cpow_ne_zero hρ1

-- P4: dilation subtracted with the wrong sign
example {W : ℝ → ℝ} (hW : TestWeight W) {X : ℝ} (hX : 0 < X) :
    S (dil W) X = S W X + (1 / 2) * S W (2 * X) := S_dil hW hX

-- positive control (must be accepted)
example {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b < 1) : ZeroFreeRight b ↔ PhiRate b := zeroFreeRight_iff_phiRate hb0 hb1
