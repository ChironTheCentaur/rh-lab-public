import LeanClassics.HorocycleTotient
/-! Planted control for `LeanClassics.HorocycleTotient` (run by `controls/plant_horocycle_totient.sh`).
Errors must occur at exactly the planted lines {16 20 26 31 36}; the positive controls after them must be
accepted. Each plant changes one thing the proof relies on. -/

open Complex Set Filter Asymptotics
open scoped ContDiff
open LeanClassics.HorocycleTotient

noncomputable section

variable {b : ℝ}

-- P1 (line 16): the conclusion moved left of b (b/2 instead of b)
example (hb0 : 0 ≤ b) (h : TotientRate b) : ZeroFreeRight (b / 2) :=
  zeroFreeRight_of_totientRate hb0 h

-- P2 (line 20): ζ(ρ − 1) ≠ 0 at ρ = −1, where ζ(−2) = 0 (the hypothesis 0 < Re ρ is what fails)
example : riemannZeta ((-1 : ℂ) - 1) ≠ 0 :=
  zeta_sub_one_ne_zero (by norm_num) (by norm_num)

-- P3 (line 26): the pole term with the wrong sign
example {W : ℝ → ℝ} (c : ℝ) (hW : TestWeight W)
    (hR : ∀ ε > 0, (fun X : ℝ => S W X - c * X ^ 2) =O[atTop] fun X : ℝ => X ^ (b + ε))
    (hb2 : b < 2) {s : ℂ} (hs : 2 < s.re) :
    g W c s = LSeries (fun n => (n.totient : ℂ)) s * mellin (Wc W) s + c / (s - 2) := g_eq c hW hR hb2 hs

-- P4 (line 31): a weight whose support may touch 0 (the `pos` field dropped)
example (W : ℝ → ℝ) (hs : ContDiff ℝ ∞ W) (hc : HasCompactSupport W) :
    ∃ a A : ℝ, 0 < a ∧ 0 < A ∧ ∀ x, W x ≠ 0 → a ≤ x ∧ x ≤ A :=
  TestWeight.exists_bounds ⟨hs, hc, by simp⟩

-- P5 (line 36): Landau's step at a zero with Re ρ = 1 (the strip condition Re ρ < 1 removed)
example (h : TotientRateSome b) {W : ℝ → ℝ} (hW : TestWeight W) {ρ : ℂ}
    (hz : riemannZeta ρ = 0) (hbρ : b < ρ.re) (hb0 : 0 ≤ b) : mellin (Wc W) ρ = 0 :=
  mellin_vanish h hW hz hbρ (by linarith) hb0

-- positive controls (must be accepted)
example (hb0 : 0 ≤ b) (h : TotientRate b) : ZeroFreeRight b := zeroFreeRight_of_totientRate hb0 h
example (hb0 : 0 ≤ b) (h : TotientRateSome b) : ZeroFreeRight b :=
  zeroFreeRight_of_totientRateSome hb0 h
example {ρ : ℂ} (h0 : 0 < ρ.re) (h1 : ρ.re < 1) : riemannZeta (ρ - 1) ≠ 0 := zeta_sub_one_ne_zero h0 h1
example (ρ : ℂ) : ∃ W : ℝ → ℝ, TestWeight W ∧ mellin (Wc W) ρ ≠ 0 := exists_testWeight_mellin_ne_zero ρ
