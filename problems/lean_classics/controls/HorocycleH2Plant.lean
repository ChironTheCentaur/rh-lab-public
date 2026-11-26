import LeanClassics.HorocycleH2
/-! Planted control for `LeanClassics.HorocycleH2` (run by `controls/plant_horocycle_h2.sh`).
Errors must occur at exactly the planted lines listed in the script; the positive controls after them must be
accepted. Each plant changes one thing the proof relies on. -/

open Set Filter Asymptotics MeasureTheory
open LeanClassics.HorocycleTotient

noncomputable section

variable {b : ℝ}

-- P1: the rate moved left of b (b/2 instead of b)
example (h : ZeroFreeRight b) : TotientRateSome (b / 2) :=
  totientRateSome_of_zeroFreeRight h

-- P2: trapezoid remainder constant 1/16 instead of 1/8
example {f f' f'' : ℝ → ℝ} (hf : ∀ t, 1 ≤ t → HasDerivAt f (f' t) t)
    (hf' : ∀ t, 1 ≤ t → HasDerivAt f' (f'' t) t)
    (hc' : ContinuousOn f' (Ici 1)) (hc : ContinuousOn f'' (Ici 1)) (N : ℕ) :
    |∑ m ∈ Finset.range (N + 1), f (m + 1) - f 1 / 2 - f (N + 1) / 2 - ∫ t in (1:ℝ)..N + 1, f t| ≤
      (1 / 16) * ∫ t in (1:ℝ)..N + 1, |f'' t| := trapezoid_sum hf hf' hc' hc N

-- P3: the smoothed Möbius bound at exponent r/2 instead of r
example {V : ℝ → ℝ} (hV : TestWeight V) {C r : ℝ} (hr : 0 ≤ r)
    (hM : ∀ t, 1 ≤ t → |Mert t| ≤ C * t ^ r) : ∃ K, ∀ Y, 0 < Y → |AV V Y| ≤ K * Y ^ (r / 2) :=
  AV_bound hV hr hM

-- P4: the derivative rule with the wrong sign
example {V : ℝ → ℝ} (hV : TestWeight V) {X t : ℝ} (hX : 0 < X) (ht : 0 < t) :
    HasDerivAt (fun t => AV V (X / t)) (-(1 / t) * AV (V1 V) (X / t)) t := hasDerivAt_AV hV hX ht

-- P5: the assembly at r = 2 (the hypothesis r ≤ 1 is what fails)
example {W : ℝ → ℝ} (hW : TestWeight W) {a A : ℝ} (ha : 0 < a) (hA : 0 < A)
    (hb : ∀ x, W x ≠ 0 → a ≤ x ∧ x ≤ A) {C : ℝ} (hM : ∀ t, 1 ≤ t → |Mert t| ≤ C * t ^ (2:ℝ)) :
    (fun X => S W X - (∫ s in (0:ℝ)..A, hfun W s) * X ^ 2) =O[atTop] fun X => X ^ (2:ℝ) :=
  S_sub_isBigO hW ha hA hb (by norm_num) (by norm_num) hM

-- positive controls (must be accepted)
example (hb0 : 0 ≤ b) : ZeroFreeRight b ↔ TotientRateSome b := zeroFreeRight_iff_totientRateSome hb0
example (h : ZeroFreeRight b) : TotientRateSome b := totientRateSome_of_zeroFreeRight h
example {V : ℝ → ℝ} (hV : TestWeight V) {C r : ℝ} (hr : 0 ≤ r)
    (hM : ∀ t, 1 ≤ t → |Mert t| ≤ C * t ^ r) : ∃ K, ∀ Y, 0 < Y → |AV V Y| ≤ K * Y ^ r := AV_bound hV hr hM
example {V : ℝ → ℝ} (hV : TestWeight V) {X t : ℝ} (hX : 0 < X) (ht : 0 < t) :
    HasDerivAt (fun t => AV V (X / t)) ((1 / t) * AV (V1 V) (X / t)) t := hasDerivAt_AV hV hX ht
