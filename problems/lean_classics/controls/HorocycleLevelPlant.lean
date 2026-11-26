import LeanClassics.HorocycleLevel
/-! Planted control for `LeanClassics.HorocycleLevel` and `LeanClassics.HorocycleSep` (run by
`controls/plant_horocycle_level.sh`). Errors must occur at exactly the planted lines listed in the script; the
positive control after them must be accepted. Each plant changes one thing the proof relies on. -/

open Complex Real Set Filter MeasureTheory
open LeanClassics.HorocycleTotient LeanClassics.HorocycleLevel LeanClassics.HorocycleSep
open LeanClassics.HorocycleUnfold (gW)
open scoped ContDiff

noncomputable section

-- P1: the hypothesis 0 ≤ b dropped
example {b : ℝ} (h : HoroRate b) : ZeroFreeRight b := zeroFreeRight_of_horoRate (by assumption) h

-- P2: Beta factor B(q, 1) instead of B(q, 1/2)
example {κ : ℝ → ℝ} {α β : ℝ} (hκ : Continuous κ) (hα : 0 < α) (hb : ∀ x, κ x ≠ 0 → α ≤ x ∧ x ≤ β)
    {q : ℂ} (hq : 0 < q.re) :
    mellin (fun v => (Gr κ v : ℂ)) q = betaIntegral q 1 * mellin (fun m => (κ m : ℂ)) (q + 1 / 2) :=
  mellin_Gr hκ hα hb hq

-- P3: wedge factor (4^p + 1)/p
example {H : ℝ → ℝ} {β : ℝ} (hH : Continuous H) (hβ : 0 < β) (hHb : ∀ v, β < v → H v = 0) {p : ℂ}
    (hp : -1 < p.re) (hp0 : p ≠ 0) :
    mellin (fun w => ((∫ v in w / 4..w, H v : ℝ) : ℂ)) p =
      (((4:ℂ) ^ p + 1) / p) * mellin (fun v => (H v : ℂ)) (p + 1) := mellin_wedge hH hβ hHb hp hp0

-- P4: integration by parts with the wrong sign
example {κ : ℝ → ℝ} (hκ : ContDiff ℝ ∞ κ) {α β : ℝ} (hα : 0 < α) (hb : ∀ x, κ x ≠ 0 → α ≤ x ∧ x ≤ β) (s : ℂ) :
    mellin (fun t => ((deriv κ t : ℝ) : ℂ)) s = (s - 1) * mellin (fun t => (κ t : ℂ)) (s - 1) :=
  mellin_deriv hκ hα hb s

-- P5: the substitution u² = w without its factor 1/2
example (κ : ℝ → ℝ) (ρ : ℂ) : mellin (LeanClassics.HorocycleLevel.Wc (Wd (gW (fun t => κ (1 / t))))) ρ =
    mellin (fun w => ((G κ w - G κ (w / 4) : ℝ) : ℂ)) ((ρ - 1) / 2) := mellin_Wd_gW κ ρ

-- positive control (must be accepted)
example {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b < 1) : ZeroFreeRight b ↔ HoroRate b := zeroFreeRight_iff_horoRate hb0 hb1
