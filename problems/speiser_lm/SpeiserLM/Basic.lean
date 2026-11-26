/-
**The reflected Levinson–Montgomery function** (piece 1 of `problems/speiser/LM_PLAN.md`).

With zeta23's `L2 = −½ χ′/χ` (`χ = Γℝ(1−s)/Γℝ(s)`, so `ζ(s) = χ(s) ζ(1−s)`) put

* `Ψ(s) = ζ′(s) + 2 L₂(s) ζ(s)`  (zeta23's `hardyW` with `L₂` doubled), analytic off the real axis;
* `F(s) = ζ′/ζ(s) + 2 L₂(s)`, so `Ψ = ζ F` where `ζ ≠ 0`.

Differentiating the functional equation gives `Ψ(s) = −χ(s) ζ′(1 − s)` off the real axis
(`Psi_eq_neg_chiFE_mul`), so **`Ψ(s) = 0` iff `ζ′(1 − s) = 0`**: under Speiser's condition `Ψ` has no zero
with `1/2 < Re s < 1` (`Psi_ne_zero_of_speiser`). With `ξ′/ξ = Lfn + ζ′/ζ` (zeta23 `logDeriv_xi_eq`) one also
has `F(s) = ξ′/ξ(s) + Γℝ′/Γℝ(1 − s) − 1/s − 1/(s − 1)` (`F_eq_logDeriv_xi`), which is how its real part
is controlled in `SpeiserLM.RealPart`.

The definitions `SpeiserCondition` and `ClearHeight` are copied verbatim from
`problems/speiser/Speiser/Converse.lean`.
-/
import Zeta23

open Complex Set Filter Topology
open scoped ComplexConjugate

noncomputable section

namespace SpeiserLM

open Zeta23.XiPrime Zeta23.XiPrime.Hardy Zeta23.XiPrime.ZeroCount

/-- **Speiser's condition**: `ζ'` has no zero in `0 < Re s < 1/2`. -/
def SpeiserCondition : Prop :=
  ∀ s : ℂ, 0 < s.re → s.re < 1 / 2 → deriv riemannZeta s ≠ 0

/-- `T` is a **clear height**: the horizontal line `Im s = T` meets the disc
`|s - (1/2 + i Im ρ)| < |Re ρ - 1/2|` of no zero `ρ` of `ζ` in the critical strip. -/
def ClearHeight (T : ℝ) : Prop :=
  ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → (ρ.re - 1 / 2) ^ 2 ≤ (T - ρ.im) ^ 2

/-- `Ψ = ζ′ + 2 L₂ ζ`. -/
def Psi (s : ℂ) : ℂ := deriv riemannZeta s + 2 * L2 s * riemannZeta s

/-- `F = ζ′/ζ + 2 L₂` (`= Ψ/ζ` where `ζ ≠ 0`). -/
def F (s : ℂ) : ℂ := logDeriv riemannZeta s + 2 * L2 s

theorem Psi_analyticAt {s : ℂ} (hs : s.im ≠ 0) : AnalyticAt ℂ Psi s := by
  have e : Psi = fun z => deriv riemannZeta z + 2 * L2 z * riemannZeta z := funext fun z => rfl
  rw [e]
  exact (analyticAt_deriv_riemannZeta (ne_one_of_im_ne_zero hs)).add
    ((analyticAt_const.mul (L2_analyticAt hs)).mul (Hardy.analyticAt_riemannZeta (ne_one_of_im_ne_zero hs)))

theorem F_analyticAt {s : ℂ} (hs : s.im ≠ 0) (hζ : riemannZeta s ≠ 0) : AnalyticAt ℂ F s := by
  have e : F = fun z => logDeriv riemannZeta z + 2 * L2 z := rfl
  rw [e]
  exact (logDeriv_zeta_analyticAt (ne_one_of_im_ne_zero hs) hζ).add
    (analyticAt_const.mul (L2_analyticAt hs))

theorem Psi_eq_zeta_mul_F {s : ℂ} (hζ : riemannZeta s ≠ 0) : Psi s = riemannZeta s * F s := by
  rw [Psi, F, logDeriv_apply]; field_simp

/-- **`Ψ(s) = −χ(s) ζ′(1 − s)`** off the real axis. -/
theorem Psi_eq_neg_chiFE_mul {s : ℂ} (hs : s.im ≠ 0) :
    Psi s = -chiFE s * deriv riemannZeta (1 - s) := by
  rw [Psi, deriv_riemannZeta_eq hs, deriv_chiFE hs, zeta_eq_chiFE_mul hs]
  ring

theorem Psi_eq_zero_iff {s : ℂ} (hs : s.im ≠ 0) : Psi s = 0 ↔ deriv riemannZeta (1 - s) = 0 := by
  rw [Psi_eq_neg_chiFE_mul hs, mul_eq_zero, neg_eq_zero]
  simp [chiFE_ne_zero hs]

/-- Under Speiser's condition `Ψ` has no zero in `1/2 < Re s < 1`. -/
theorem Psi_ne_zero_of_speiser (hS : SpeiserCondition) {s : ℂ} (hs : s.im ≠ 0) (h1 : 1 / 2 < s.re)
    (h2 : s.re < 1) : Psi s ≠ 0 := by
  rw [Ne, Psi_eq_zero_iff hs]
  exact hS (1 - s) (by simp; linarith) (by simp; linarith)

/-- Near a non-real point where `ζ ≠ 0` and `F ≠ 0`: `Ψ′/Ψ = ζ′/ζ + F′/F`. -/
theorem logDeriv_Psi_eq {s : ℂ} (hs : s.im ≠ 0) (hζ : riemannZeta s ≠ 0) (hF : F s ≠ 0) :
    logDeriv Psi s = logDeriv riemannZeta s + logDeriv F s := by
  have hs1 := ne_one_of_im_ne_zero hs
  have hcont : ContinuousAt riemannZeta s := (differentiableAt_riemannZeta hs1).continuousAt
  have hev : Psi =ᶠ[𝓝 s] fun z => riemannZeta z * F z := by
    filter_upwards [hcont.eventually_ne hζ] with z hz
    exact Psi_eq_zeta_mul_F hz
  have h1 : logDeriv Psi s = logDeriv (fun z => riemannZeta z * F z) s := by
    rw [logDeriv_apply, logDeriv_apply, hev.deriv_eq, hev.eq_of_nhds]
  rw [h1]
  exact logDeriv_mul s hζ hF (differentiableAt_riemannZeta hs1) (F_analyticAt hs hζ).differentiableAt

/-- **`F(s) = ξ′/ξ(s) + Γℝ′/Γℝ(1 − s) − 1/s − 1/(s − 1)`** for `Re s > 0`, `s` off the real axis, `ζ(s) ≠ 0`. -/
theorem F_eq_logDeriv_xi {s : ℂ} (hs : s.im ≠ 0) (hre : 0 < s.re) (hζ : riemannZeta s ≠ 0) :
    F s = logDeriv xi s + logDeriv Gammaℝ (1 - s) - 1 / s - 1 / (s - 1) := by
  rw [F, Zeta23.XiPrime.logDeriv_xi_eq hre (ne_one_of_im_ne_zero hs) hζ, L2_eq hs, Zeta23.XiPrime.Lfn]
  ring

end SpeiserLM
