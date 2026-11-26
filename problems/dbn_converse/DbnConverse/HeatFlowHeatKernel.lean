import DbnConverse.DobnerConv
import DbnConverse.NewmanSmooth

/-!
# Heat-flow D4d-1: the heat-kernel representation of `H_t` for `t ≥ 0`

Polymath15 (arXiv:1904.12438v2, §4, debruijn.tex:485-497): for `t > 0`,

  `H_t(z) = ∫_ℝ H_0(z − 2i√t v) e^{−v²}/√π dv`,     and with `ξ_t(s) = 8 H_t(i(1 − 2s))`,
  `ξ_t(s) = ∫_ℝ ξ(s + √t v) e^{−v²}/√π dv`                (Polymath (htz)).

Proof as in Polymath: `e^{tu²} = π^{−1/2} ∫ e^{−v²} e^{2√t v u} dv` (Mathlib's `integral_cexp_quadratic`),
multiply by `Φ(u) e^{izu}`, integrate in `u`, and swap the integrals (Fubini; domination from
`master_bound` at time `2t` and `2√t |uv| ≤ 2tu² + v²/2`). The shift `−2i√t v` is imaginary in `z`, i.e. real
in `s = (1 + iz)/2`. This is the first input of HB's Lemma approx (arXiv:2610.12803, main.tex:239-260), whose
decomposition (Polymath (39)) evolves each Riemann-Siegel piece by this kernel. Mirror of
`Dobner.H_eq_gaussian_average` (`t < 0`, real shift in `z`). `t = 0` is included (trivially true).

No hypotheses.
-/

open Complex MeasureTheory Set Filter
open scoped Real

namespace DbnConverse.HeatFlow.HeatKernel

open DeBruijnNewman

/-- The Gaussian moment identity `∫ e^{−v²} e^{cv} dv = √π e^{c²/4}`. -/
lemma integral_gauss_exp (c : ℂ) :
    ∫ v : ℝ, cexp (-(v : ℂ) ^ 2) * cexp (c * v) = ((Real.sqrt π : ℝ) : ℂ) * cexp (c ^ 2 / 4) := by
  have hb : (-1 : ℂ).re < 0 := by simp
  have h := integral_cexp_quadratic hb c 0
  have e : ∀ v : ℝ, cexp (-(v : ℂ) ^ 2) * cexp (c * v) = cexp (-1 * (v : ℂ) ^ 2 + c * v + 0) := by
    intro v; rw [← Complex.exp_add]; congr 1; ring
  simp_rw [e, h]
  congr 1
  · rw [Real.sqrt_eq_rpow, ofReal_cpow Real.pi_pos.le]; norm_num
  · congr 1; ring

/-- The weight `e^{tu²}` (`t ≥ 0`) as a Gaussian average. -/
lemma exp_sq_eq_average {t : ℝ} (ht : 0 ≤ t) (u : ℝ) :
    ((Real.exp (t * u ^ 2) : ℝ) : ℂ) = ((Real.sqrt π : ℝ) : ℂ)⁻¹ *
      ∫ v : ℝ, cexp (-(v : ℂ) ^ 2) * cexp (((2 * Real.sqrt t * u : ℝ) : ℂ) * v) := by
  have hK : ((Real.sqrt π : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne'
  rw [integral_gauss_exp, ← mul_assoc, inv_mul_cancel₀ hK, one_mul, ofReal_exp]
  congr 1
  have hs : ((Real.sqrt t : ℝ) : ℂ) ^ 2 = (t : ℂ) := by rw [← ofReal_pow, Real.sq_sqrt ht]
  push_cast
  linear_combination (u : ℂ) ^ 2 * hs.symm

/-- The integrand on `ℝ × ℝ`. -/
noncomputable def kern (t : ℝ) (z : ℂ) (u v : ℝ) : ℂ :=
  (Φ u : ℂ) * cexp (I * z * u) * (cexp (-(v : ℂ) ^ 2) * cexp (((2 * Real.sqrt t * u : ℝ) : ℂ) * v))

lemma norm_kern_le {t : ℝ} (ht : 0 ≤ t) (z : ℂ) (u v : ℝ) :
    ‖kern t z u v‖ ≤ (480 * Real.exp ((2 * t + 2) ^ 2 / 64 + |z.im| ^ 2 / 4) * Real.exp (-1 * u ^ 2)) *
      Real.exp (-(1 / 2) * v ^ 2) := by
  have hn : ‖kern t z u v‖ =
      |Φ u| * (Real.exp (-(z.im * u)) * Real.exp (-v ^ 2 + 2 * Real.sqrt t * u * v)) := by
    simp only [kern, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp]
    rw [Real.exp_add]
    have r1 : (I * z * u).re = -(z.im * u) := by simp
    have r2 : (-(v : ℂ) ^ 2).re = -v ^ 2 := by simp [sq]
    have r3 : ((((2 * Real.sqrt t * u : ℝ) : ℂ) * v)).re = 2 * Real.sqrt t * u * v := by
      rw [← ofReal_mul, ofReal_re]
    rw [r1, r2, r3]; ring
  have hsq : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht
  have h1 : -(z.im * u) ≤ |z.im| * |u| := by
    calc -(z.im * u) ≤ |z.im * u| := neg_le_abs _
      _ = |z.im| * |u| := abs_mul _ _
  have h2 : -v ^ 2 + 2 * Real.sqrt t * u * v ≤ 2 * t * u ^ 2 + -(1 / 2) * v ^ 2 := by
    nlinarith [sq_nonneg (2 * Real.sqrt t * u - v)]
  have hm := master_bound (2 * t) |z.im| u
  rw [hn]
  calc |Φ u| * (Real.exp (-(z.im * u)) * Real.exp (-v ^ 2 + 2 * Real.sqrt t * u * v))
      ≤ |Φ u| * (Real.exp (|z.im| * |u|) * Real.exp (2 * t * u ^ 2 + -(1 / 2) * v ^ 2)) := by
        gcongr
    _ = (Real.exp (2 * t * u ^ 2) * Real.exp (|z.im| * |u|) * |Φ u|) * Real.exp (-(1 / 2) * v ^ 2) := by
        rw [Real.exp_add]; ring
    _ ≤ _ := by gcongr

lemma integrable_kern {t : ℝ} (ht : 0 ≤ t) (z : ℂ) :
    Integrable (Function.uncurry (kern t z)) (volume.prod volume) := by
  have h1 := integrable_gauss (480 * Real.exp ((2 * t + 2) ^ 2 / 64 + |z.im| ^ 2 / 4))
  have h2 : Integrable (fun v : ℝ => Real.exp (-(1 / 2) * v ^ 2)) :=
    integrable_exp_neg_mul_sq (by norm_num)
  refine (h1.mul_prod h2).mono' ?_ (Eventually.of_forall fun p => ?_)
  · have := continuous_Φ
    have hc : Continuous fun p : ℝ × ℝ => kern t z p.1 p.2 := by unfold kern; fun_prop
    exact hc.aestronglyMeasurable
  · exact norm_kern_le ht z p.1 p.2

/-- **Heat-kernel representation** (Polymath15 §4): for `t ≥ 0` and every `z ∈ ℂ`,
`H_t(z) = π^{−1/2} ∫ e^{−v²} H_0(z − 2i√t v) dv`. -/
theorem H_eq_heat_average {t : ℝ} (ht : 0 ≤ t) (z : ℂ) :
    H t z = ((Real.sqrt π : ℝ) : ℂ)⁻¹ *
      ∫ v : ℝ, cexp (-(v : ℂ) ^ 2) * H 0 (z - 2 * I * (Real.sqrt t : ℂ) * v) := by
  set K : ℂ := ((Real.sqrt π : ℝ) : ℂ)
  have hstep1 : 2 * H t z = K⁻¹ * ∫ u : ℝ, ∫ v : ℝ, kern t z u v := by
    rw [← Newman.integral_line_eq_two_H t z, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun u => ?_)
    show ((Real.exp (t * u ^ 2) * Φ u : ℝ) : ℂ) * cexp (I * z * u) = K⁻¹ * ∫ v : ℝ, kern t z u v
    have hc : ((Real.exp (t * u ^ 2) * Φ u : ℝ) : ℂ) * cexp (I * z * u) =
        ((Φ u : ℂ) * cexp (I * z * u)) * ((Real.exp (t * u ^ 2) : ℝ) : ℂ) := by rw [ofReal_mul]; ring
    rw [hc, exp_sq_eq_average ht u, ← integral_const_mul, ← integral_const_mul, ← integral_const_mul]
    congr 1; funext v; simp only [kern]; ring
  have hstep2 : ∫ u : ℝ, ∫ v : ℝ, kern t z u v =
      ∫ v : ℝ, cexp (-(v : ℂ) ^ 2) * (2 * H 0 (z - 2 * I * (Real.sqrt t : ℂ) * v)) := by
    rw [integral_integral_swap (integrable_kern ht z)]
    congr 1; funext v
    rw [← DeBruijnNewman.integral_line_eq_two_H, ← integral_const_mul]
    congr 1; funext u
    simp only [kern]
    have e : cexp (I * z * u) * cexp (((2 * Real.sqrt t * u : ℝ) : ℂ) * v) =
        cexp (I * (z - 2 * I * (Real.sqrt t : ℂ) * v) * u) := by
      rw [← Complex.exp_add]; congr 1; push_cast; linear_combination (2 * Real.sqrt t * u * v : ℂ) * I_sq
    rw [← e]; ring
  have e2 : ∫ v : ℝ, cexp (-(v : ℂ) ^ 2) * (2 * H 0 (z - 2 * I * (Real.sqrt t : ℂ) * v)) =
      2 * ∫ v : ℝ, cexp (-(v : ℂ) ^ 2) * H 0 (z - 2 * I * (Real.sqrt t : ℂ) * v) := by
    rw [← integral_const_mul]; congr 1; funext v; ring
  rw [hstep2, e2] at hstep1
  linear_combination hstep1 / 2

/-- **Polymath (htz)**, `ξ` form: for `t ≥ 0`, `ξ_t(s) = π^{−1/2} ∫ e^{−v²} ξ(s + √t v) dv`. -/
theorem xiT_eq_heat_average {t : ℝ} (ht : 0 ≤ t) (s : ℂ) :
    Dobner.xiT t s = ((Real.sqrt π : ℝ) : ℂ)⁻¹ *
      ∫ v : ℝ, cexp (-(v : ℂ) ^ 2) * xi (s + (Real.sqrt t : ℂ) * v) := by
  rw [Dobner.xiT, H_eq_heat_average ht]
  have hx : ∀ v : ℝ, cexp (-(v : ℂ) ^ 2) * H 0 (I * (1 - 2 * s) - 2 * I * (Real.sqrt t : ℂ) * v) =
      cexp (-(v : ℂ) ^ 2) * xi (s + (Real.sqrt t : ℂ) * v) / 8 := by
    intro v
    have e1 : (1 + I * (I * (1 - 2 * s) - 2 * I * (Real.sqrt t : ℂ) * v)) / 2 =
        s + (Real.sqrt t : ℂ) * v := by
      linear_combination ((1 - 2 * s) / 2 - (Real.sqrt t : ℂ) * v) * I_sq
    rw [H_zero_eq, e1]; ring
  simp_rw [hx]
  rw [integral_div]; ring

end DbnConverse.HeatFlow.HeatKernel
