/-
The gamma/pole factor `G(s) = 1/(s-1) - (1/2) log π + (1/2) ψ(s/2 + 1)` (so that `ζ'/ζ = L - G`,
`SpeiserLean.logDeriv_riemannZeta_eq`), approximated by elementary functions of `σ = Re s`, `t = Im s`.

With `w = s/2 + 1` and the shift `M = 50`:
  ψ(w) = ψ(w + M) - Σ_{k<M} (w + k)⁻¹                     (Arda `digamma_eq_shift_sub`)
  ‖ψ(w + M) - log (w + M)‖ ≤ 1/(Re w + M - 1)             (Arda `norm_digamma_sub_log_le`)
so `Re G` is within `ε(σ) = 1/(2 (σ/2 + M))` of `Aval σ t`, and `Im G ≥ Bval σ t - ε(σ)` for `t ≥ 0`,
using `arg z = arcsin (Im z/‖z‖) ≥ Im z/‖z‖` and `‖z‖ ≤ A + b²/(2A)` for `z = A + i b`, `A > 0`.
-/
import Mathlib
import SpeiserLean.GammaFactor

open Complex

namespace Speiser

/-- `G(s)`, the term with `ζ'/ζ = ξ'/ξ - G`. -/
noncomputable def Gf (s : ℂ) : ℂ :=
  1 / (s - 1) - (1 / 2 : ℂ) * (Real.log Real.pi : ℂ) + (1 / 2 : ℂ) * digamma (s / 2 + 1)

/-- The digamma shift. -/
def Msh : ℕ := 50

/-- The error term `ε(σ) = 1/(2 (σ/2 + M))`. -/
noncomputable def epsG (σ : ℝ) : ℝ := 1 / (2 * (σ / 2 + Msh))

/-- Elementary approximation of `Re G(σ + i t)`. -/
noncomputable def Aval (σ t : ℝ) : ℝ :=
  (σ - 1) / ((σ - 1) ^ 2 + t ^ 2) - 1 / 2 * Real.log Real.pi +
    1 / 2 * (1 / 2 * Real.log ((σ / 2 + 1 + Msh) ^ 2 + (t / 2) ^ 2) -
      ∑ k ∈ Finset.range Msh, (σ / 2 + 1 + k) / ((σ / 2 + 1 + k) ^ 2 + (t / 2) ^ 2))

/-- Elementary lower approximation of `Im G(σ + i t)`, `t ≥ 0`. -/
noncomputable def Bval (σ t : ℝ) : ℝ :=
  -t / ((σ - 1) ^ 2 + t ^ 2) +
    1 / 2 * ((t / 2) / ((σ / 2 + 1 + Msh) + (t / 2) ^ 2 / (2 * (σ / 2 + 1 + Msh))) +
      ∑ k ∈ Finset.range Msh, (t / 2) / ((σ / 2 + 1 + k) ^ 2 + (t / 2) ^ 2))

theorem im_inv_add_nat (w : ℂ) (k : ℕ) :
    ((w + k)⁻¹).im = -w.im / ((w.re + k) ^ 2 + w.im ^ 2) := by
  rw [inv_im, normSq_apply]
  simp
  ring_nf

/-- The shifted digamma error `D = ψ(w+M) - log(w+M)`, written so that `ψ(w)` is exact. -/
theorem digamma_eq_log_add (w : ℂ) (hw : 0 < w.re) :
    digamma w = Complex.log (w + Msh) + (digamma (w + Msh) - Complex.log (w + Msh)) -
      ∑ k ∈ Finset.range Msh, (w + k)⁻¹ := by
  rw [ZeroFreeBridge.digamma_eq_shift_sub hw Msh]; ring

theorem norm_shift_err_le (w : ℂ) (hw : 0 < w.re) :
    ‖digamma (w + Msh) - Complex.log (w + Msh)‖ ≤ 1 / (w.re + Msh - 1) := by
  have hre : (w + (Msh : ℂ)).re = w.re + Msh := by simp
  have := ZeroFreeBridge.norm_digamma_sub_log_le (s := w + Msh)
    (by rw [hre]; simp [Msh]; linarith)
  rwa [hre] at this

theorem re_one_div_sub_one (s : ℂ) :
    (1 / (s - 1)).re = (s.re - 1) / ((s.re - 1) ^ 2 + s.im ^ 2) := by
  rw [one_div, inv_re, normSq_apply]; simp; ring_nf

theorem im_one_div_sub_one (s : ℂ) :
    (1 / (s - 1)).im = -s.im / ((s.re - 1) ^ 2 + s.im ^ 2) := by
  rw [one_div, inv_im, normSq_apply]; simp; ring_nf

/-- **Re G within `ε` of `Aval`.** -/
theorem abs_re_Gf_sub_Aval_le (s : ℂ) (hσ : 0 ≤ s.re) :
    |(Gf s).re - Aval s.re s.im| ≤ epsG s.re := by
  set w := s / 2 + 1 with hw
  have hwre : w.re = s.re / 2 + 1 := by simp [hw]
  have hwim : w.im = s.im / 2 := by simp [hw]
  have hw0 : 0 < w.re := by rw [hwre]; linarith
  have hD := norm_shift_err_le w hw0
  set D := digamma (w + Msh) - Complex.log (w + Msh)
  have hDre : |D.re| ≤ 1 / (w.re + Msh - 1) := le_trans (Complex.abs_re_le_norm D) hD
  have hlog : (Complex.log (w + Msh)).re =
      1 / 2 * Real.log ((s.re / 2 + 1 + Msh) ^ 2 + (s.im / 2) ^ 2) := by
    rw [Complex.log_re, Complex.norm_eq_sqrt_sq_add_sq, Real.log_sqrt (by positivity)]
    simp [hwre, hwim]
    ring
  have hsum : (∑ k ∈ Finset.range Msh, (w + k)⁻¹).re =
      ∑ k ∈ Finset.range Msh, (s.re / 2 + 1 + k) / ((s.re / 2 + 1 + k) ^ 2 + (s.im / 2) ^ 2) := by
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [SpeiserLean.re_inv_add_nat, hwre, hwim]
  have hG : (Gf s).re = (1 / (s - 1)).re - 1 / 2 * Real.log Real.pi +
      1 / 2 * ((Complex.log (w + Msh)).re + D.re - (∑ k ∈ Finset.range Msh, (w + k)⁻¹).re) := by
    simp only [Gf]
    rw [← hw, digamma_eq_log_add w hw0]
    simp [Complex.add_re, Complex.sub_re, Complex.mul_re, D]
  rw [hG, hlog, hsum, re_one_div_sub_one, Aval]
  have he : 1 / (w.re + Msh - 1) = 2 * epsG s.re := by
    rw [hwre, epsG]; field_simp; ring
  rw [he] at hDre
  have : (s.re - 1) / ((s.re - 1) ^ 2 + s.im ^ 2) - 1 / 2 * Real.log Real.pi +
      1 / 2 * (1 / 2 * Real.log ((s.re / 2 + 1 + Msh) ^ 2 + (s.im / 2) ^ 2) + D.re -
        ∑ k ∈ Finset.range Msh, (s.re / 2 + 1 + k) / ((s.re / 2 + 1 + k) ^ 2 + (s.im / 2) ^ 2)) -
      ((s.re - 1) / ((s.re - 1) ^ 2 + s.im ^ 2) - 1 / 2 * Real.log Real.pi +
        1 / 2 * (1 / 2 * Real.log ((s.re / 2 + 1 + Msh) ^ 2 + (s.im / 2) ^ 2) -
          ∑ k ∈ Finset.range Msh, (s.re / 2 + 1 + k) / ((s.re / 2 + 1 + k) ^ 2 + (s.im / 2) ^ 2)))
      = D.re / 2 := by ring
  rw [this, abs_div, abs_two]
  linarith

/-- `arg z ≥ b/(A + b²/(2A))` for `z = A + i b`, `A > 0`, `b ≥ 0`. -/
theorem arg_ge (z : ℂ) (hA : 0 < z.re) (hb : 0 ≤ z.im) :
    z.im / (z.re + z.im ^ 2 / (2 * z.re)) ≤ Complex.arg z := by
  rw [Complex.arg_of_re_nonneg hA.le]
  have hn : 0 < ‖z‖ := by
    rw [norm_pos_iff]; intro h; rw [h] at hA; simp at hA
  have hnorm : ‖z‖ ≤ z.re + z.im ^ 2 / (2 * z.re) := by
    rw [Complex.norm_eq_sqrt_sq_add_sq]
    apply Real.sqrt_le_iff.mpr
    constructor
    · positivity
    · have : 0 ≤ (z.im ^ 2 / (2 * z.re)) ^ 2 := sq_nonneg _
      have e : (z.re + z.im ^ 2 / (2 * z.re)) ^ 2 =
          z.re ^ 2 + z.im ^ 2 + (z.im ^ 2 / (2 * z.re)) ^ 2 := by
        field_simp; ring
      rw [e]; linarith
  have hu : z.im / (z.re + z.im ^ 2 / (2 * z.re)) ≤ z.im / ‖z‖ :=
    div_le_div_of_nonneg_left hb hn hnorm
  have hu1 : z.im / ‖z‖ ≤ 1 := by
    rw [div_le_one hn]; exact Complex.im_le_norm z
  have hu0 : 0 ≤ z.im / ‖z‖ := div_nonneg hb hn.le
  refine le_trans hu ?_
  -- `u ≤ arcsin u` on `[0, 1]`, from `sin v ≤ v`
  set u := z.im / ‖z‖
  have hv := Real.sin_arcsin (by linarith : -1 ≤ u) hu1
  have hv0 : 0 ≤ Real.arcsin u := Real.arcsin_nonneg.mpr hu0
  have := Real.sin_le hv0
  rw [hv] at this
  exact this

/-- **Im G is at least `Bval - ε`** for `t ≥ 0`. -/
theorem Bval_sub_le_im_Gf (s : ℂ) (hσ : 0 ≤ s.re) (ht : 0 ≤ s.im) :
    Bval s.re s.im - epsG s.re ≤ (Gf s).im := by
  set w := s / 2 + 1 with hw
  have hwre : w.re = s.re / 2 + 1 := by simp [hw]
  have hwim : w.im = s.im / 2 := by simp [hw]
  have hw0 : 0 < w.re := by rw [hwre]; linarith
  have hD := norm_shift_err_le w hw0
  set D := digamma (w + Msh) - Complex.log (w + Msh)
  have hDim : |D.im| ≤ 1 / (w.re + Msh - 1) := le_trans (Complex.abs_im_le_norm D) hD
  have hzre : (w + Msh).re = s.re / 2 + 1 + Msh := by simp [hwre]
  have hzim : (w + Msh).im = s.im / 2 := by simp [hwim]
  have harg := arg_ge (w + Msh) (by rw [hzre]; positivity) (by rw [hzim]; linarith)
  rw [hzre, hzim] at harg
  have hlog : (Complex.log (w + Msh)).im = Complex.arg (w + Msh) := Complex.log_im _
  have hsum : (∑ k ∈ Finset.range Msh, (w + k)⁻¹).im =
      -∑ k ∈ Finset.range Msh, (s.im / 2) / ((s.re / 2 + 1 + k) ^ 2 + (s.im / 2) ^ 2) := by
    rw [Complex.im_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [im_inv_add_nat, hwre, hwim]
    ring_nf
  have hG : (Gf s).im = (1 / (s - 1)).im +
      1 / 2 * ((Complex.log (w + Msh)).im + D.im - (∑ k ∈ Finset.range Msh, (w + k)⁻¹).im) := by
    simp only [Gf]
    rw [← hw, digamma_eq_log_add w hw0]
    simp [Complex.add_im, Complex.sub_im, Complex.mul_im, D]
  rw [hG, hlog, hsum, im_one_div_sub_one, Bval]
  have he : 1 / (w.re + Msh - 1) = 2 * epsG s.re := by
    rw [hwre, epsG]; field_simp; ring
  rw [he] at hDim
  have := (abs_le.mp hDim).1
  linarith

end Speiser
