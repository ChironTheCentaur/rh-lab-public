import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import Mathlib.NumberTheory.ModularForms.JacobiTheta.TwoVariable

/-!
# H-23 rung 5a: the one-dimensional theta series with a complex linear term

Rung 5 (Hecke's continuation for infinity type `|ℓ| ≥ 2`, plan in `SCOPE_RUNG5.md`) avoids Hermite kernels and
two-dimensional Poisson summation, neither of which Mathlib has. On OpenAI's period grid a lattice point is
`z = N (α + i √3 β)` with `α = m + xShift`, `β = n + yShift`, and

  `e^{-π x |z|² - π x z t} = e^{-π u α² + c₁ α} · e^{-π v β² + c₂ β}`,  `u = N² x`, `v = 3 N² x`,
  `c₁ = -π N x t`, `c₂ = -π i √3 N x t`,

so the generating function `∑_z e^{-π x |z|² - π x z t}` of the harmonic theta series `∑_z z^ℓ e^{-π x |z|²}` is a
finite sum of products of the one-dimensional series `∑_n e^{-π u (n+a)² + c (n+a)}` with COMPLEX `c`. This file
proves the transformation law of that series, from Mathlib's `Complex.tsum_exp_neg_quadratic`:

  `∑_n e^{-π u (n+a)² + c (n+a)} = u^{-1/2} e^{c²/(4πu)} ∑_n e^{-π n²/u + 2π i n a - i c n / u}`.

In use the two Gaussian factors cancel (`c₁²/u + c₂²/v = 0`), which is rung 5c's job.

* `cthetaTerm`, `cthetaDualTerm`: the summands;
* `summable_cthetaTerm`, `summable_cthetaDualTerm`: both series converge absolutely, for every complex `c`;
* `ctheta_feq`: the transformation law above.
-/

namespace HeckeInfType

open Complex

noncomputable section

/-- `e^{-π u (n + a)² + c (n + a)}`. -/
def cthetaTerm (a u : ℝ) (c : ℂ) (n : ℤ) : ℂ :=
  cexp (-Real.pi * u * ((n : ℂ) + a) ^ 2 + c * ((n : ℂ) + a))

/-- `e^{-π n² / u + 2π i n a - i c n / u}`: the dual summand. -/
def cthetaDualTerm (a u : ℝ) (c : ℂ) (n : ℤ) : ℂ :=
  cexp (-Real.pi / u * (n : ℂ) ^ 2 + 2 * Real.pi * I * n * a - I * c * n / u)

/-- `∑_n e^{-π a n² + 2π b n}` converges for `Re a > 0` (from Mathlib's `jacobiTheta₂` summability). -/
lemma summable_exp_neg_quadratic' {a : ℂ} (ha : 0 < a.re) (b : ℂ) :
    Summable fun n : ℤ => cexp (-Real.pi * a * (n : ℂ) ^ 2 + 2 * Real.pi * b * n) := by
  have h := (summable_jacobiTheta₂_term_iff (-I * b) (I * a)).mpr (by simpa using ha)
  refine h.congr (fun n => ?_)
  rw [jacobiTheta₂_term]
  congr 1
  ring_nf
  rw [I_sq]
  ring

/-- The linear coefficient `b` with `cthetaTerm = e^{-πua² + ca} e^{-π u n² + 2π b n}`. -/
private def bCoeff (a u : ℝ) (c : ℂ) : ℂ := -(u : ℂ) * a + c / (2 * Real.pi)

private lemma cthetaTerm_eq (a u : ℝ) (c : ℂ) (n : ℤ) :
    cthetaTerm a u c n = cexp (-Real.pi * u * (a : ℂ) ^ 2 + c * a) *
      cexp (-Real.pi * u * (n : ℂ) ^ 2 + 2 * Real.pi * bCoeff a u c * n) := by
  have hπ : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [cthetaTerm, ← Complex.exp_add, bCoeff]
  congr 1
  field_simp
  ring

private lemma dual_eq (a : ℝ) {u : ℝ} (hu : 0 < u) (c : ℂ) (n : ℤ) :
    cexp (-Real.pi / u * ((n : ℂ) + I * bCoeff a u c) ^ 2) * cexp (-Real.pi * u * (a : ℂ) ^ 2 + c * a) =
      cexp (c ^ 2 / (4 * Real.pi * u)) * cthetaDualTerm a u c n := by
  have hπ : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have hu' : (u : ℂ) ≠ 0 := ofReal_ne_zero.mpr hu.ne'
  rw [cthetaDualTerm, ← Complex.exp_add, ← Complex.exp_add, bCoeff]
  congr 1
  field_simp
  ring_nf
  rw [I_sq]
  ring

lemma summable_cthetaTerm (a : ℝ) {u : ℝ} (hu : 0 < u) (c : ℂ) : Summable (cthetaTerm a u c) := by
  have hre : 0 < ((u : ℂ)).re := by simpa using hu
  have h := (summable_exp_neg_quadratic' (a := (u : ℂ)) hre (bCoeff a u c))
  exact (h.mul_left (cexp (-Real.pi * u * (a : ℂ) ^ 2 + c * a))).congr
    (fun n => (cthetaTerm_eq a u c n).symm)

/-- **The transformation law of the one-dimensional theta series with complex linear term.** -/
theorem ctheta_feq (a : ℝ) {u : ℝ} (hu : 0 < u) (c : ℂ) :
    ∑' n : ℤ, cthetaTerm a u c n =
      1 / (u : ℂ) ^ (1 / 2 : ℂ) * cexp (c ^ 2 / (4 * Real.pi * u)) * ∑' n : ℤ, cthetaDualTerm a u c n := by
  have hre : 0 < ((u : ℂ)).re := by simpa using hu
  have key := Complex.tsum_exp_neg_quadratic hre (bCoeff a u c)
  simp_rw [cthetaTerm_eq]
  rw [tsum_mul_left, key]
  have hd : ∀ n : ℤ, cthetaDualTerm a u c n = cexp (-(c ^ 2 / (4 * Real.pi * u))) *
      (cexp (-Real.pi / u * ((n : ℂ) + I * bCoeff a u c) ^ 2) *
        cexp (-Real.pi * u * (a : ℂ) ^ 2 + c * a)) := by
    intro n
    rw [dual_eq a hu c n, ← mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_mul]
  simp_rw [hd]
  rw [tsum_mul_left, tsum_mul_right]
  have h1 : cexp (c ^ 2 / (4 * Real.pi * u)) * cexp (-(c ^ 2 / (4 * Real.pi * u))) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  linear_combination (-(1 / (u : ℂ) ^ (1 / 2 : ℂ)) *
    (∑' n : ℤ, cexp (-Real.pi / u * ((n : ℂ) + I * bCoeff a u c) ^ 2)) *
    cexp (-Real.pi * u * (a : ℂ) ^ 2 + c * a)) * h1

lemma summable_cthetaDualTerm (a : ℝ) {u : ℝ} (hu : 0 < u) (c : ℂ) : Summable (cthetaDualTerm a u c) := by
  have hre : 0 < ((u : ℂ)⁻¹).re := by simpa using hu
  -- `-π n²/u + 2π n (i a - i c/(2π u))`
  have h := summable_exp_neg_quadratic' hre (I * a - I * c / (2 * Real.pi * u))
  have hπ : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have hu' : (u : ℂ) ≠ 0 := ofReal_ne_zero.mpr hu.ne'
  refine h.congr (fun n => ?_)
  rw [cthetaDualTerm]
  congr 1
  field_simp
  ring

end

end HeckeInfType
