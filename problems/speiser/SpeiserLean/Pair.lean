/-
SPL1 step 3: the pair lemma.

For `s = σ + i t` and a zero `ρ = β + i γ`, with `s' = 1 - conj s` the reflection of `s` across the
critical line, put `x = σ - 1/2`, `h = β - 1/2`, `d = t - γ`. Then

  Re (1/(s - ρ)) - Re (1/(s' - ρ)) = (x - h)/((x - h)^2 + d^2) + (x + h)/((x + h)^2 + d^2)
                                   = 2 x (x^2 - h^2 + d^2) / D,

which is `< 0` when `x < 0` and `h^2 < x^2 + d^2`. This is Levinson-Montgomery (2.2) / Kessler Lemma 3.1
(the joint contribution of `ρ` and `1 - conj ρ` at `s`), here written as a per-zero statement.
-/
import Mathlib

open Complex ComplexConjugate

namespace SpeiserLean

/-- Real form of the pair lemma. -/
theorem pair_real_neg (x h d : ℝ) (hx : x < 0) (hc : h ^ 2 < x ^ 2 + d ^ 2) :
    (x - h) / ((x - h) ^ 2 + d ^ 2) + (x + h) / ((x + h) ^ 2 + d ^ 2) < 0 := by
  have hA : 0 < (x - h) ^ 2 + d ^ 2 := by
    by_contra hA
    have h1 : (x - h) ^ 2 = 0 := by nlinarith [sq_nonneg (x - h), sq_nonneg d]
    have h2 : d ^ 2 = 0 := by nlinarith [sq_nonneg (x - h), sq_nonneg d]
    have : x = h := by nlinarith [pow_eq_zero_iff (n := 2) (two_ne_zero) |>.mp h1]
    subst this
    nlinarith
  have hB : 0 < (x + h) ^ 2 + d ^ 2 := by
    by_contra hB
    have h1 : (x + h) ^ 2 = 0 := by nlinarith [sq_nonneg (x + h), sq_nonneg d]
    have h2 : d ^ 2 = 0 := by nlinarith [sq_nonneg (x + h), sq_nonneg d]
    have : x = -h := by nlinarith [pow_eq_zero_iff (n := 2) (two_ne_zero) |>.mp h1]
    subst this
    nlinarith
  rw [div_add_div _ _ hA.ne' hB.ne', div_neg_iff]
  right
  refine ⟨?_, by positivity⟩
  have : (x - h) * ((x + h) ^ 2 + d ^ 2) + ((x - h) ^ 2 + d ^ 2) * (x + h)
      = 2 * x * (x ^ 2 - h ^ 2 + d ^ 2) := by ring
  rw [this]
  have : 0 < x ^ 2 - h ^ 2 + d ^ 2 := by linarith
  nlinarith

/-- `Re (1/z) = z.re / normSq z`, in the form used below. -/
theorem re_one_div (z : ℂ) : (1 / z).re = z.re / (z.re ^ 2 + z.im ^ 2) := by
  rw [one_div, inv_re, normSq_apply]
  ring_nf

/-- Complex form of the pair lemma: with `s' = 1 - conj s`,
`Re (1/(s - ρ)) - Re (1/(s' - ρ)) < 0` whenever `Re s < 1/2` and
`(Re ρ - 1/2)^2 < (Re s - 1/2)^2 + (Im s - Im ρ)^2`. -/
theorem pair_complex_neg (s ρ : ℂ) (hs : s.re < 1 / 2)
    (hc : (ρ.re - 1 / 2) ^ 2 < (s.re - 1 / 2) ^ 2 + (s.im - ρ.im) ^ 2) :
    (1 / (s - ρ)).re - (1 / ((1 - conj s) - ρ)).re < 0 := by
  rw [re_one_div, re_one_div]
  have e1 : (s - ρ).re = (s.re - 1 / 2) - (ρ.re - 1 / 2) := by simp
  have e2 : (s - ρ).im = s.im - ρ.im := by simp
  have e3 : ((1 - conj s) - ρ).re = -((s.re - 1 / 2) + (ρ.re - 1 / 2)) := by simp; ring
  have e4 : ((1 - conj s) - ρ).im = s.im - ρ.im := by simp
  rw [e1, e2, e3, e4]
  have key := pair_real_neg (s.re - 1 / 2) (ρ.re - 1 / 2) (s.im - ρ.im) (by linarith) hc
  have : -((s.re - 1 / 2) + (ρ.re - 1 / 2)) / ((-((s.re - 1 / 2) + (ρ.re - 1 / 2))) ^ 2 +
      (s.im - ρ.im) ^ 2) = -(((s.re - 1 / 2) + (ρ.re - 1 / 2)) /
      (((s.re - 1 / 2) + (ρ.re - 1 / 2)) ^ 2 + (s.im - ρ.im) ^ 2)) := by
    rw [neg_sq, neg_div]
  rw [this]
  linarith

end SpeiserLean
