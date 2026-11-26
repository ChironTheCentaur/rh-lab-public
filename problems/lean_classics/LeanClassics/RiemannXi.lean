/-
Riemann (1859): on the critical line, ξ(1/2 + it) is real and even in t, and its real zeros are
exactly the zeros of ζ on the line. Here ξ s = s(s−1)/2·Λ₀(s) + 1/2 is Riemann's ξ written with
Mathlib's `completedRiemannZeta₀` (`LeanClassics.Lagarias.ξ`, equal to zeta23's `xi` by `rfl`).

Proof: ξ(1 − s) = ξ(s) and ξ(s̄) = conj ξ(s) (zeta23 `xi_one_sub`, `xi_conj`), and for s in the open
strip ξ(s) = 0 ↔ ζ(s) = 0 (zeta23 `xi_eq_zero_iff`).
-/
import LeanClassics.Lagarias

open Complex

noncomputable section

namespace LeanClassics.Lagarias

lemma half_sub (t : ℝ) : (1 : ℂ) - (1 / 2 + t * I) = 1 / 2 - t * I := by ring

lemma conj_half_add (t : ℝ) : (starRingEnd ℂ) (1 / 2 + t * I) = 1 / 2 - t * I := by
  have h2 : (starRingEnd ℂ) (2 : ℂ) = 2 := by
    rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.conj_ofReal]
  simp [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I, h2]; ring

/-- Ξ(t) = ξ(1/2 + it) is even in t. -/
theorem xi_half_sub_eq (t : ℝ) : ξ (1 / 2 - t * I) = ξ (1 / 2 + t * I) := by
  rw [ξ_eq, ← half_sub, Zeta23.XiPrime.xi_one_sub]

/-- **Riemann**: Ξ(t) = ξ(1/2 + it) is real for real t. -/
theorem im_xi_half_add_eq_zero (t : ℝ) : (ξ (1 / 2 + t * I)).im = 0 := by
  have h : (starRingEnd ℂ) (ξ (1 / 2 + t * I)) = ξ (1 / 2 + t * I) := by
    rw [ξ_eq, ← Zeta23.XiPrime.xi_conj, conj_half_add, ← ξ_eq, xi_half_sub_eq]
  exact Complex.conj_eq_iff_im.mp h

/-- The zeros of ζ on the critical line are exactly the real zeros of Ξ. -/
theorem riemannZeta_half_add_eq_zero_iff (t : ℝ) :
    riemannZeta (1 / 2 + t * I) = 0 ↔ ξ (1 / 2 + t * I) = 0 := by
  have hre : (1 / 2 + t * I : ℂ).re = 1 / 2 := by simp
  rw [ξ_eq, Zeta23.XiPrime.ZeroFree.xi_eq_zero_iff]
  constructor
  · intro h; exact ⟨h, by rw [hre]; norm_num, by rw [hre]; norm_num⟩
  · intro h; exact h.1

end LeanClassics.Lagarias
