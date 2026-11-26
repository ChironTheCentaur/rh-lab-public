/-
Under RH, every zero of ξ′ lies on the critical line (ξ s = s(s−1)/2·Λ₀(s) + 1/2, Riemann's ξ).

Proof: for Re s > 1/2, RH gives ξ(s) ≠ 0 and Re ξ′/ξ(s) > 0 (`rh_imp_pos`, Lagarias's direction), so
ξ′(s) ≠ 0; and ξ(1 − s) = ξ(s) gives ξ′(1 − s) = −ξ′(s), which covers Re s < 1/2.
-/
import LeanClassics.Lagarias

open Complex

noncomputable section

namespace LeanClassics.Lagarias

lemma deriv_ξ_one_sub (s : ℂ) : deriv ξ (1 - s) = -deriv ξ s := by
  have hd : ∀ z, HasDerivAt ξ (deriv ξ z) z := fun z =>
    (Zeta23.XiPrime.xi_differentiable z).hasDerivAt
  have hcomp : HasDerivAt (fun z => ξ (1 - z)) (deriv ξ (1 - s) * (-1)) s :=
    (hd (1 - s)).comp s ((hasDerivAt_id s).const_sub 1)
  have hfun : (fun z => ξ (1 - z)) = ξ := by
    funext z; rw [ξ_eq]; exact Zeta23.XiPrime.xi_one_sub z
  rw [hfun] at hcomp
  have := (hd s).unique hcomp
  linear_combination this

lemma deriv_ξ_ne_zero_of_rh (hRH : RiemannHypothesis) {s : ℂ} (hs : 1 / 2 < s.re) :
    deriv ξ s ≠ 0 := by
  have hξ : ξ s ≠ 0 := by
    intro h0
    rw [ξ_eq, Zeta23.XiPrime.ZeroFree.xi_eq_zero_iff] at h0
    have := hRH s h0.1 (by
      rintro ⟨n, hn⟩
      have := congrArg Complex.re hn
      simp at this
      have h0' := h0.2.1
      rw [this] at h0'
      linarith [n.cast_nonneg (α := ℝ)]) (by intro h; have := h0.2.2; rw [h] at this; simp at this)
    linarith
  intro hd
  have hpos := rh_imp_pos hRH hs hξ
  rw [logDeriv_apply, hd, zero_div, Complex.zero_re] at hpos
  exact lt_irrefl _ hpos

/-- **Under RH, all zeros of ξ′ lie on the critical line.** -/
theorem re_eq_half_of_deriv_ξ_eq_zero (hRH : RiemannHypothesis) {s : ℂ} (hs : deriv ξ s = 0) :
    s.re = 1 / 2 := by
  rcases lt_trichotomy s.re (1 / 2) with h | h | h
  · have h' : 1 / 2 < (1 - s).re := by simp; linarith
    have := deriv_ξ_ne_zero_of_rh hRH h'
    rw [deriv_ξ_one_sub, hs, neg_zero] at this
    exact absurd rfl this
  · exact h
  · exact absurd hs (deriv_ξ_ne_zero_of_rh hRH h)

end LeanClassics.Lagarias
