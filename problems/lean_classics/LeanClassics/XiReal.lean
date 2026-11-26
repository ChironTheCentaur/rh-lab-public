/-
Riemann's own formulation (1859): RH holds iff every zero of Ξ(t) = ξ(1/2 + it) is real. Here ξ is
`LeanClassics.Lagarias.ξ` (Riemann's ξ, equal to zeta23's `xi` by `rfl`), and t ranges over ℂ.

Proof: ξ(s) = 0 iff s is a nontrivial zero of ζ (zeta23 `xi_eq_zero_iff`), and every zero of ζ is
trivial or in the open strip (`TrivialZeros.riemannZeta_eq_zero_iff`); Re(1/2 + it) = 1/2 − Im t.
-/
import LeanClassics.Lagarias
import LeanClassics.TrivialZeros

open Complex

noncomputable section

namespace LeanClassics.XiReal

/-- **Riemann (1859)**: RH ⇔ all zeros of Ξ(t) = ξ(1/2 + it) are real. -/
theorem riemannHypothesis_iff_xi_zeros_real :
    RiemannHypothesis ↔ ∀ t : ℂ, Lagarias.ξ (1 / 2 + t * I) = 0 → t.im = 0 := by
  have hre : ∀ t : ℂ, (1 / 2 + t * I).re = 1 / 2 - t.im := fun t => by simp; ring
  constructor
  · intro hRH t ht
    obtain ⟨hz, h0, h1⟩ := (Zeta23.XiPrime.ZeroFree.xi_eq_zero_iff _).mp ht
    have htriv : ¬∃ n : ℕ, 1 / 2 + t * I = -2 * (n + 1) := by
      rintro ⟨n, hn⟩
      have := congrArg Complex.re hn
      simp at this
      rw [hre] at h0
      have : (0 : ℝ) ≤ n := n.cast_nonneg
      simp at h0
      linarith
    have hne : 1 / 2 + t * I ≠ 1 := by
      intro h; have := congrArg Complex.re h; rw [hre] at this h1; simp at this; linarith
    have := hRH _ hz htriv hne
    rw [hre] at this
    linarith
  · intro h s hz htriv hs1
    rcases (TrivialZeros.riemannZeta_eq_zero_iff s).mp hz with ht | ⟨h0, h1, _⟩
    · exact absurd ht htriv
    set t : ℂ := (s - 1 / 2) * (-I) with htdef
    have hst : 1 / 2 + t * I = s := by
      rw [htdef, mul_assoc, neg_mul, I_mul_I, neg_neg, mul_one]; ring
    have hξ : Lagarias.ξ (1 / 2 + t * I) = 0 := by
      rw [hst]; exact (Zeta23.XiPrime.ZeroFree.xi_eq_zero_iff s).mpr ⟨hz, h0, h1⟩
    have him := h t hξ
    have := hre t
    rw [hst, him] at this
    linarith

end LeanClassics.XiReal
