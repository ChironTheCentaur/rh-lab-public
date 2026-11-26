import Mathlib
import LeanClassics.ArdaDigamma
import LeanClassics.IdonealL1
import LeanClassics.EulerGammaBounds

/-!
# Idoneal E4a, part 2: an upper bound for ψ(1 + x)

`digamma_one_add_le`: for `0 < x ≤ 1` and every `M`,
`ψ(1 + x) ≤ H_{M+1} − γ − ∑_{k<M} 1/(1 + x + k)`, with `ψ = IdonealL1.digamma = Γ'/Γ`.
Proof: `ψ(1 + x + M) = ψ(1 + x) + ∑_{k<M} 1/(1 + x + k)` (Mathlib `Complex.digamma_apply_add_nat`), `ψ` is
increasing on `(0, ∞)` (`ZeroFreeBridge.monotoneOn_deriv_log_Gamma`, Bohr–Mollerup), and `ψ(M + 2) = H_{M+1} − γ`
(`Complex.digamma_nat_add_one`).

`digamma_one_add_twentyfourth_le`: `ψ(1 + 1/24) ≤ −0.4236` (M = 10, `γ > 0.57715` from `EulerGammaBounds`).
-/

open Real Set

noncomputable section

namespace LeanClassics.IdonealCover

lemma idonealDigamma_eq_deriv {y : ℝ} (hy : 0 < y) :
    IdonealL1.digamma y = deriv (Real.log ∘ Real.Gamma) y :=
  ((IdonealL1.hasDerivAt_logGamma hy).deriv).symm

lemma complexDigamma_ofReal {y : ℝ} (hy : 0 < y) :
    Complex.digamma (y : ℂ) = (IdonealL1.digamma y : ℂ) := by
  rw [ZeroFreeBridge.digamma_ofReal_eq hy, idonealDigamma_eq_deriv hy]

theorem digamma_one_add_le {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) (M : ℕ) :
    IdonealL1.digamma (1 + x) ≤
      (harmonic (M + 1) : ℝ) - eulerMascheroniConstant - ∑ k ∈ Finset.range M, 1 / (1 + x + k) := by
  have h1x : 0 < 1 + x := by linarith
  have hs : ∀ m : ℕ, ((1 + x : ℝ) : ℂ) ≠ -(m : ℂ) := by
    intro m h
    have := congrArg Complex.re h
    simp at this
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    linarith
  have hrec := Complex.digamma_apply_add_nat hs M
  have hpos : 0 < 1 + x + M := by positivity
  rw [show ((1 + x : ℝ) : ℂ) + (M : ℂ) = ((1 + x + M : ℝ) : ℂ) by push_cast; ring,
    complexDigamma_ofReal hpos, complexDigamma_ofReal h1x] at hrec
  have hsum : (∑ k ∈ Finset.range M, (((1 + x : ℝ) : ℂ) + k)⁻¹) =
      ((∑ k ∈ Finset.range M, 1 / (1 + x + k) : ℝ) : ℂ) := by
    push_cast; simp [one_div]
  rw [hsum, ← Complex.ofReal_add] at hrec
  have hrec' : IdonealL1.digamma (1 + x + M) = IdonealL1.digamma (1 + x) + ∑ k ∈ Finset.range M, 1 / (1 + x + k) :=
    Complex.ofReal_injective hrec
  have hM2 : (0 : ℝ) < (M : ℝ) + 2 := by positivity
  have hmono : IdonealL1.digamma (1 + x + M) ≤ IdonealL1.digamma ((M : ℝ) + 2) := by
    rw [idonealDigamma_eq_deriv hpos, idonealDigamma_eq_deriv hM2]
    exact ZeroFreeBridge.monotoneOn_deriv_log_Gamma hpos hM2 (by linarith)
  have hnat : IdonealL1.digamma ((M : ℝ) + 2) = (harmonic (M + 1) : ℝ) - eulerMascheroniConstant := by
    have h := Complex.digamma_nat_add_one (M + 1)
    rw [show (((M + 1 : ℕ) : ℂ) + 1) = (((M : ℝ) + 2 : ℝ) : ℂ) by push_cast; ring,
      complexDigamma_ofReal hM2] at h
    exact_mod_cast h
  linarith

theorem digamma_one_add_twentyfourth_le : IdonealL1.digamma (1 + 1 / 24) ≤ -0.4236 := by
  have h := digamma_one_add_le (x := 1 / 24) (by norm_num) (by norm_num) 10
  have hg := LeanClassics.EulerGammaBounds.eulerMascheroniConstant_gt
  have hH : (harmonic 11 : ℝ) = 83711 / 27720 := by
    norm_num [harmonic, Finset.sum_range_succ]
  simp only [show (10 + 1 : ℕ) = 11 from rfl, hH] at h
  norm_num [Finset.sum_range_succ] at h
  linarith

end LeanClassics.IdonealCover
