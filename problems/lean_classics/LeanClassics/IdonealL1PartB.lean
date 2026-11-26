/-
**idoneal route C, Part B, step 1: (H) for odd primitive χ from the zero-sum identity for Λ_sym.**

`IdonealL1.HadamardReChi χ` is statement (H) of Davenport ch. 12 for odd χ. This file reduces it to the χ-analogue of
Zeta23's `XiPrime.ZeroFree.re_logDeriv_xi_eq_tsum`, stated for Λ_sym(s, χ) = q^{s/2} Λ(s, χ) =
`Zeta23.ThmE.completedLSym χ` and the zero configuration `Zeta23.ThmE.LZeros` (the nontrivial zeros of L(s, χ) with
their analytic orders):

    `ReLogDerivLSymTsum χ hs`:  for every s with Λ_sym(s) ≠ 0, Σ_ρ m_ρ (σ − β)/|s − ρ|² converges and equals
                                Re Λ_sym'/Λ_sym(s).

That identity (the Hadamard-free contour argument of ZeroFree.lean, ported to Λ_sym) is NOT proved here; it is the
named hypothesis of `hadamardReChi_of_tsum`. What is proved:

* `re_logDeriv_completedLSym_ofReal`: for odd primitive χ mod q > 1 and real t ≥ 1,
  Re Λ_sym'/Λ_sym(t) = ½ log q − ½ log π + ½ ψ((t+1)/2) + Re L'/L(t), with ψ = `IdonealL1.digamma` (Γ'/Γ on ℝ).
* `hadamardReChi_of_tsum`: `ReLogDerivLSymTsum χ (LSeam_of hq hprim)` ⟹ `HadamardReChi χ`.
* `log_L_one_ge_of_tsum`: Part A's bound with (H) replaced by `ReLogDerivLSymTsum`.
-/
import LeanClassics.IdonealL1
import Zeta23.ThmE.CountByIntegralChi
import Zeta23.ThmE.GammaSideChi

open Complex

set_option linter.unusedVariables false

noncomputable section

namespace LeanClassics.IdonealL1

open Zeta23.ThmE

/-- The χ-analogue of `Zeta23.XiPrime.ZeroFree.re_logDeriv_xi_eq_tsum` (with its summability), for
Λ_sym = `completedLSym χ` and the nontrivial zeros of L(s, χ) with multiplicity. -/
def ReLogDerivLSymTsum {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hs : LSeam χ) : Prop :=
  ∀ s : ℂ, completedLSym χ s ≠ 0 →
    Summable (fun ρ : (LZeros hs).carrier =>
      (zeroMultL χ ρ : ℝ) * ((s.re - (ρ : ℂ).re) / Complex.normSq (s - ρ))) ∧
    (logDeriv (completedLSym χ) s).re = ∑' ρ : (LZeros hs).carrier,
      (zeroMultL χ ρ : ℝ) * ((s.re - (ρ : ℂ).re) / Complex.normSq (s - ρ))

/-- On the reals, the real part of Mathlib's complex digamma is Γ'/Γ. -/
theorem re_digamma_ofReal {x : ℝ} (hx : 0 < x) : (Complex.digamma (x : ℂ)).re = digamma x := by
  have hx' : ∀ m : ℕ, (x : ℂ) ≠ -m := fun m h => by
    have := congrArg Complex.re h
    simp at this
    linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  have hd : HasDerivAt Complex.Gamma (deriv Complex.Gamma (x : ℂ)) (x : ℂ) :=
    (Complex.differentiableAt_Gamma _ hx').hasDerivAt
  have hR : HasDerivAt (fun y : ℝ => (Complex.Gamma (y : ℂ)).re) (deriv Complex.Gamma (x : ℂ)).re x :=
    hd.real_of_complex
  have hfun : (fun y : ℝ => (Complex.Gamma (y : ℂ)).re) = Real.Gamma := by
    funext y
    rw [Complex.Gamma_ofReal, Complex.ofReal_re]
  rw [hfun] at hR
  rw [Complex.digamma_def, logDeriv_apply, Complex.Gamma_ofReal, Complex.div_ofReal_re, digamma,
    hR.deriv]

/-- Re Λ_sym'/Λ_sym(t) = ½ log q − ½ log π + ½ ψ((t+1)/2) + Re L'/L(t) for odd χ, χ ≠ 1, real t ≥ 1. -/
theorem re_logDeriv_completedLSym_ofReal {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (hq : 1 < q)
    (hχ1 : χ ≠ 1) (hodd : χ.Odd) {t : ℝ} (ht : 1 ≤ t) :
    (logDeriv (completedLSym χ) (t : ℂ)).re
      = Real.log q / 2 - Real.log Real.pi / 2 + digamma ((t + 1) / 2) / 2
        + (logDeriv (DirichletCharacter.LFunction χ) (t : ℂ)).re := by
  have hre : 0 < (t : ℂ).re := by simp; linarith
  have hL : DirichletCharacter.LFunction χ (t : ℂ) ≠ 0 :=
    DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ1) (by simpa using ht)
  rw [logDeriv_completedLSym_split hq hχ1 hre hL]
  have harch : (fun z : ℂ => (q : ℂ) ^ (z / 2) * DirichletCharacter.gammaFactor χ z) = archChi q 1 := by
    funext z
    rw [hodd.gammaFactor_def, archChi, Nat.cast_one]
  rw [harch, logDeriv_archChi q 1 hre]
  have hψ : (((t : ℂ) + ((1 : ℕ) : ℂ)) / 2) = (((t + 1) / 2 : ℝ) : ℂ) := by push_cast; ring
  rw [hψ]
  have hd := re_digamma_ofReal (x := (t + 1) / 2) (by linarith)
  simp only [Complex.add_re, Complex.div_re, Complex.ofReal_re, Complex.ofReal_im, Complex.neg_re,
    Complex.mul_re, Complex.one_re, Complex.one_im, Complex.re_ofNat, Complex.im_ofNat, hd] at *
  have h2 : Complex.normSq (2 : ℂ) = 4 := by norm_num [Complex.normSq_apply]
  simp only [h2, Complex.neg_im, Complex.ofReal_im, Complex.div_im] at *
  ring_nf
  simp only [Complex.one_im, Complex.im_ofNat, zero_mul, mul_zero, add_zero]

/-- **(H) from the Λ_sym zero-sum identity**, for odd primitive χ mod q > 1. -/
theorem hadamardReChi_of_tsum {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (hq : 1 < q)
    (hprim : χ.IsPrimitive) (hodd : χ.Odd) (H : ReLogDerivLSymTsum χ (LSeam_of hq hprim)) :
    HadamardReChi χ := by
  have hχ1 : χ ≠ 1 := ne_one_of_primitive hq hprim
  refine ⟨(LZeros (LSeam_of hq hprim)).carrier, fun ρ => (ρ : ℂ), fun ρ => zeroMultL χ ρ,
    fun ρ => ⟨ρ.2.1, ρ.2.2.1.le⟩, fun t ht => ?_⟩
  have hΛ : completedLSym χ (t : ℂ) ≠ 0 := by
    rw [Ne, completedLSym_eq_zero_iff' (t : ℂ)]
    exact completedLFunction_ne_zero_of_one_le_re hq hχ1 (by simpa using ht)
  obtain ⟨hS, hT⟩ := H (t : ℂ) hΛ
  simp only [Complex.ofReal_re] at hS hT
  refine ⟨hS, ?_⟩
  have h1 := re_logDeriv_completedLSym_ofReal hq hχ1 hodd ht
  have hlog : Real.log ((q : ℝ) / Real.pi) = Real.log q - Real.log Real.pi :=
    Real.log_div (by exact_mod_cast (NeZero.ne q)) Real.pi_ne_zero
  rw [hlog]
  linarith

/-- Part A's bound for odd primitive real χ, with (H) replaced by the Λ_sym zero-sum identity. -/
theorem log_L_one_ge_of_tsum {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (hq : 1 < q)
    (hprim : χ.IsPrimitive) (hodd : χ.Odd) (hχ2 : χ ^ 2 = 1)
    (H : ReLogDerivLSymTsum χ (LSeam_of hq hprim)) {g : ℝ} (hg : 0 < g) (hg1 : g ≤ 1)
    (hzf : ∀ s : ℂ, DirichletCharacter.LFunction χ s = 0 → 0 < s.re → s.re ≤ 1 - g)
    {δ : ℝ} (hδ : 0 < δ) :
    Real.log ((riemannZeta ((2 * (1 + δ) : ℝ) : ℂ)).re / (riemannZeta ((1 + δ : ℝ) : ℂ)).re)
        - (δ + δ ^ 2 / (2 * g)) * (-(logDeriv riemannZeta ((1 + δ : ℝ) : ℂ)).re + digamma (1 + δ / 2) / 2)
        - Real.eulerMascheroniConstant * δ / 2 - δ ^ 2 * Real.log (q / Real.pi) / (4 * g)
      ≤ Real.log ‖DirichletCharacter.LFunction χ 1‖ :=
  log_L_one_ge χ (ne_one_of_primitive hq hprim) hχ2 (hadamardReChi_of_tsum hq hprim hodd H) hg hg1 hzf hδ

end LeanClassics.IdonealL1
