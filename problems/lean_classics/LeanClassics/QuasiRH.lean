/- rh-lab attribution notice: this file contains text from another repository.
* the statement text of `OAI.riemannZeta_ne_zero_of_seven_eighths_lt_re`: from openai/math (https://github.com/openai/math), commit fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb,
  file `lean/ComparatorChallenges/QuasiRiemannHypothesis.lean`.
  Copyright its authors (openai/math). Licensed under the Apache License, Version 2.0; see NOTICE at the repository root.
Everything else in this file is rh-lab's own (Apache-2.0). -/
/-
**Corollaries of a zero-free half-plane, at b = 7/8 and at Liu's B_new.**

`UnifyMaster.master_tfae_full b` already states, for every real b, that "ζ has no zero with Re s > b"
(`ZeroFreeRight b`) is equivalent to thirty conditions, among them ψ(x) − x, θ(x) − x and π(x) − Li(x) =
O(x^{b+ε}), M(N) and L(N) = O(N^{b+ε}) and the three Mertens theorems with error O(x^{b−1+ε}). This file feeds
it two zero-free half-planes, each taken as a hypothesis in the exact form its source states it:

* `OAIQuasiRH`: openai/math's `OAI.riemannZeta_ne_zero_of_seven_eighths_lt_re` (statement text copied from
  `lean/ComparatorChallenges/QuasiRiemannHypothesis.lean` at fd4aeeb2, unchanged at 4eaee875), re-checked in
  rh-lab by `results/qrh1_quasi_rh_check` (PASS) and a second kernel (problems/qrh1/K2.md;
* `LiuHalfPlane`: the statement of `liu_zeta_halfplane` in `problems/liu_replay/LiuAudit.lean` (Liu,
  arXiv:2610.12234, B_new = (18ξ+7)/(18ξ+9) = 0.874957019420098946…, replayed in rh-lab.

Both are proved in a different Mathlib (openai/math pins d13f23b7; this library pins 51e6992e), so here they
stay hypotheses: these theorems are unconditional only modulo that cross-Mathlib step. Nothing here examines
the mathematics of F003 or of Liu's paper.

* `zeroFreeRight_of_oai`, `zeroAbscissa_le_seven_eighths`: Θ ≤ 7/8.
* `psi_of_oai`, `theta_of_oai`, `primeCounting_of_oai`, `mertens_of_oai`, `liouville_of_oai`,
  `mertensSecond_of_oai`: the six headline rows at b = 7/8.
* `zeroFreeRight_of_liu`, `psi_of_liu`, `primeCounting_of_liu`, `mertens_of_liu`: the same at the rational
  exponent 874957019420098947/10^18, just above B_new.
-/
import LeanClassics.UnifyMaster

open Complex Filter Asymptotics
open scoped ArithmeticFunction.Moebius

set_option linter.unusedVariables false

noncomputable section

namespace LeanClassics.QuasiRH

open LeanClassics.SBMGen LeanClassics.Abscissa

/-- openai/math's quasi-Riemann hypothesis, verbatim: ζ has no zero with Re s > 7/8. -/
def OAIQuasiRH : Prop :=
  ∀ {s : ℂ} (hs : (7 / 8 : ℝ) < s.re), riemannZeta s ≠ 0

/-- The statement of `liu_zeta_halfplane` (problems/liu_replay/LiuAudit.lean), verbatim. -/
def LiuHalfPlane : Prop :=
  ∃ x : ℝ, 38858/100000 ≤ x ∧ x ≤ 38859/100000 ∧
      1188*x^3 - 2160*x^2 + 171*x + 190 = 0 ∧
      (∀ y : ℝ, 38858/100000 ≤ y → y ≤ 38859/100000 →
          1188*y^3 - 2160*y^2 + 171*y + 190 = 0 → y = x) ∧
      (874957019420098946/10^18 : ℝ) < (18*x+7)/(18*x+9) ∧
      (18*x+7)/(18*x+9) < 874957019420098947/10^18 ∧
      (18*x+7)/(18*x+9) < 7/8 ∧
      ∀ s : ℂ, (18*x+7)/(18*x+9) < s.re → s ≠ 1 → riemannZeta s ≠ 0

/-- A zero-free half-plane `Re s > b` in "≠ 0" form is `ZeroFreeRight b`. -/
theorem zeroFreeRight_iff_ne_zero (b : ℝ) :
    ZeroFreeRight b ↔ ∀ {s : ℂ}, b < s.re → riemannZeta s ≠ 0 := by
  refine ⟨fun h s hs h0 => (h s h0).not_gt hs, fun h s h0 => ?_⟩
  by_contra hlt
  exact h (not_le.mp hlt) h0

/-! ### b = 7/8 -/

theorem zeroFreeRight_of_oai (H : OAIQuasiRH) : ZeroFreeRight (7 / 8) :=
  (zeroFreeRight_iff_ne_zero _).2 fun hs => H hs

/-- **Θ ≤ 7/8.** -/
theorem zeroAbscissa_le_seven_eighths (H : OAIQuasiRH) : zeroAbscissa ≤ 7 / 8 :=
  (zeroFreeRight_iff_zeroAbscissa_le _).1 (zeroFreeRight_of_oai H)

/-- ψ(x) = x + O(x^{7/8+ε}). -/
theorem psi_of_oai (H : OAIQuasiRH) :
    ∀ ε > (0 : ℝ), (fun x : ℝ => Chebyshev.psi x - x) =O[atTop] fun x : ℝ => x ^ (7 / 8 + ε) :=
  (UnifyPsi.zeroFreeRight_iff_psi_bound _).1 (zeroFreeRight_of_oai H)

/-- θ(x) = x + O(x^{7/8+ε}). -/
theorem theta_of_oai (H : OAIQuasiRH) :
    ∀ ε > (0 : ℝ), (fun x : ℝ => Chebyshev.theta x - x) =O[atTop] fun x : ℝ => x ^ (7 / 8 + ε) :=
  (UnifyPsi.zeroFreeRight_iff_theta_bound _).1 (zeroFreeRight_of_oai H)

/-- π(x) = Li(x) + O(x^{7/8+ε}), Li(x) = ∫₂ˣ dt/log t. -/
theorem primeCounting_of_oai (H : OAIQuasiRH) :
    ∀ ε > (0 : ℝ), (fun x : ℝ => (Nat.primeCounting ⌊x⌋₊ : ℝ) - ∫ t in (2 : ℝ)..x, 1 / Real.log t)
      =O[atTop] fun x : ℝ => x ^ (7 / 8 + ε) :=
  (UnifyPsi.zeroFreeRight_iff_primeCounting_bound _).1 (zeroFreeRight_of_oai H)

/-- M(N) = ∑_{k ≤ N} μ(k) = O(N^{7/8+ε}). -/
theorem mertens_of_oai (H : OAIQuasiRH) :
    ∀ ε > (0 : ℝ), (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, (μ k : ℂ)) =O[atTop]
      fun n : ℕ => (n : ℝ) ^ (7 / 8 + ε) :=
  (Unify.zeroFreeRight_iff_mertens_bound _).1 (zeroFreeRight_of_oai H)

/-- L(N) = ∑_{n ≤ N} λ(n) = O(N^{7/8+ε}). -/
theorem liouville_of_oai (H : OAIQuasiRH) :
    ∀ ε : ℝ, 0 < ε → (fun N : ℕ => ∑ n ∈ Finset.Icc 1 N, (ArithmeticFunction.liouville n : ℝ))
      =O[atTop] fun N : ℕ => (N : ℝ) ^ (7 / 8 + ε) :=
  ((UnifyMaster.master_tfae_full (7 / 8)).out 1 8).1 (zeroFreeRight_of_oai H)

/-- Mertens II: ∑_{p ≤ x} 1/p = log log x + B + O(x^{−1/8+ε}). -/
theorem mertensSecond_of_oai (H : OAIQuasiRH) :
    ∀ ε : ℝ, 0 < ε → (fun x : ℝ => MertensSecondRH.P x - Real.log (Real.log x) - MertensSecondRH.B)
      =O[atTop] fun x : ℝ => x ^ (7 / 8 - 1 + ε) :=
  ((UnifyMaster.master_tfae_full (7 / 8)).out 1 23).1 (zeroFreeRight_of_oai H)

/-! ### Liu's B_new -/

/-- Liu's exponent rounded up to 18 decimals. -/
def bLiu : ℝ := 874957019420098947 / 10 ^ 18

theorem zeroFreeRight_of_liu (H : LiuHalfPlane) : ZeroFreeRight bLiu := by
  obtain ⟨x, -, -, -, -, -, hup, -, hz⟩ := H
  refine zeroFreeRight_mono (le_of_lt (by simpa [bLiu] using hup)) ((zeroFreeRight_iff_ne_zero _).2 ?_)
  intro s hs
  rcases eq_or_ne s 1 with rfl | h1
  · exact riemannZeta_one_ne_zero
  · exact hz s hs h1

theorem psi_of_liu (H : LiuHalfPlane) :
    ∀ ε > (0 : ℝ), (fun x : ℝ => Chebyshev.psi x - x) =O[atTop] fun x : ℝ => x ^ (bLiu + ε) :=
  (UnifyPsi.zeroFreeRight_iff_psi_bound _).1 (zeroFreeRight_of_liu H)

theorem primeCounting_of_liu (H : LiuHalfPlane) :
    ∀ ε > (0 : ℝ), (fun x : ℝ => (Nat.primeCounting ⌊x⌋₊ : ℝ) - ∫ t in (2 : ℝ)..x, 1 / Real.log t)
      =O[atTop] fun x : ℝ => x ^ (bLiu + ε) :=
  (UnifyPsi.zeroFreeRight_iff_primeCounting_bound _).1 (zeroFreeRight_of_liu H)

theorem mertens_of_liu (H : LiuHalfPlane) :
    ∀ ε > (0 : ℝ), (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, (μ k : ℂ)) =O[atTop]
      fun n : ℕ => (n : ℝ) ^ (bLiu + ε) :=
  (Unify.zeroFreeRight_iff_mertens_bound _).1 (zeroFreeRight_of_liu H)

end LeanClassics.QuasiRH
