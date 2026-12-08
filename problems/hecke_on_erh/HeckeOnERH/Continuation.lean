/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
import HeckeOnERH.EulerProduct

/-!
# Analytic Continuation Across `s = 0`, Verbatim `ERH`, and Order-`|6` Layer A Reduction

This module:
1. Imports verbatim `ERH.IsDedekindZeta` and `ERH.ExtendedRiemannHypothesis` from
   `google-deepmind/formal-conjectures` (`FormalConjectures/Millennium/RiemannHypothesis.lean`).
2. Constructs the closed-form analytic continuation `LFunctionCont χ` of
   `OAI.SevenEighths.HeckeFamily.LFunction χ` on ALL of `ℂ \ {1}` (including `s = 0`!), using
   `(Complex.Gamma s)⁻¹ * (1 / s) = (Complex.Gamma (s + 1))⁻¹`.
3. Proves `isDedekindZeta_K : ERH.IsDedekindZeta K (LFunctionCont trivCharacter)`.
4. Combines `ERH.ExtendedRiemannHypothesis` with our 3-4-1 theorem
   `isDedekindZeta_ne_zero_of_one_le_re` to obtain zero-freeness on the entire half-plane
   `{s : ℂ | 1 / 2 < s.re ∧ s ≠ 1}` (`isDedekindZeta_ne_zero_of_ERH`).
5. Handles imprimitive characters via finite nonvanishing Euler factors on `0 < s.re`
   (`IsInducedBy`, `LFunction_ne_zero_of_isInducedBy`).
6. Defines the clean Layer A ↔ Layer B seam `HasDedekindFactorization χ L`, proves the master
   Layer A theorem `LFunction_ne_zero_of_ERH_of_factorization`, and unconditionally discharges
   the `d = 1` case for ALL principal Hecke characters of arbitrary modulus
   (`LFunction_ne_zero_of_ERH_principal`).
-/

/-! ### Verbatim `ERH` definitions from `FormalConjectures/Millennium/RiemannHypothesis.lean` -/

namespace ERH

/-- `Z` is a Dedekind zeta function of the number field `K`: it is holomorphic away from `s = 1`
and agrees with the Dedekind zeta series of `K` on `Re s > 1`, where that series converges.
Copied verbatim from `FormalConjectures/Millennium/RiemannHypothesis.lean`. -/
def IsDedekindZeta (K : Type*) [Field K] [NumberField K] (Z : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ Z {1}ᶜ ∧ ∀ s : ℂ, 1 < s.re → Z s = NumberField.dedekindZeta K s

/-- The **Extended Riemann Hypothesis** for a number field `K`: every zero of (the analytic
continuation of) the Dedekind zeta function `ζ_K` in the critical strip `0 < Re s < 1` has
real part `1 / 2`.
Copied verbatim from `FormalConjectures/Millennium/RiemannHypothesis.lean`. -/
def ExtendedRiemannHypothesis (K : Type*) [Field K] [NumberField K] : Prop :=
  ∀ Z : ℂ → ℂ, IsDedekindZeta K Z → ∀ s : ℂ, 0 < s.re → s.re < 1 → Z s = 0 → s.re = 1 / 2

end ERH

namespace HeckeOnERH

open Complex Filter Ideal IsDedekindDomain NumberField UniqueFactorizationMonoid
open OAI.SevenEighths.HeckeFamily
open scoped BigOperators Topology

noncomputable section

/-! ### Part 1: Closed-form continuation `LFunctionCont` holomorphic on `{1}ᶜ` (including `0`) -/

/-- Closed-form analytic continuation of `LFunction χ` across `s = 0` onto `ℂ \ {1}`.
Because `WeakFEPair.Λ s = P.Λ₀ s - (1 / s) • P.f₀ - (P.ε / (P.k - s)) • P.g₀` with `P.k = 1`
and `(Complex.Gamma s)⁻¹ * (1 / s) = (Complex.Gamma (s + 1))⁻¹`, rewriting the `s = 0` pole
using `Gamma (s + 1)⁻¹` removes the apparent singularity at `s = 0` globally. -/
def LFunctionCont (χ : Character) (s : ℂ) : ℂ :=
  let P := OAI.SevenEighths.HeckeTheta.pair (coefficients χ)
  (Real.pi : ℂ) ^ s *
    ((Complex.Gamma s)⁻¹ * (P.Λ₀ s - (P.ε / (P.k - s)) * P.g₀) -
      (Complex.Gamma (s + 1))⁻¹ * P.f₀) / 6

lemma pair_k_eq_one (χ : Character) :
    (OAI.SevenEighths.HeckeTheta.pair (coefficients χ)).k = 1 := rfl

lemma LFunctionCont_eq_of_ne_zero (χ : Character) {s : ℂ} (hs : s ≠ 0) :
    LFunctionCont χ s = LFunction χ s := by
  unfold LFunctionCont LFunction continuedLattice OAI.SevenEighths.HeckeTheta.latticeL
    OAI.SevenEighths.HeckeTheta.completed WeakFEPair.Λ
  dsimp only
  rw [Complex.Gamma_add_one s hs, mul_inv]
  simp only [smul_eq_mul]
  ring

theorem differentiableAt_LFunctionCont (χ : Character) {s : ℂ} (hs : s ≠ 1) :
    DifferentiableAt ℂ (LFunctionCont χ) s := by
  unfold LFunctionCont
  set P := OAI.SevenEighths.HeckeTheta.pair (coefficients χ)
  have hπ : DifferentiableAt ℂ (fun z : ℂ => (Real.pi : ℂ) ^ z) s :=
    differentiableAt_id.const_cpow (Or.inl (by exact_mod_cast Real.pi_ne_zero))
  have hΓ0 : DifferentiableAt ℂ (fun z : ℂ => (Complex.Gamma z)⁻¹) s :=
    Complex.differentiable_one_div_Gamma s
  have hΓ1 : DifferentiableAt ℂ (fun z : ℂ => (Complex.Gamma (z + 1))⁻¹) s :=
    DifferentiableAt.comp (g := fun z : ℂ => (Complex.Gamma z)⁻¹) (f := fun z : ℂ => z + 1) s
      (Complex.differentiable_one_div_Gamma (s + 1)) (by fun_prop)
  have hΛ0 : DifferentiableAt ℂ P.Λ₀ s := P.differentiable_Λ₀ s
  have hden : (P.k : ℂ) - s ≠ 0 := by
    rw [pair_k_eq_one]
    simp only [Complex.ofReal_one, sub_ne_zero]
    exact hs.symm
  have hpole : DifferentiableAt ℂ (fun z : ℂ => (P.ε / ((P.k : ℂ) - z)) * P.g₀) s :=
    ((differentiableAt_const P.ε).div
      ((differentiableAt_const (P.k : ℂ)).sub differentiableAt_id) hden).mul
      (differentiableAt_const P.g₀)
  exact (hπ.mul ((hΓ0.mul (hΛ0.sub hpole)).sub (hΓ1.mul (differentiableAt_const P.f₀)))).div_const 6

/-- `LFunctionCont χ` is holomorphic on the entire punctured plane `{1}ᶜ` (including `s = 0`). -/
theorem differentiableOn_LFunctionCont (χ : Character) :
    DifferentiableOn ℂ (LFunctionCont χ) ({1} : Set ℂ)ᶜ :=
  fun _ hs => (differentiableAt_LFunctionCont χ hs).differentiableWithinAt

/-- `LFunctionCont trivCharacter` satisfies `ERH.IsDedekindZeta K` verbatim. -/
theorem isDedekindZeta_K : ERH.IsDedekindZeta K (LFunctionCont trivCharacter) := by
  refine ⟨differentiableOn_LFunctionCont trivCharacter, fun s hs => ?_⟩
  have hs0 : s ≠ 0 := by
    intro h; subst h; simp at hs; linarith
  rw [LFunctionCont_eq_of_ne_zero trivCharacter hs0]
  exact LFunction_trivCharacter_eq_dedekindZeta hs

/-! ### Part 2: Combining `ERH` with 3-4-1 nonvanishing on `{s | 1/2 < s.re ∧ s ≠ 1}` -/

/-- Under `ERH.ExtendedRiemannHypothesis F`, any Dedekind zeta continuation `Z` of `F` is
nonzero everywhere on the half-plane `Re s > 1 / 2` away from the pole `s = 1`. -/
theorem isDedekindZeta_ne_zero_of_ERH (F : Type*) [Field F] [NumberField F]
    (hERH : ERH.ExtendedRiemannHypothesis F) {Z : ℂ → ℂ} (hZ : ERH.IsDedekindZeta F Z)
    {s : ℂ} (hs : (1 / 2 : ℝ) < s.re) (hs1 : s ≠ 1) : Z s ≠ 0 := by
  by_cases hlt : s.re < 1
  · intro hz
    have hhalf := hERH Z hZ s (by linarith) hlt hz
    linarith
  · push Not at hlt
    exact isDedekindZeta_ne_zero_of_one_le_re F hZ.1 hZ.2 hlt hs1

/-! ### Part 3: Imprimitive characters via finite nonvanishing Euler factors on `0 < s.re` -/

/-- `χ` is induced by `χ₀` if `idealChar χ` vanishes on a finite set `S` of nonzero prime ideals
of `O` and agrees with `idealChar χ₀` on every prime ideal outside `S`. -/
def IsInducedBy (χ χ₀ : Character) : Prop :=
  ∃ S : Finset (HeightOneSpectrum O),
    (∀ v ∈ S, idealChar χ v.asIdeal = 0) ∧
    (∀ v ∉ S, idealChar χ v.asIdeal = idealChar χ₀ v.asIdeal)

lemma IsInducedBy.refl (χ : Character) : IsInducedBy χ χ :=
  ⟨∅, fun _ h => (Finset.notMem_empty _ h).elim, fun _ _ => rfl⟩

lemma eulerFactor_ne_zero_of_re_pos (χ₀ : Character) (v : HeightOneSpectrum O)
    {s : ℂ} (hs : 0 < s.re) :
    1 - idealChar χ₀ v.asIdeal * (Ideal.absNorm v.asIdeal : ℂ) ^ (-s) ≠ 0 := by
  intro h
  have heq : idealChar χ₀ v.asIdeal * (Ideal.absNorm v.asIdeal : ℂ) ^ (-s) = 1 :=
    (sub_eq_zero.mp h).symm
  have hnorm1 : ‖idealChar χ₀ v.asIdeal * (Ideal.absNorm v.asIdeal : ℂ) ^ (-s)‖ = 1 := by
    rw [heq, norm_one]
  have hn : 1 < Ideal.absNorm v.asIdeal := one_lt_absNorm_of_heightOne K v
  have hlt1 : (Ideal.absNorm v.asIdeal : ℝ) ^ (-s.re) < 1 := by
    rw [Real.rpow_neg (Nat.cast_nonneg _), inv_lt_one_iff₀]
    exact Or.inr (Real.one_lt_rpow (by exact_mod_cast hn) hs)
  have hle : ‖idealChar χ₀ v.asIdeal * (Ideal.absNorm v.asIdeal : ℂ) ^ (-s)‖ < 1 := by
    rw [norm_mul, Complex.norm_natCast_cpow_of_pos (by omega), Complex.neg_re]
    calc ‖idealChar χ₀ v.asIdeal‖ * (Ideal.absNorm v.asIdeal : ℝ) ^ (-s.re)
        ≤ 1 * (Ideal.absNorm v.asIdeal : ℝ) ^ (-s.re) :=
          mul_le_mul_of_nonneg_right (norm_idealChar_le_one χ₀ v.asIdeal)
            (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      _ < 1 := by linarith
  linarith

/-- On `1 < s.re`, an imprimitive character `χ` induced by `χ₀` (vanishing on a finite set `S`
of primes) differs from `LFunction χ₀ s` by the finite Euler factor over `S`. -/
lemma LFunction_eq_eulerFactor_mul_of_re_gt_one {χ χ₀ : Character}
    {S : Finset (HeightOneSpectrum O)}
    (hS0 : ∀ v ∈ S, idealChar χ v.asIdeal = 0)
    (hS1 : ∀ v ∉ S, idealChar χ v.asIdeal = idealChar χ₀ v.asIdeal)
    {s : ℂ} (hs : 1 < s.re) :
    LFunction χ s =
      (∏ v ∈ S, (1 - idealChar χ₀ v.asIdeal * (Ideal.absNorm v.asIdeal : ℂ) ^ (-s))) *
        LFunction χ₀ s := by
  classical
  have hpχ := hasProd_LFunction χ hs
  have hpχ₀ := hasProd_LFunction χ₀ hs
  let fS : HeightOneSpectrum O → ℂ := fun v =>
    if v ∈ S then (1 - idealChar χ₀ v.asIdeal * (Ideal.absNorm v.asIdeal : ℂ) ^ (-s))⁻¹ else 1
  have hfinS : HasProd fS
      (∏ v ∈ S, (1 - idealChar χ₀ v.asIdeal * (Ideal.absNorm v.asIdeal : ℂ) ^ (-s))⁻¹) := by
    change Tendsto (fun T : Finset (HeightOneSpectrum O) => ∏ v ∈ T, fS v) atTop
      (𝓝 (∏ v ∈ S, (1 - idealChar χ₀ v.asIdeal * (Ideal.absNorm v.asIdeal : ℂ) ^ (-s))⁻¹))
    refine tendsto_nhds.mpr fun U hU hmem => Filter.eventually_atTop.mpr ⟨S, fun T hT => ?_⟩
    have hprod_eq : (∏ v ∈ T, fS v) =
        ∏ v ∈ S, (1 - idealChar χ₀ v.asIdeal * (Ideal.absNorm v.asIdeal : ℂ) ^ (-s))⁻¹ := by
      rw [← Finset.prod_subset hT]
      · exact Finset.prod_congr rfl fun v hv => by simp [fS, hv]
      · intro v _ hvnot; simp [fS, hvnot]
    dsimp only
    rw [hprod_eq]
    exact hmem
  have hmul : HasProd (fun v : HeightOneSpectrum O =>
      fS v * (1 - idealChar χ v.asIdeal * (Ideal.absNorm v.asIdeal : ℂ) ^ (-s))⁻¹)
      ((∏ v ∈ S, (1 - idealChar χ₀ v.asIdeal * (Ideal.absNorm v.asIdeal : ℂ) ^ (-s))⁻¹) *
        LFunction χ s) :=
    hfinS.mul hpχ
  have hcongr : (fun v : HeightOneSpectrum O =>
      fS v * (1 - idealChar χ v.asIdeal * (Ideal.absNorm v.asIdeal : ℂ) ^ (-s))⁻¹) =
      fun v : HeightOneSpectrum O =>
        (1 - idealChar χ₀ v.asIdeal * (Ideal.absNorm v.asIdeal : ℂ) ^ (-s))⁻¹ := by
    ext v
    by_cases hv : v ∈ S
    · simp [fS, hv, hS0 v hv]
    · simp [fS, hv, hS1 v hv]
  rw [hcongr] at hmul
  have hEq := hmul.unique hpχ₀
  have hprod_ne : (∏ v ∈ S,
      (1 - idealChar χ₀ v.asIdeal * (Ideal.absNorm v.asIdeal : ℂ) ^ (-s))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun v _ =>
      eulerFactor_ne_zero_of_re_pos χ₀ v (by linarith)
  rw [Finset.prod_inv_distrib] at hEq
  calc LFunction χ s
      = (∏ v ∈ S, (1 - idealChar χ₀ v.asIdeal * (Ideal.absNorm v.asIdeal : ℂ) ^ (-s))) *
          ((∏ v ∈ S, (1 - idealChar χ₀ v.asIdeal * (Ideal.absNorm v.asIdeal : ℂ) ^ (-s)))⁻¹ *
            LFunction χ s) := by
          rw [← mul_assoc, mul_inv_cancel₀ hprod_ne, one_mul]
    _ = (∏ v ∈ S, (1 - idealChar χ₀ v.asIdeal * (Ideal.absNorm v.asIdeal : ℂ) ^ (-s))) *
          LFunction χ₀ s := by rw [hEq]

/-- Identity-theorem extension of the Euler-factor relation between an imprimitive character
`χ` and its inducing character `χ₀` to ALL of `ℂ \ {1}`. -/
theorem LFunctionCont_eq_eulerFactor_mul_of_isInducedBy {χ χ₀ : Character}
    {S : Finset (HeightOneSpectrum O)}
    (hS0 : ∀ v ∈ S, idealChar χ v.asIdeal = 0)
    (hS1 : ∀ v ∉ S, idealChar χ v.asIdeal = idealChar χ₀ v.asIdeal)
    {s : ℂ} (hs : s ≠ 1) :
    LFunctionCont χ s =
      (∏ v ∈ S, (1 - idealChar χ₀ v.asIdeal * (Ideal.absNorm v.asIdeal : ℂ) ^ (-s))) *
        LFunctionCont χ₀ s := by
  let F : ℂ → ℂ := fun z =>
    (∏ v ∈ S, (1 - idealChar χ₀ v.asIdeal * (Ideal.absNorm v.asIdeal : ℂ) ^ (-z))) *
      LFunctionCont χ₀ z
  have hU : IsOpen (({1} : Set ℂ)ᶜ) := isOpen_compl_singleton
  have hconn : IsPreconnected (({1} : Set ℂ)ᶜ) :=
    ((Set.finite_singleton (1 : ℂ)).countable.isConnected_compl_of_one_lt_rank
      (by rw [Complex.rank_real_complex]; norm_num)).isPreconnected
  have hdiffF : DifferentiableOn ℂ F ({1} : Set ℂ)ᶜ := by
    intro z hz
    have hprod : DifferentiableAt ℂ (fun w : ℂ =>
        ∏ v ∈ S, (1 - idealChar χ₀ v.asIdeal * (Ideal.absNorm v.asIdeal : ℂ) ^ (-w))) z := by
      refine DifferentiableAt.fun_finsetProd fun v _ => ?_
      have hne : (Ideal.absNorm v.asIdeal : ℂ) ≠ 0 := by
        have := one_lt_absNorm_of_heightOne K v
        exact Nat.cast_ne_zero.mpr (by omega)
      have hcpow : DifferentiableAt ℂ (fun w : ℂ => (Ideal.absNorm v.asIdeal : ℂ) ^ (-w)) z :=
        differentiableAt_id.neg.const_cpow (Or.inl hne)
      exact (differentiableAt_const (1 : ℂ)).sub ((differentiableAt_const _).mul hcpow)
    exact (hprod.mul (differentiableAt_LFunctionCont χ₀ hz)).differentiableWithinAt
  have h2 : (2 : ℂ) ∈ ({1} : Set ℂ)ᶜ := by norm_num
  have hEqOn : Set.EqOn (LFunctionCont χ) F ({1} : Set ℂ)ᶜ := by
    refine ((differentiableOn_LFunctionCont χ).analyticOnNhd
      hU).eqOn_of_preconnected_of_eventuallyEq (hdiffF.analyticOnNhd hU) hconn h2 ?_
    have hopen : IsOpen {z : ℂ | 1 < z.re} := isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [hopen.mem_nhds (by norm_num : (1 : ℝ) < (2 : ℂ).re)] with z hz
    have hz0 : z ≠ 0 := by intro h; subst h; simp at hz; linarith
    simp only [F, LFunctionCont_eq_of_ne_zero χ hz0, LFunctionCont_eq_of_ne_zero χ₀ hz0]
    exact LFunction_eq_eulerFactor_mul_of_re_gt_one hS0 hS1 hz
  exact hEqOn hs

/-- Nonvanishing transfers from an inducing character `χ₀` to any imprimitive `χ` induced by `χ₀`
everywhere on `{s : ℂ | 0 < s.re ∧ s ≠ 1}`. -/
theorem LFunction_ne_zero_of_isInducedBy {χ χ₀ : Character} (hind : IsInducedBy χ χ₀)
    {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) (h0 : LFunctionCont χ₀ s ≠ 0) :
    LFunction χ s ≠ 0 := by
  rcases hind with ⟨S, hS0, hS1⟩
  have hs0 : s ≠ 0 := by intro h; subst h; simp at hs
  rw [← LFunctionCont_eq_of_ne_zero χ hs0,
    LFunctionCont_eq_eulerFactor_mul_of_isInducedBy hS0 hS1 hs1]
  refine mul_ne_zero ?_ h0
  exact Finset.prod_ne_zero_iff.mpr fun v _ => eulerFactor_ne_zero_of_re_pos χ₀ v hs

/-! ### Part 4: Master Layer A theorem & unconditional `d = 1` principal discharge -/

/-- Named Layer A ↔ Layer B interface: `χ` is induced by one of a finite family of Hecke
characters `chars : Fin deg → Character` whose `L`-functions factor `NumberField.dedekindZeta L`
on `1 < s.re`. -/
structure HasDedekindFactorization (χ : Character) (L : Type*) [Field L] [NumberField L] where
  deg : ℕ
  chars : Fin deg → Character
  mem_chars : ∃ i : Fin deg, IsInducedBy χ (chars i)
  euler_eq : ∀ s : ℂ, 1 < s.re →
    NumberField.dedekindZeta L s = ∏ i : Fin deg, LFunction (chars i) s

/-- **Master Layer A theorem**: if `χ` sits in a Dedekind zeta factorization of a number field
`L`, and `ERH.ExtendedRiemannHypothesis L` holds, then `LFunction χ s ≠ 0` for EVERY `s : ℂ`
with `1 / 2 < s.re` and `s ≠ 1` (upgrading the unconditional `7 / 8` zero-free strip all the way
to `1 / 2`, including the boundary line `Re s = 1, s ≠ 1` and all imprimitive characters!). -/
theorem LFunction_ne_zero_of_ERH_of_factorization {χ : Character}
    {L : Type*} [Field L] [NumberField L]
    (hfac : HasDedekindFactorization χ L)
    (hERH : ERH.ExtendedRiemannHypothesis L)
    {s : ℂ} (hs : (1 / 2 : ℝ) < s.re) (hs1 : s ≠ 1) :
    LFunction χ s ≠ 0 := by
  let Z : ℂ → ℂ := fun z => ∏ i : Fin hfac.deg, LFunctionCont (hfac.chars i) z
  have hZ : ERH.IsDedekindZeta L Z := by
    refine ⟨?_, fun z hz => ?_⟩
    · intro z hz
      have hd : DifferentiableAt ℂ Z z :=
        DifferentiableAt.fun_finsetProd fun i _ => differentiableAt_LFunctionCont (hfac.chars i) hz
      exact hd.differentiableWithinAt
    · have hz0 : z ≠ 0 := by intro h; subst h; simp at hz; linarith
      rw [hfac.euler_eq z hz]
      refine Finset.prod_congr rfl fun i _ => LFunctionCont_eq_of_ne_zero (hfac.chars i) hz0
  have hZs : Z s ≠ 0 := isDedekindZeta_ne_zero_of_ERH L hERH hZ hs hs1
  rcases hfac.mem_chars with ⟨i, hind⟩
  have hi : LFunctionCont (hfac.chars i) s ≠ 0 := by
    intro hzero
    apply hZs
    exact Finset.prod_eq_zero (Finset.mem_univ i) hzero
  exact LFunction_ne_zero_of_isInducedBy hind (by linarith) hs1 hi

/-- Every principal Hecke character (`χ.residue = 1`, of arbitrary nonzero modulus `χ.modulus`)
is induced by `trivCharacter`. -/
theorem isInducedBy_trivCharacter (χ : Character) (hχ : χ.residue = 1) :
    IsInducedBy χ trivCharacter := by
  classical
  let S : Finset (HeightOneSpectrum O) :=
    (normalizedFactors χ.modulus).toFinset.attach.image fun ⟨P, hP⟩ =>
      let hpr := prime_of_normalized_factor P (Multiset.mem_toFinset.mp hP)
      ⟨P, Ideal.isPrime_of_prime hpr, hpr.ne_zero⟩
  refine ⟨S, fun v hv => ?_, fun v hv => ?_⟩
  · set g := Submodule.IsPrincipal.generator v.asIdeal
    have hg : Ideal.span ({g} : Set O) = v.asIdeal :=
      Submodule.IsPrincipal.span_singleton_generator v.asIdeal
    have hg0 : g ≠ 0 := fun h => v.ne_bot (by rw [← hg, h, Ideal.span_singleton_zero])
    rw [← hg, idealChar_span_singleton χ hg0]
    simp only [elementCoeff, hχ]
    have hmem : v.asIdeal ∈ normalizedFactors χ.modulus := by
      simp only [S, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists] at hv
      rcases hv with ⟨P, hP, hEq⟩
      have hPeq : P = v.asIdeal := congrArg HeightOneSpectrum.asIdeal hEq
      exact hPeq ▸ Multiset.mem_toFinset.mp hP
    have hdvd : v.asIdeal ∣ χ.modulus := dvd_of_mem_normalizedFactors hmem
    have hle : χ.modulus ≤ v.asIdeal := Ideal.dvd_iff_le.mp hdvd
    have hnu : ¬ IsUnit (Ideal.Quotient.mk χ.modulus g) := by
      rintro ⟨u, hu⟩
      obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (u⁻¹ : (O ⧸ χ.modulus)ˣ).val
      have h1 : Ideal.Quotient.mk χ.modulus (a * g - 1) = 0 := by
        rw [map_sub, map_mul, map_one, ha, ← hu, Units.inv_mul, sub_self]
      have hsub_mem : a * g - 1 ∈ χ.modulus := Ideal.Quotient.eq_zero_iff_mem.mp h1
      have hsub_v : a * g - 1 ∈ v.asIdeal := hle hsub_mem
      have hag_v : a * g ∈ v.asIdeal := by
        rw [← hg]
        exact Ideal.mul_mem_left _ a (Ideal.subset_span (Set.mem_singleton g))
      have h1_v : (1 : O) ∈ v.asIdeal := by
        have := v.asIdeal.sub_mem hag_v hsub_v
        simpa using this
      exact v.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h1_v isUnit_one)
    exact MulChar.map_nonunit _ hnu
  · set g := Submodule.IsPrincipal.generator v.asIdeal
    have hg : Ideal.span ({g} : Set O) = v.asIdeal :=
      Submodule.IsPrincipal.span_singleton_generator v.asIdeal
    have hg0 : g ≠ 0 := fun h => v.ne_bot (by rw [← hg, h, Ideal.span_singleton_zero])
    rw [← hg, idealChar_span_singleton χ hg0, idealChar_trivCharacter]
    simp only [hg, v.ne_bot, ↓reduceIte, elementCoeff, hχ]
    have hnotmem : v.asIdeal ∉ normalizedFactors χ.modulus := by
      intro hmem
      apply hv
      simp only [S, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
      exact ⟨v.asIdeal, Multiset.mem_toFinset.mpr hmem, rfl⟩
    have hndvd : ¬ (v.asIdeal ∣ χ.modulus) := by
      intro hdvd
      have := UniqueFactorizationMonoid.exists_mem_normalizedFactors_of_dvd χ.modulus_ne_bot
        v.prime.irreducible hdvd
      rcases this with ⟨P, hP, hassoc⟩
      have hPeq : P = v.asIdeal := (associated_iff_eq.mp hassoc).symm
      exact hnotmem (hPeq ▸ hP)
    have hnle : ¬ (χ.modulus ≤ v.asIdeal) := fun h => hndvd (Ideal.dvd_iff_le.mpr h)
    have hmax : v.asIdeal.IsMaximal := v.isPrime.isMaximal v.ne_bot
    have hsup : v.asIdeal ⊔ χ.modulus = ⊤ := by
      by_contra hne
      have heq := hmax.eq_of_le hne le_sup_left
      exact hnle (heq ▸ le_sup_right)
    have h1mem : (1 : O) ∈ v.asIdeal ⊔ χ.modulus := by rw [hsup]; trivial
    rcases Submodule.mem_sup.mp h1mem with ⟨x, hx, y, hy, hxy⟩
    rw [← hg, Ideal.mem_span_singleton] at hx
    rcases hx with ⟨a, rfl⟩
    have hu : IsUnit (Ideal.Quotient.mk χ.modulus g) := by
      refine isUnit_iff_exists_inv.mpr ⟨Ideal.Quotient.mk χ.modulus a, ?_⟩
      rw [← map_mul]
      have hdiff : g * a - 1 = -y := by linear_combination hxy
      have : Ideal.Quotient.mk χ.modulus (g * a) = Ideal.Quotient.mk χ.modulus 1 := by
        rw [Ideal.Quotient.eq, hdiff]
        exact χ.modulus.neg_mem hy
      simpa using this
    exact MulChar.one_apply hu

/-- Unconditional `d = 1` factorization for every principal Hecke character of `K = ℚ(ζ₃)`. -/
def hasDedekindFactorization_principal (χ : Character) (hχ : χ.residue = 1) :
    HasDedekindFactorization χ K where
  deg := 1
  chars := fun _ => trivCharacter
  mem_chars := ⟨0, isInducedBy_trivCharacter χ hχ⟩
  euler_eq := fun s hs => by
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.prod_singleton]
    exact (LFunction_trivCharacter_eq_dedekindZeta hs).symm

/-- **Unconditional `d = 1` ERH discharge**: assuming `ERH.ExtendedRiemannHypothesis K`
(verbatim), EVERY principal Hecke character `χ` of `K = ℚ(ζ₃)` (of ANY nonzero modulus!) has
`LFunction χ s ≠ 0` for all `s : ℂ` with `1 / 2 < s.re` and `s ≠ 1`. -/
theorem LFunction_ne_zero_of_ERH_principal (hERH : ERH.ExtendedRiemannHypothesis K)
    (χ : Character) (hχ : χ.residue = 1) {s : ℂ} (hs : (1 / 2 : ℝ) < s.re) (hs1 : s ≠ 1) :
    LFunction χ s ≠ 0 :=
  LFunction_ne_zero_of_ERH_of_factorization (hasDedekindFactorization_principal χ hχ) hERH hs hs1

end

end HeckeOnERH

