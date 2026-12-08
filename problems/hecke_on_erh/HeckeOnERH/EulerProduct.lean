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
import HeckeOnERH.EisensteinPID
import Mathlib.NumberTheory.EulerProduct.ExpLog
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.NumberTheory.LSeries.SumCoeff
import Mathlib.NumberTheory.NumberField.DedekindZeta

/-!
# Ideal Euler Products and `Re s ≥ 1` Nonvanishing for Dedekind Zeta Functions

This module proves, for any number field `F`:
1. Absolute convergence of `NumberField.dedekindZeta F s` on `1 < s.re` as a sum over integral
   ideals of `𝓞 F` (`hasSum_dedekindZeta_ideals`).
2. The general Dedekind-domain ideal Euler product (`hasProd_ideal_eulerProduct`) and its
   logarithmic exponential form (`exp_tsum_ideal_eulerProduct`) for any completely multiplicative
   norm-summable ideal function `f : Ideal (𝓞 F) →*₀ ℂ`.
3. Nonvanishing of `NumberField.dedekindZeta F s` on `1 < s.re`, and the de la Vallée-Poussin
   3-4-1 boundary nonvanishing theorem `isDedekindZeta_ne_zero_of_one_le_re` for any holomorphic
   continuation `Z` of `NumberField.dedekindZeta F` on `{1}ᶜ`: `Z s ≠ 0` for all `1 ≤ s.re`
   with `s ≠ 1`.
4. Instantiations to Hecke L-functions `OAI.SevenEighths.HeckeFamily.LFunction χ` on `K = ℚ(ζ₃)`:
   `hasProd_LFunction`, `exp_tsum_LFunction`, and `LFunction_ne_zero_of_one_lt_re`.
-/

namespace HeckeOnERH

open Complex Filter Ideal IsDedekindDomain NumberField UniqueFactorizationMonoid
open OAI.SevenEighths.HeckeFamily
open scoped BigOperators Topology

noncomputable section

/-! ### Part 1: Absolute convergence of ideal Dirichlet series over any number field -/

section NumberFieldSeries

variable (F : Type*) [Field F] [NumberField F]

lemma one_lt_absNorm_of_heightOne (v : HeightOneSpectrum (𝓞 F)) :
    1 < Ideal.absNorm v.asIdeal := by
  have h0 : Ideal.absNorm v.asIdeal ≠ 0 := by
    rw [ne_eq, Ideal.absNorm_eq_zero_iff]
    exact v.ne_bot
  have h1 : Ideal.absNorm v.asIdeal ≠ 1 := by
    rw [ne_eq, Ideal.absNorm_eq_one_iff]
    exact v.isPrime.ne_top
  omega

lemma lSeriesSummable_dedekindZeta {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (fun n : ℕ => (Nat.card {I : Ideal (𝓞 F) // Ideal.absNorm I = n} : ℂ)) s := by
  have hlim : Tendsto
      (fun n : ℕ => (∑ k ∈ Finset.Icc 1 n,
        (Nat.card {I : Ideal (𝓞 F) // Ideal.absNorm I = k} : ℝ)) / (n : ℝ))
      atTop (𝓝 (NumberField.dedekindZeta_residue F)) := by
    refine ((Ideal.tendsto_norm_le_div_atTop₀ F).comp tendsto_natCast_atTop_atTop).congr fun n => ?_
    simp only [Function.comp_apply, Nat.cast_le, ← Nat.cast_sum]
    congr 2
    rw [← add_left_inj 1, ← Ideal.card_norm_le_eq_card_norm_le_add_one,
      show Finset.Icc 1 n = Finset.Ioc 0 n from Finset.Icc_succ_left_eq_Ioc _ _,
      show 1 = Nat.card {I : Ideal (𝓞 F) // Ideal.absNorm I = 0} by
        simp [Ideal.absNorm_eq_zero_iff],
      Finset.sum_Ioc_add_eq_sum_Icc n.zero_le,
      ← Finset.card_preimage_eq_sum_card_image_eq
        (fun k _ => Ideal.finite_setOfPred_absNorm_eq k)]
    simp [Set.coe_eq_subtype]
  have hO : (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n,
      (Nat.card {I : Ideal (𝓞 F) // Ideal.absNorm I = k} : ℝ)) =O[atTop]
      fun n : ℕ => (n : ℝ) ^ (1 : ℝ) := by
    have h1 := hlim.isBigO_one ℝ
    have hmul := h1.mul (Asymptotics.isBigO_refl (fun n : ℕ => (n : ℝ)) atTop)
    refine hmul.congr' ?_ (Filter.Eventually.of_forall fun n => by simp)
    filter_upwards [Filter.eventually_ne_atTop 0] with n hn
    have hnr : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    simp [div_mul_cancel₀ _ hnr]
  have hS := LSeriesSummable_of_sum_norm_bigO_and_nonneg hO (fun _ => Nat.cast_nonneg _)
    zero_le_one hs
  simpa using hS

/-- Absolute convergence of `∑_{I ≠ ⊥} N(I)^{-σ}` for any number field `F` and `σ > 1`. -/
theorem summable_absNorm_rpow {σ : ℝ} (hσ : 1 < σ) :
    Summable (fun I : Ideal (𝓞 F) =>
      if I = ⊥ then (0 : ℝ) else (Ideal.absNorm I : ℝ) ^ (-σ)) := by
  classical
  have hS := lSeriesSummable_dedekindZeta F (s := (σ : ℂ)) (by simpa using hσ)
  have hnorm : Summable (fun n : ℕ =>
      ‖LSeries.term (fun m : ℕ =>
        (Nat.card {I : Ideal (𝓞 F) // Ideal.absNorm I = m} : ℂ)) (σ : ℂ) n‖) :=
    hS.norm
  have hnat : Summable (fun n : ℕ =>
      if n = 0 then (0 : ℝ)
      else (Nat.card {I : Ideal (𝓞 F) // Ideal.absNorm I = n} : ℝ) * (n : ℝ) ^ (-σ)) := by
    refine hnorm.congr fun n => ?_
    by_cases hn : n = 0
    · simp [LSeries.term, hn]
    · simp only [LSeries.term, hn, ↓reduceIte, norm_div, Complex.norm_natCast]
      have hpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      rw [Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn)]
      simp only [Complex.ofReal_re, div_eq_mul_inv, Real.rpow_neg hpos.le]
  let f : Ideal (𝓞 F) → ℝ := fun I => if I = ⊥ then 0 else (Ideal.absNorm I : ℝ) ^ (-σ)
  let g : ℕ → ℝ := fun n =>
    if n = 0 then 0
    else (Nat.card {I : Ideal (𝓞 F) // Ideal.absNorm I = n} : ℝ) * (n : ℝ) ^ (-σ)
  have hfib : ∀ n : ℕ,
      HasSum (fun I : {I : Ideal (𝓞 F) // Ideal.absNorm I = n} => f I.1) (g n) := by
    intro n
    have hfin : Finite {I : Ideal (𝓞 F) // Ideal.absNorm I = n} :=
      Ideal.finite_setOfPred_absNorm_eq n
    let : Fintype {I : Ideal (𝓞 F) // Ideal.absNorm I = n} := Fintype.ofFinite _
    by_cases hn : n = 0
    · subst hn
      have hz : ∀ I : {I : Ideal (𝓞 F) // Ideal.absNorm I = 0}, f I.1 = 0 := by
        rintro ⟨I, hI⟩
        have hbot : I = ⊥ := Ideal.absNorm_eq_zero_iff.mp hI
        simp [f, hbot]
      simp [g, hz, hasSum_zero]
    · have hc : ∀ I : {I : Ideal (𝓞 F) // Ideal.absNorm I = n}, f I.1 = (n : ℝ) ^ (-σ) := by
        rintro ⟨I, hI⟩
        have hne : I ≠ ⊥ := fun h => hn (by rw [← hI, h, Ideal.absNorm_bot])
        simp [f, hne, hI]
      simp_rw [hc]
      have hsfin := hasSum_fintype (fun _ : {I : Ideal (𝓞 F) // Ideal.absNorm I = n} =>
        (n : ℝ) ^ (-σ))
      convert hsfin using 1
      simp [g, hn, Nat.card_eq_fintype_card]
  have hsigma : Summable (fun p : Sigma (fun n : ℕ =>
      {I : Ideal (𝓞 F) // Ideal.absNorm I = n}) => f p.2.1) := by
    have hnn : ∀ p : Sigma (fun n : ℕ =>
        {I : Ideal (𝓞 F) // Ideal.absNorm I = n}), 0 ≤ f p.2.1 := by
      rintro ⟨_, ⟨I, _⟩⟩
      by_cases hI : I = ⊥
      · simp [f, hI]
      · simp only [f, hI, ↓reduceIte]
        exact Real.rpow_nonneg (Nat.cast_nonneg _) _
    rw [summable_sigma_of_nonneg hnn]
    refine ⟨fun n => (hfib n).summable, ?_⟩
    simpa only [fun n => (hfib n).tsum_eq] using hnat
  let eSig : Sigma (fun n : ℕ => {I : Ideal (𝓞 F) // Ideal.absNorm I = n}) ≃ Ideal (𝓞 F) :=
    Equiv.sigmaFiberEquiv Ideal.absNorm
  exact eSig.summable_iff.mp hsigma

/-- The `MonoidWithZeroHom` `I ↦ N(I)^{-s}` on `Ideal (𝓞 F)` (zero on `⊥`). -/
def absNormCpow (s : ℂ) : Ideal (𝓞 F) →*₀ ℂ where
  toFun I := open scoped Classical in if I = ⊥ then 0 else (Ideal.absNorm I : ℂ) ^ (-s)
  map_zero' := by classical simp
  map_one' := by classical simp [Ideal.absNorm_top]
  map_mul' I J := by
    classical
    by_cases hI : I = ⊥
    · subst hI; simp
    by_cases hJ : J = ⊥
    · subst hJ; simp
    have hIJ : I * J ≠ ⊥ := mul_ne_zero hI hJ
    simp only [hI, hJ, hIJ, ↓reduceIte, map_mul, Nat.cast_mul]
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_natCast]
    exact Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _) (-s)

lemma norm_absNormCpow (s : ℂ) (I : Ideal (𝓞 F)) :
    ‖absNormCpow F s I‖ = if I = ⊥ then 0 else (Ideal.absNorm I : ℝ) ^ (-s.re) := by
  classical
  by_cases hI : I = ⊥
  · simp [absNormCpow, hI]
  · simp only [absNormCpow, MonoidWithZeroHom.coe_mk, ZeroHom.coe_mk, hI, ↓reduceIte]
    have hpos : 0 < Ideal.absNorm I :=
      Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hI)
    rw [Complex.norm_natCast_cpow_of_pos hpos, Complex.neg_re]

lemma summable_norm_absNormCpow {s : ℂ} (hs : 1 < s.re) :
    Summable (fun I : Ideal (𝓞 F) => ‖absNormCpow F s I‖) := by
  simpa only [norm_absNormCpow] using summable_absNorm_rpow F hs

/-- `NumberField.dedekindZeta F s` is the ideal Dirichlet series `∑' I, absNormCpow F s I` for
all `1 < s.re`. -/
theorem hasSum_dedekindZeta_ideals {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun I : Ideal (𝓞 F) => absNormCpow F s I) (NumberField.dedekindZeta F s) := by
  classical
  have hS := lSeriesSummable_dedekindZeta F hs
  have hnat : HasSum (fun n : ℕ =>
      LSeries.term (fun m : ℕ =>
        (Nat.card {I : Ideal (𝓞 F) // Ideal.absNorm I = m} : ℂ)) s n)
      (NumberField.dedekindZeta F s) := hS.hasSum
  have hfib : ∀ n : ℕ, HasSum (fun I : {I : Ideal (𝓞 F) // Ideal.absNorm I = n} =>
      absNormCpow F s I.1)
      (LSeries.term (fun m : ℕ =>
        (Nat.card {I : Ideal (𝓞 F) // Ideal.absNorm I = m} : ℂ)) s n) := by
    intro n
    have hfin : Finite {I : Ideal (𝓞 F) // Ideal.absNorm I = n} :=
      Ideal.finite_setOfPred_absNorm_eq n
    let : Fintype {I : Ideal (𝓞 F) // Ideal.absNorm I = n} := Fintype.ofFinite _
    by_cases hn : n = 0
    · subst hn
      have hz : ∀ I : {I : Ideal (𝓞 F) // Ideal.absNorm I = 0}, absNormCpow F s I.1 = 0 := by
        rintro ⟨I, hI⟩
        have hbot : I = ⊥ := Ideal.absNorm_eq_zero_iff.mp hI
        simp [absNormCpow, hbot]
      simp [LSeries.term, hz, hasSum_zero]
    · have hc : ∀ I : {I : Ideal (𝓞 F) // Ideal.absNorm I = n},
          absNormCpow F s I.1 = (n : ℂ) ^ (-s) := by
        rintro ⟨I, hI⟩
        have hne : I ≠ ⊥ := fun h => hn (by rw [← hI, h, Ideal.absNorm_bot])
        simp [absNormCpow, hne, hI]
      simp_rw [hc]
      have hsfin := hasSum_fintype (fun _ : {I : Ideal (𝓞 F) // Ideal.absNorm I = n} =>
        (n : ℂ) ^ (-s))
      convert hsfin using 1
      simp only [LSeries.term, hn, ↓reduceIte, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        Nat.card_eq_fintype_card, Complex.cpow_neg, div_eq_mul_inv]
  have hsum_all : Summable (fun I : Ideal (𝓞 F) => absNormCpow F s I) :=
    (summable_norm_absNormCpow F hs).of_norm
  let eSig : Sigma (fun n : ℕ => {I : Ideal (𝓞 F) // Ideal.absNorm I = n}) ≃ Ideal (𝓞 F) :=
    Equiv.sigmaFiberEquiv Ideal.absNorm
  have hsum_sig : Summable (fun p : Sigma (fun n : ℕ =>
      {I : Ideal (𝓞 F) // Ideal.absNorm I = n}) => absNormCpow F s p.2.1) :=
    eSig.summable_iff.mpr hsum_all
  have hhs_sig : HasSum (fun p : Sigma (fun n : ℕ =>
      {I : Ideal (𝓞 F) // Ideal.absNorm I = n}) => absNormCpow F s p.2.1)
      (NumberField.dedekindZeta F s) := by
    have h := hsum_sig.hasSum
    have h2 : HasSum (fun n : ℕ =>
        ∑' I : {I : Ideal (𝓞 F) // Ideal.absNorm I = n}, absNormCpow F s I.1)
        (∑' p : Sigma (fun n : ℕ => {I : Ideal (𝓞 F) // Ideal.absNorm I = n}),
          absNormCpow F s p.2.1) :=
      h.sigma fun n => (hfib n).summable.hasSum
    have heq_fn : (fun n : ℕ =>
        ∑' I : {I : Ideal (𝓞 F) // Ideal.absNorm I = n}, absNormCpow F s I.1) =
        (fun n : ℕ => LSeries.term (fun m : ℕ =>
          (Nat.card {I : Ideal (𝓞 F) // Ideal.absNorm I = m} : ℂ)) s n) :=
      funext fun n => (hfib n).tsum_eq
    rw [heq_fn] at h2
    rw [h2.unique hnat] at h
    exact h
  exact eSig.hasSum_iff.mp hhs_sig

theorem dedekindZeta_eq_tsum_ideals {s : ℂ} (hs : 1 < s.re) :
    NumberField.dedekindZeta F s = ∑' I : Ideal (𝓞 F), absNormCpow F s I :=
  (hasSum_dedekindZeta_ideals F hs).tsum_eq.symm

end NumberFieldSeries

/-! ### Part 2: General Dedekind-domain ideal Euler product -/

section IdealEulerProduct

variable {F : Type*} [Field F] [NumberField F]

lemma heightOne_pow_injective (v : HeightOneSpectrum (𝓞 F)) :
    Function.Injective (fun n : ℕ => v.asIdeal ^ n) := by
  intro m n hmn
  have h1 := congrArg (fun I => Multiset.count v.asIdeal (normalizedFactors I)) hmn
  have hnorm : ∀ k : ℕ, normalizedFactors (v.asIdeal ^ k) = Multiset.replicate k v.asIdeal := by
    intro k
    rw [normalizedFactors_pow, normalizedFactors_irreducible v.prime.irreducible, normalize_eq,
      Multiset.nsmul_singleton]
  simp only [hnorm, Multiset.count_replicate_self] at h1
  exact h1

lemma norm_lt_one_of_summable_ideal {f : Ideal (𝓞 F) →*₀ ℂ}
    (hsum : Summable (fun I : Ideal (𝓞 F) => ‖f I‖)) (v : HeightOneSpectrum (𝓞 F)) :
    ‖f v.asIdeal‖ < 1 := by
  refine summable_geometric_iff_norm_lt_one.mp ?_
  have h1 : Summable (fun n : ℕ => ‖f v.asIdeal ^ n‖) := by
    have h0 : Summable (fun n : ℕ => ‖f (v.asIdeal ^ n)‖) :=
      hsum.comp_injective (heightOne_pow_injective v)
    simpa only [map_pow] using h0
  exact h1.of_norm

/-- Nonzero ideals whose prime ideal factors lie in `S : Finset (HeightOneSpectrum (𝓞 F))`. -/
def factoredIdeals (S : Finset (HeightOneSpectrum (𝓞 F))) : Set (Ideal (𝓞 F)) :=
  {I | I ≠ ⊥ ∧ ∀ P ∈ normalizedFactors I, ∃ v ∈ S, v.asIdeal = P}

lemma mem_factoredIdeals_empty {I : Ideal (𝓞 F)} :
    I ∈ factoredIdeals (∅ : Finset (HeightOneSpectrum (𝓞 F))) ↔ I = ⊤ := by
  constructor
  · rintro ⟨hI, hfac⟩
    have hempty : normalizedFactors I = 0 := by
      rw [Multiset.eq_zero_iff_forall_notMem]
      intro P hP
      obtain ⟨v, hv, _⟩ := hfac P hP
      exact Finset.notMem_empty v hv
    rw [← Ideal.prod_normalizedFactors_eq_self hI, hempty, Multiset.prod_zero, Ideal.one_eq_top]
  · rintro rfl
    refine ⟨top_ne_bot, fun P hP => ?_⟩
    rw [← Ideal.one_eq_top, normalizedFactors_one] at hP
    exact (Multiset.notMem_zero P hP).elim

lemma not_mem_normalizedFactors_of_factoredIdeals {S : Finset (HeightOneSpectrum (𝓞 F))}
    {v : HeightOneSpectrum (𝓞 F)} (hv : v ∉ S) {I : Ideal (𝓞 F)} (hI : I ∈ factoredIdeals S) :
    v.asIdeal ∉ normalizedFactors I := by
  intro hmem
  obtain ⟨w, hwS, hw⟩ := hI.2 v.asIdeal hmem
  exact hv (HeightOneSpectrum.ext hw ▸ hwS)

private lemma normalizedFactors_prod_of_primes (m : Multiset (Ideal (𝓞 F)))
    (hm : ∀ P ∈ m, Prime P) :
    normalizedFactors m.prod = m := by
  induction m using Multiset.induction with
  | empty => rw [Multiset.prod_zero, normalizedFactors_one]
  | cons P m ih =>
    have hP : Prime P := hm P (Multiset.mem_cons_self P m)
    have hm' : ∀ Q ∈ m, Prime Q := fun Q hQ => hm Q (Multiset.mem_cons_of_mem hQ)
    have hm_ne : m.prod ≠ 0 := by
      intro h0
      rcases Multiset.prod_eq_zero_iff.mp h0 with hmem
      exact (hm' 0 hmem).ne_zero rfl
    rw [Multiset.prod_cons, normalizedFactors_mul hP.ne_zero hm_ne,
      normalizedFactors_irreducible hP.irreducible, normalize_eq, ih hm', Multiset.singleton_add]

open scoped Classical in
/-- Splitting a `insert v S`-factored ideal into a power `v^n` and an `S`-factored ideal. -/
def equivProdNatFactoredIdeals {S : Finset (HeightOneSpectrum (𝓞 F))}
    {v : HeightOneSpectrum (𝓞 F)} (hv : v ∉ S) :
    (ℕ × factoredIdeals S) ≃ factoredIdeals (insert v S) where
  toFun p := ⟨v.asIdeal ^ p.1 * p.2.1, by
    refine ⟨mul_ne_zero (pow_ne_zero p.1 v.ne_bot) p.2.2.1, fun P hP => ?_⟩
    rw [normalizedFactors_mul (pow_ne_zero p.1 v.ne_bot) p.2.2.1, Multiset.mem_add] at hP
    rcases hP with hP | hP
    · rw [normalizedFactors_pow, normalizedFactors_irreducible v.prime.irreducible, normalize_eq,
        Multiset.nsmul_singleton, Multiset.mem_replicate] at hP
      exact ⟨v, Finset.mem_insert_self v S, hP.2.symm⟩
    · obtain ⟨w, hwS, hw⟩ := p.2.2.2 P hP
      exact ⟨w, Finset.mem_insert_of_mem hwS, hw⟩⟩
  invFun J :=
    let k := Multiset.count v.asIdeal (normalizedFactors J.1)
    let rem := (normalizedFactors J.1).filter (· ≠ v.asIdeal)
    (k, ⟨rem.prod, by
      have hpr : ∀ P ∈ rem, Prime P := fun P hP =>
        prime_of_normalized_factor P (Multiset.mem_of_mem_filter hP)
      have hrem_ne : rem.prod ≠ ⊥ := by
        intro hbot
        have h0 : rem.prod = 0 := hbot
        exact (hpr 0 (Multiset.prod_eq_zero_iff.mp h0)).ne_zero rfl
      have hfac_rem : normalizedFactors rem.prod = rem :=
        normalizedFactors_prod_of_primes rem hpr
      refine ⟨hrem_ne, fun P hP => ?_⟩
      rw [hfac_rem, Multiset.mem_filter] at hP
      obtain ⟨w, hw, hweq⟩ := J.2.2 P hP.1
      rcases Finset.mem_insert.mp hw with rfl | hwS
      · exact (hP.2 hweq.symm).elim
      · exact ⟨w, hwS, hweq⟩⟩)
  left_inv := by
    rintro ⟨n, ⟨I, hI⟩⟩
    have hvnot : v.asIdeal ∉ normalizedFactors I :=
      not_mem_normalizedFactors_of_factoredIdeals hv hI
    have hfac : normalizedFactors (v.asIdeal ^ n * I) =
        Multiset.replicate n v.asIdeal + normalizedFactors I := by
      rw [normalizedFactors_mul (pow_ne_zero n v.ne_bot) hI.1, normalizedFactors_pow,
        normalizedFactors_irreducible v.prime.irreducible, normalize_eq, Multiset.nsmul_singleton]
    apply Prod.ext
    · dsimp only
      rw [hfac, Multiset.count_add, Multiset.count_replicate_self,
        Multiset.count_eq_zero_of_notMem hvnot, add_zero]
    · apply Subtype.ext
      dsimp only
      rw [hfac, Multiset.filter_add]
      have h1 : (Multiset.replicate n v.asIdeal).filter (· ≠ v.asIdeal) = 0 := by
        rw [Multiset.filter_eq_nil]
        intro P hP
        simp [(Multiset.mem_replicate.mp hP).2]
      have h2 : (normalizedFactors I).filter (· ≠ v.asIdeal) = normalizedFactors I := by
        rw [Multiset.filter_eq_self]
        intro P hP hEq
        exact hvnot (hEq ▸ hP)
      rw [h1, zero_add, h2, Ideal.prod_normalizedFactors_eq_self hI.1]
  right_inv := by
    rintro ⟨J, hJ⟩
    apply Subtype.ext
    dsimp only
    have hsplit : normalizedFactors J =
        (normalizedFactors J).filter (· = v.asIdeal) +
        (normalizedFactors J).filter (· ≠ v.asIdeal) :=
      (Multiset.filter_add_not (· = v.asIdeal) (normalizedFactors J)).symm
    have hrep : (normalizedFactors J).filter (· = v.asIdeal) =
        Multiset.replicate (Multiset.count v.asIdeal (normalizedFactors J)) v.asIdeal := by
      ext P
      by_cases hP : P = v.asIdeal
      · subst hP; simp
      · simp [hP, Multiset.count_replicate, Ne.symm hP]
    calc v.asIdeal ^ Multiset.count v.asIdeal (normalizedFactors J) *
          ((normalizedFactors J).filter (· ≠ v.asIdeal)).prod
        = (Multiset.replicate (Multiset.count v.asIdeal (normalizedFactors J)) v.asIdeal).prod *
          ((normalizedFactors J).filter (· ≠ v.asIdeal)).prod := by
            rw [Multiset.prod_replicate]
      _ = ((normalizedFactors J).filter (· = v.asIdeal) +
            (normalizedFactors J).filter (· ≠ v.asIdeal)).prod := by
            rw [← hrep, Multiset.prod_add]
      _ = (normalizedFactors J).prod := by rw [← hsplit]
      _ = J := Ideal.prod_normalizedFactors_eq_self hJ.1

lemma hasSum_factoredIdeals {f : Ideal (𝓞 F) →*₀ ℂ}
    (hsum : Summable (fun I : Ideal (𝓞 F) => ‖f I‖))
    (S : Finset (HeightOneSpectrum (𝓞 F))) :
    Summable (fun I : factoredIdeals S => ‖f I.1‖) ∧
      HasSum (fun I : factoredIdeals S => f I.1) (∏ v ∈ S, (1 - f v.asIdeal)⁻¹) := by
  classical
  induction S using Finset.induction with
  | empty =>
    constructor
    · exact hsum.subtype _
    · rw [Finset.prod_empty]
      let : Unique (factoredIdeals (∅ : Finset (HeightOneSpectrum (𝓞 F)))) :=
        { default := ⟨⊤, mem_factoredIdeals_empty.mpr rfl⟩
          uniq := fun ⟨I, hI⟩ => Subtype.ext (mem_factoredIdeals_empty.mp hI) }
      have h1 : f ⊤ = 1 := by rw [← Ideal.one_eq_top]; exact f.map_one
      have hs := hasSum_fintype
        (fun I : factoredIdeals (∅ : Finset (HeightOneSpectrum (𝓞 F))) => f I.1)
      convert hs using 1
      rw [Fintype.sum_unique]
      exact h1.symm
  | insert v S hv ih =>
    have hlt : ‖f v.asIdeal‖ < 1 := norm_lt_one_of_summable_ideal hsum v
    have hgeom_norm : Summable (fun n : ℕ => ‖f (v.asIdeal ^ n)‖) := by
      simpa only [map_pow, norm_pow] using summable_geometric_of_lt_one (norm_nonneg _) hlt
    have hgeom : HasSum (fun n : ℕ => f (v.asIdeal ^ n)) (1 - f v.asIdeal)⁻¹ := by
      simpa only [map_pow] using hasSum_geometric_of_norm_lt_one hlt
    constructor
    · exact hsum.subtype _
    · rw [Finset.prod_insert hv, ← (equivProdNatFactoredIdeals hv).hasSum_iff]
      have hcomp : ((fun I : factoredIdeals (insert v S) => f I.1) ∘
          equivProdNatFactoredIdeals hv) =
          fun p : ℕ × factoredIdeals S => f (v.asIdeal ^ p.1) * f p.2.1 := by
        ext ⟨n, ⟨I, hI⟩⟩
        simp [equivProdNatFactoredIdeals, map_mul]
      rw [hcomp]
      have hprod_sum : Summable (fun p : ℕ × factoredIdeals S =>
          f (v.asIdeal ^ p.1) * f p.2.1) := by
        refine Summable.of_norm ?_
        refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
          (fun p => norm_mul_le _ _) ?_
        exact hgeom_norm.mul_of_nonneg ih.1 (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
      exact HasSum.mul (f := fun n : ℕ => f (v.asIdeal ^ n))
        (g := fun I : factoredIdeals S => f I.1) hgeom ih.2 hprod_sum

/-- **General ideal Euler product** for any number field `F` and any completely multiplicative
norm-summable ideal function `f : Ideal (𝓞 F) →*₀ ℂ`. -/
theorem hasProd_ideal_eulerProduct {f : Ideal (𝓞 F) →*₀ ℂ}
    (hsum : Summable (fun I : Ideal (𝓞 F) => ‖f I‖)) :
    HasProd (fun v : HeightOneSpectrum (𝓞 F) => (1 - f v.asIdeal)⁻¹)
      (∑' I : Ideal (𝓞 F), f I) := by
  classical
  change Tendsto (fun S : Finset (HeightOneSpectrum (𝓞 F)) => ∏ v ∈ S, (1 - f v.asIdeal)⁻¹)
    atTop (𝓝 (∑' I : Ideal (𝓞 F), f I))
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨T, hT⟩ := Metric.tendsto_atTop.mp hsum.hasSum ε hε
  let S₀ : Finset (HeightOneSpectrum (𝓞 F)) :=
    T.biUnion fun I =>
      if hI : I = ⊥ then ∅
      else (normalizedFactors I).toFinset.attach.image fun ⟨P, hP⟩ =>
        let hpr := prime_of_normalized_factor P (Multiset.mem_toFinset.mp hP)
        ⟨P, Ideal.isPrime_of_prime hpr, hpr.ne_zero⟩
  refine ⟨S₀, fun S hS => ?_⟩
  have hprod_eq : (∏ v ∈ S, (1 - f v.asIdeal)⁻¹) = ∑' I : factoredIdeals S, f I.1 :=
    (hasSum_factoredIdeals hsum S).2.tsum_eq.symm
  rw [hprod_eq, dist_eq_norm, norm_sub_rev]
  set A : Set (Ideal (𝓞 F)) := factoredIdeals S
  have hsub : (∑' I : Ideal (𝓞 F), f I) - (∑' I : A, f I.1) =
      ∑' I : (Aᶜ : Set (Ideal (𝓞 F))), f I.1 := by
    rw [← hsum.of_norm.tsum_subtype_add_tsum_subtype_compl A, add_sub_cancel_left]
  rw [hsub]
  have hle1 : ‖∑' I : (Aᶜ : Set (Ideal (𝓞 F))), f I.1‖ ≤
      ∑' I : (Aᶜ : Set (Ideal (𝓞 F))), ‖f I.1‖ :=
    norm_tsum_le_tsum_norm (hsum.subtype _)
  have hdisj : ∀ I : Ideal (𝓞 F), I ∈ Aᶜ → I ≠ ⊥ → I ∉ T := by
    intro I hIc hI0 hIT
    apply hIc
    refine ⟨hI0, fun P hP => ?_⟩
    have hpr := prime_of_normalized_factor P hP
    refine ⟨⟨P, Ideal.isPrime_of_prime hpr, hpr.ne_zero⟩, hS ?_, rfl⟩
    refine Finset.mem_biUnion.mpr ⟨I, hIT, ?_⟩
    simp only [hI0, ↓reduceDIte, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
    exact ⟨P, Multiset.mem_toFinset.mpr hP, rfl⟩
  have hle2 : (∑' I : (Aᶜ : Set (Ideal (𝓞 F))), ‖f I.1‖) ≤
      (∑' I : Ideal (𝓞 F), ‖f I‖) - ∑ I ∈ T, ‖f I‖ := by
    have hT_eq : (∑' I : Ideal (𝓞 F), ‖f I‖) - ∑ I ∈ T, ‖f I‖ =
        ∑' I : ((T : Set (Ideal (𝓞 F)))ᶜ : Set (Ideal (𝓞 F))), ‖f I.1‖ := by
      have hsplit := hsum.tsum_subtype_add_tsum_subtype_compl (T : Set (Ideal (𝓞 F)))
      have hTfin : (∑' I : (T : Set (Ideal (𝓞 F))), ‖f I.1‖) = ∑ I ∈ T, ‖f I‖ := by
        rw [tsum_subtype (T : Set (Ideal (𝓞 F))) (fun I => ‖f I‖),
          tsum_eq_sum (s := T) (fun I hI => Set.indicator_of_notMem hI _)]
        exact Finset.sum_congr rfl fun I hI => Set.indicator_of_mem hI _
      linarith
    have hind1 : (∑' I : (Aᶜ : Set (Ideal (𝓞 F))), ‖f I.1‖) =
        ∑' I : Ideal (𝓞 F), if I ∈ Aᶜ then ‖f I‖ else 0 := by
      rw [tsum_subtype Aᶜ (fun I => ‖f I‖)]
      congr 1; ext I; simp [Set.indicator]
    have hind2 : (∑' I : ((T : Set (Ideal (𝓞 F)))ᶜ : Set (Ideal (𝓞 F))), ‖f I.1‖) =
        ∑' I : Ideal (𝓞 F), if I ∉ T then ‖f I‖ else 0 := by
      rw [tsum_subtype (T : Set (Ideal (𝓞 F)))ᶜ (fun I => ‖f I‖)]
      congr 1; ext I; simp [Set.indicator]
    rw [hT_eq, hind1, hind2]
    refine Summable.tsum_le_tsum (fun I => ?_)
      (hsum.of_nonneg_of_le (fun I => by split_ifs <;> positivity)
        (fun I => by split_ifs <;> simp [norm_nonneg]))
      (hsum.of_nonneg_of_le (fun I => by split_ifs <;> positivity)
        (fun I => by split_ifs <;> simp [norm_nonneg]))
    by_cases hIc : I ∈ Aᶜ
    · by_cases hI0 : I = ⊥
      · subst hI0
        have hf0 : f ⊥ = 0 := f.map_zero
        simp [hf0]
      · have hnotT := hdisj I hIc hI0
        simp [hIc, hnotT]
    · simp only [hIc, ↓reduceIte]
      split_ifs <;> positivity
  have hTlt : (∑' I : Ideal (𝓞 F), ‖f I‖) - ∑ I ∈ T, ‖f I‖ < ε := by
    have hdist := hT T le_rfl
    rw [Real.dist_eq, abs_of_nonpos] at hdist
    · linarith
    · have := hsum.sum_le_tsum T (fun _ _ => norm_nonneg _)
      linarith
  linarith

/-- Logarithmic exponential form of the general ideal Euler product:
`exp (∑' v, -log (1 - f v.asIdeal)) = ∑' I, f I`. -/
theorem exp_tsum_ideal_eulerProduct {f : Ideal (𝓞 F) →*₀ ℂ}
    (hsum : Summable (fun I : Ideal (𝓞 F) => ‖f I‖)) :
    Complex.exp (∑' v : HeightOneSpectrum (𝓞 F), -Complex.log (1 - f v.asIdeal)) =
      ∑' I : Ideal (𝓞 F), f I := by
  have hsum_v : Summable (fun v : HeightOneSpectrum (𝓞 F) => f v.asIdeal) :=
    hsum.of_norm.comp_injective fun _ _ h => HeightOneSpectrum.ext h
  have hlog : Summable (fun v : HeightOneSpectrum (𝓞 F) => -Complex.log (1 - f v.asIdeal)) :=
    hsum_v.clog_one_sub.neg
  have hexp : HasProd (fun v : HeightOneSpectrum (𝓞 F) =>
      Complex.exp (-Complex.log (1 - f v.asIdeal)))
      (Complex.exp (∑' v : HeightOneSpectrum (𝓞 F), -Complex.log (1 - f v.asIdeal))) :=
    hlog.hasSum.cexp
  have hcongr : (fun v : HeightOneSpectrum (𝓞 F) =>
      Complex.exp (-Complex.log (1 - f v.asIdeal))) =
      fun v : HeightOneSpectrum (𝓞 F) => (1 - f v.asIdeal)⁻¹ := by
    ext v
    have hne : 1 - f v.asIdeal ≠ 0 := by
      intro h
      have h1 : f v.asIdeal = 1 := sub_eq_zero.mp h |>.symm
      have hlt := norm_lt_one_of_summable_ideal hsum v
      rw [h1, norm_one] at hlt
      exact lt_irrefl 1 hlt
    rw [Complex.exp_neg, Complex.exp_log hne]
  rw [hcongr] at hexp
  exact hexp.unique (hasProd_ideal_eulerProduct hsum)

theorem tsum_ideal_ne_zero {f : Ideal (𝓞 F) →*₀ ℂ}
    (hsum : Summable (fun I : Ideal (𝓞 F) => ‖f I‖)) :
    ∑' I : Ideal (𝓞 F), f I ≠ 0 := by
  rw [← exp_tsum_ideal_eulerProduct hsum]
  exact Complex.exp_ne_zero _

end IdealEulerProduct

/-! ### Part 3: Dedekind zeta Euler product and 3-4-1 nonvanishing on `Re s ≥ 1, s ≠ 1` -/

section DedekindNonvanishing

variable (F : Type*) [Field F] [NumberField F]

theorem exp_tsum_dedekindZeta {s : ℂ} (hs : 1 < s.re) :
    Complex.exp (∑' v : HeightOneSpectrum (𝓞 F),
      -Complex.log (1 - (Ideal.absNorm v.asIdeal : ℂ) ^ (-s))) =
      NumberField.dedekindZeta F s := by
  rw [dedekindZeta_eq_tsum_ideals F hs,
    ← exp_tsum_ideal_eulerProduct (summable_norm_absNormCpow F hs)]
  congr 1
  refine tsum_congr fun v => ?_
  simp [absNormCpow, v.ne_bot]

theorem dedekindZeta_ne_zero_of_one_lt_re {s : ℂ} (hs : 1 < s.re) :
    NumberField.dedekindZeta F s ≠ 0 := by
  rw [← exp_tsum_dedekindZeta F hs]
  exact Complex.exp_ne_zero _

private lemma re_log_comb_nonneg_aux {a : ℝ} (ha₀ : 0 ≤ a) (ha₁ : a < 1) {z : ℂ} (hz : ‖z‖ = 1) :
    0 ≤ 3 * (-Complex.log (1 - (a : ℂ))).re +
        4 * (-Complex.log (1 - (a : ℂ) * z)).re +
        (-Complex.log (1 - (a : ℂ) * z ^ 2)).re := by
  have hac₀ : ‖(a : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg ha₀]; exact ha₁
  have hac₁ : ‖(a : ℂ) * z‖ < 1 := by rwa [norm_mul, hz, mul_one]
  have hac₂ : ‖(a : ℂ) * z ^ 2‖ < 1 := by rwa [norm_mul, norm_pow, hz, one_pow, mul_one]
  have h0 := (Complex.hasSum_re (Complex.hasSum_taylorSeries_neg_log hac₀)).mul_left 3
  have h1 := (Complex.hasSum_re (Complex.hasSum_taylorSeries_neg_log hac₁)).mul_left 4
  have h2 := Complex.hasSum_re (Complex.hasSum_taylorSeries_neg_log hac₂)
  rw [← ((h0.add h1).add h2).tsum_eq]
  refine tsum_nonneg fun n => ?_
  simp only [← Complex.ofReal_pow, Complex.div_natCast_re, Complex.ofReal_re, mul_pow,
    Complex.mul_re, Complex.ofReal_im, zero_mul, sub_zero]
  rcases n.eq_zero_or_pos with rfl | hn
  · simp
  · simp only [← mul_div_assoc, ← add_div]
    refine div_nonneg ?_ n.cast_nonneg
    have hnorm : ‖z ^ n‖ ^ 2 = 1 := by rw [norm_pow, hz, one_pow, one_pow]
    have hsq : ((z ^ n).re) ^ 2 + ((z ^ n).im) ^ 2 = 1 := by
      have := Complex.sq_norm (z ^ n)
      rw [Complex.normSq_apply] at this
      linarith
    have hre2 : ((z ^ 2) ^ n).re = 2 * ((z ^ n).re) ^ 2 - 1 := by
      rw [← pow_mul, mul_comm 2 n, pow_mul, sq, Complex.mul_re]
      linarith
    rw [hre2]
    have hpos : 0 ≤ 2 * a ^ n * ((z ^ n).re + 1) ^ 2 := by positivity
    linarith

/-- Classical 3-4-1 inequality for the Dedekind zeta function of any number field `F`:
`‖ζ_F(1+x)^3 · ζ_F(1+x+iy)^4 · ζ_F(1+x+2iy)‖ ≥ 1` for all `x > 0` and `y : ℝ`. -/
theorem norm_dedekindZeta_product_ge_one {x : ℝ} (hx : 0 < x) (y : ℝ) :
    1 ≤ ‖NumberField.dedekindZeta F (1 + x) ^ 3 *
      NumberField.dedekindZeta F (1 + x + I * y) ^ 4 *
      NumberField.dedekindZeta F (1 + x + 2 * I * y)‖ := by
  have h0 : 1 < (1 + (x : ℂ)).re := by simp [hx]
  have h1 : 1 < (1 + (x : ℂ) + I * y).re := by simp [hx]
  have h2 : 1 < (1 + (x : ℂ) + 2 * I * y).re := by simp [hx]
  rw [← exp_tsum_dedekindZeta F h0, ← exp_tsum_dedekindZeta F h1,
    ← exp_tsum_dedekindZeta F h2, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul,
    ← Complex.exp_add, ← Complex.exp_add, Complex.norm_exp]
  refine Real.one_le_exp ?_
  have hs : ∀ s : ℂ, 1 < s.re →
      Summable (fun v : HeightOneSpectrum (𝓞 F) =>
        -Complex.log (1 - (Ideal.absNorm v.asIdeal : ℂ) ^ (-s))) := by
    intro s hs
    have hsv : Summable (fun v : HeightOneSpectrum (𝓞 F) => absNormCpow F s v.asIdeal) :=
      (summable_norm_absNormCpow F hs).of_norm.comp_injective fun _ _ h => HeightOneSpectrum.ext h
    refine hsv.clog_one_sub.neg.congr fun v => ?_
    simp [absNormCpow, v.ne_bot]
  have hs0 := (Complex.hasSum_re (hs _ h0).hasSum).mul_left 3
  have hs1 := (Complex.hasSum_re (hs _ h1).hasSum).mul_left 4
  have hs2 := Complex.hasSum_re (hs _ h2).hasSum
  have hsum_all := ((hs0.add hs1).add hs2).tsum_eq
  have hre : (3 * ∑' v : HeightOneSpectrum (𝓞 F),
      -Complex.log (1 - (Ideal.absNorm v.asIdeal : ℂ) ^ (-(1 + (x : ℂ)))) +
      4 * ∑' v : HeightOneSpectrum (𝓞 F),
      -Complex.log (1 - (Ideal.absNorm v.asIdeal : ℂ) ^ (-(1 + (x : ℂ) + I * y))) +
      ∑' v : HeightOneSpectrum (𝓞 F),
      -Complex.log (1 - (Ideal.absNorm v.asIdeal : ℂ) ^ (-(1 + (x : ℂ) + 2 * I * y)))).re =
      ∑' v : HeightOneSpectrum (𝓞 F),
        (3 * (-Complex.log (1 - (Ideal.absNorm v.asIdeal : ℂ) ^ (-(1 + (x : ℂ))))).re +
        4 * (-Complex.log (1 - (Ideal.absNorm v.asIdeal : ℂ) ^ (-(1 + (x : ℂ) + I * y)))).re +
        (-Complex.log (1 - (Ideal.absNorm v.asIdeal : ℂ) ^ (-(1 + (x : ℂ) + 2 * I * y)))).re) := by
    rw [hsum_all]
    simp [Complex.add_re, Complex.mul_re]
  push_cast
  rw [hre]
  refine tsum_nonneg fun v => ?_
  set n := Ideal.absNorm v.asIdeal
  have hn1 : 1 < n := one_lt_absNorm_of_heightOne F v
  have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hnc0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  set a : ℝ := (n : ℝ) ^ (-(1 + x))
  set z : ℂ := (n : ℂ) ^ (-(I * (y : ℂ)))
  have ha0 : 0 ≤ a := Real.rpow_nonneg hn0.le _
  have ha1 : a < 1 := by
    dsimp only [a]
    rw [Real.rpow_neg hn0.le, inv_lt_one_iff₀]
    exact Or.inr (Real.one_lt_rpow (by exact_mod_cast hn1) (by linarith))
  have hz : ‖z‖ = 1 := by
    rw [Complex.norm_natCast_cpow_of_pos (by omega)]
    simp
  have hpow0 : (n : ℂ) ^ (-(1 + (x : ℂ))) = (a : ℂ) := by
    rw [Complex.ofReal_cpow hn0.le]
    simp
  have hpow1 : (n : ℂ) ^ (-(1 + (x : ℂ) + I * y)) = (a : ℂ) * z := by
    rw [neg_add, Complex.cpow_add _ _ hnc0, hpow0]
  have hpow2 : (n : ℂ) ^ (-(1 + (x : ℂ) + 2 * I * y)) = (a : ℂ) * z ^ 2 := by
    have h2eq : -(1 + (x : ℂ) + 2 * I * y) = -(1 + (x : ℂ)) + (-(I * y) + -(I * y)) := by ring
    rw [h2eq, Complex.cpow_add _ _ hnc0, Complex.cpow_add _ _ hnc0, hpow0, sq]
  rw [hpow0, hpow1, hpow2]
  exact re_log_comb_nonneg_aux ha0 ha1 hz

/-- **De la Vallée-Poussin / 3-4-1 boundary nonvanishing for any number field `F`**:
any holomorphic continuation `Z` of `NumberField.dedekindZeta F` on `{1}ᶜ` has no zeros on
`{s : ℂ | 1 ≤ s.re ∧ s ≠ 1}`. -/
theorem isDedekindZeta_ne_zero_of_one_le_re {Z : ℂ → ℂ}
    (hdiff : DifferentiableOn ℂ Z {1}ᶜ)
    (heq : ∀ s : ℂ, 1 < s.re → Z s = NumberField.dedekindZeta F s)
    {s : ℂ} (hs : 1 ≤ s.re) (hs1 : s ≠ 1) : Z s ≠ 0 := by
  rcases lt_or_eq_of_le hs with hgt | hre
  · rw [heq s hgt]
    exact dedekindZeta_ne_zero_of_one_lt_re F hgt
  · have hs_eq : s = 1 + I * s.im := by
      conv_lhs => rw [← Complex.re_add_im s, ← hre, Complex.ofReal_one, mul_comm]
    set y : ℝ := s.im
    have hy : y ≠ 0 := by
      intro hy0
      apply hs1
      rw [hs_eq, hy0, Complex.ofReal_zero, mul_zero, add_zero]
    intro hzero
    have hZ0 : Z (1 + I * y) = 0 := hs_eq ▸ hzero
    -- Step 1: `Z (1 + x) = O(1 / x)` as `x → 0⁺` via Dirichlet's class number formula.
    have hO_pole : (fun x : ℝ => Z (1 + (x : ℂ))) =O[𝓝[>] (0 : ℝ)] fun x : ℝ => (1 : ℂ) / x := by
      have htend_shift : Tendsto (fun x : ℝ => 1 + x) (𝓝[>] (0 : ℝ)) (𝓝[>] (1 : ℝ)) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within (fun x : ℝ => 1 + x) ?_ ?_
        · have hc : ContinuousAt (fun x : ℝ => 1 + x) (0 : ℝ) := by fun_prop
          simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with x hx
          simp only [Set.mem_Ioi] at hx ⊢
          linarith
      have htend := (NumberField.tendsto_sub_one_mul_dedekindZeta_nhdsGT F).comp htend_shift
      have htendZ : Tendsto (fun x : ℝ => (x : ℂ) * Z (1 + (x : ℂ))) (𝓝[>] (0 : ℝ))
          (𝓝 (NumberField.dedekindZeta_residue F : ℂ)) := by
        refine htend.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with x hx
        simp only [Set.mem_Ioi] at hx
        simp only [Function.comp_apply, Complex.ofReal_add, Complex.ofReal_one, add_sub_cancel_left]
        rw [heq (1 + (x : ℂ)) (by simp [hx])]
      have hO1 := htendZ.isBigO_one ℂ
      refine (Asymptotics.isBigO_mul_iff_isBigO_div ?_).mp hO1
      filter_upwards [self_mem_nhdsWithin] with x hx
      exact Complex.ofReal_ne_zero.mpr (ne_of_gt hx)
    -- Step 2: `Z (1 + x + I * y) = O(x)` as `x → 0⁺` from `Z (1 + I * y) = 0`.
    have hmem1 : (1 + I * y : ℂ) ∈ ({1} : Set ℂ)ᶜ := by
      simp [hy]
    have hdiff1 : DifferentiableAt ℂ Z (1 + I * y) :=
      hdiff.differentiableAt (isOpen_compl_singleton.mem_nhds hmem1)
    have hO_zero : (fun x : ℝ => Z (1 + (x : ℂ) + I * y)) =O[𝓝[>] (0 : ℝ)]
        fun x : ℝ => (x : ℂ) := by
      have hd1 := hdiff1.hasDerivAt
      rw [← zero_add (1 + I * y)] at hd1
      have h1 := (hd1.comp_add_const 0 (1 + I * y)).differentiableAt.isBigO_sub
      have h2 := (Complex.isBigO_comp_ofReal_nhds h1).mono
        (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
      refine h2.congr' (Filter.Eventually.of_forall fun x => ?_)
        (Filter.Eventually.of_forall fun x => by simp)
      simp only [zero_add, hZ0, sub_zero]
      ring_nf
    -- Step 3: `Z (1 + x + 2 * I * y) = O(1)` as `x → 0⁺` from holomorphy at `1 + 2iy ≠ 1`.
    have hmem2 : (1 + 2 * I * y : ℂ) ∈ ({1} : Set ℂ)ᶜ := by
      simp [hy]
    have hdiff2 : DifferentiableAt ℂ Z (1 + 2 * I * y) :=
      hdiff.differentiableAt (isOpen_compl_singleton.mem_nhds hmem2)
    have hO_bdd : (fun x : ℝ => Z (1 + (x : ℂ) + 2 * I * y)) =O[𝓝[>] (0 : ℝ)]
        fun _ : ℝ => (1 : ℂ) := by
      have hcont : ContinuousAt (fun x : ℝ => (1 : ℂ) + (x : ℂ) + 2 * I * y) 0 := by fun_prop
      have hZcont : ContinuousAt Z (1 + (0 : ℂ) + 2 * I * y) := by
        simpa using hdiff2.continuousAt
      have hc : ContinuousAt (fun x : ℝ => Z (1 + (x : ℂ) + 2 * I * y)) 0 :=
        ContinuousAt.comp (g := Z) (f := fun x : ℝ => (1 : ℂ) + (x : ℂ) + 2 * I * y) hZcont hcont
      exact (hc.tendsto.mono_left nhdsWithin_le_nhds).isBigO_one ℂ
    -- Step 4: Combine with `norm_dedekindZeta_product_ge_one` to get `1 = O(x)` as `x → 0⁺`.
    have hO_lb : (fun _ : ℝ => (1 : ℝ)) =O[𝓝[>] (0 : ℝ)]
        fun x : ℝ => Z (1 + (x : ℂ)) ^ 3 * Z (1 + (x : ℂ) + I * y) ^ 4 *
          Z (1 + (x : ℂ) + 2 * I * y) := by
      refine Asymptotics.IsBigO.of_bound' ?_
      filter_upwards [self_mem_nhdsWithin] with x hx
      simp only [Set.mem_Ioi] at hx
      rw [heq (1 + (x : ℂ)) (by simp [hx]),
        heq (1 + (x : ℂ) + I * y) (by simp [hx]),
        heq (1 + (x : ℂ) + 2 * I * y) (by simp [hx])]
      simpa using norm_dedekindZeta_product_ge_one F hx y
    have hO_ub := ((hO_pole.pow 3).mul (hO_zero.pow 4)).mul hO_bdd
    have hO_x : (fun _ : ℝ => (1 : ℝ)) =O[𝓝[>] (0 : ℝ)] fun x : ℝ => x := by
      have h1 := (hO_lb.trans hO_ub).norm_right
      refine h1.congr' (Filter.Eventually.of_forall fun _ => rfl) ?_
      filter_upwards [self_mem_nhdsWithin] with x hx
      simp only [Set.mem_Ioi] at hx
      have hx0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hx)
      have hcalc : ((1 : ℂ) / x) ^ 3 * (x : ℂ) ^ 4 * 1 = (x : ℂ) := by
        field_simp [hx0]
      rw [hcalc, Complex.norm_real, Real.norm_of_nonneg hx.le]
    have hlo : (fun _ : ℝ => (1 : ℝ)) =o[𝓝[>] (0 : ℝ)] fun _ : ℝ => (1 : ℝ) :=
      hO_x.trans_isLittleO (Asymptotics.isLittleO_id_one.mono nhdsWithin_le_nhds)
    exact Asymptotics.isLittleO_irrefl
      (Filter.Eventually.of_forall fun _ => one_ne_zero).frequently hlo

end DedekindNonvanishing

/-! ### Part 4: Instantiation to `OAI.SevenEighths.HeckeFamily.LFunction` on `K = ℚ(ζ₃)` -/

/-- Completely multiplicative ideal term `I ↦ idealChar χ I * N(I)^{-s}` for `χ : Character`. -/
def heckeIdealTerm (χ : Character) (s : ℂ) : Ideal O →*₀ ℂ where
  toFun I := open scoped Classical in
    if I = ⊥ then 0 else idealChar χ I * (Ideal.absNorm I : ℂ) ^ (-s)
  map_zero' := by classical simp
  map_one' := by classical simp [Ideal.absNorm_top]
  map_mul' I J := by
    classical
    by_cases hI : I = ⊥
    · subst hI; simp
    by_cases hJ : J = ⊥
    · subst hJ; simp
    have hIJ : I * J ≠ ⊥ := mul_ne_zero hI hJ
    simp only [hI, hJ, hIJ, ↓reduceIte, idealChar_mul, map_mul, Nat.cast_mul]
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_natCast,
      Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _) (-s)]
    ring

lemma summable_norm_heckeIdealTerm (χ : Character) {s : ℂ} (hs : 1 < s.re) :
    Summable (fun I : Ideal O => ‖heckeIdealTerm χ s I‖) := by
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun I => ?_)
    (summable_absNorm_rpow K hs)
  classical
  by_cases hI : I = ⊥
  · simp [heckeIdealTerm, hI]
  · simp only [heckeIdealTerm, MonoidWithZeroHom.coe_mk, ZeroHom.coe_mk, hI, ↓reduceIte, norm_mul]
    have hpos : 0 < Ideal.absNorm I :=
      Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hI)
    rw [Complex.norm_natCast_cpow_of_pos hpos, Complex.neg_re]
    calc ‖idealChar χ I‖ * (Ideal.absNorm I : ℝ) ^ (-s.re)
        ≤ 1 * (Ideal.absNorm I : ℝ) ^ (-s.re) :=
          mul_le_mul_of_nonneg_right (norm_idealChar_le_one χ I)
            (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      _ = (Ideal.absNorm I : ℝ) ^ (-s.re) := one_mul _

/-- Euler product for `LFunction χ s` on `1 < s.re`. -/
theorem hasProd_LFunction (χ : Character) {s : ℂ} (hs : 1 < s.re) :
    HasProd (fun v : HeightOneSpectrum O =>
      (1 - idealChar χ v.asIdeal * (Ideal.absNorm v.asIdeal : ℂ) ^ (-s))⁻¹)
      (LFunction χ s) := by
  have htsum : LFunction χ s = ∑' I : Ideal O, heckeIdealTerm χ s I := by
    rw [LFunction_eq_tsum_ideals χ hs]
    rfl
  rw [htsum]
  have hp := hasProd_ideal_eulerProduct (F := K) (summable_norm_heckeIdealTerm χ hs)
  convert hp using 1
  ext v
  simp [heckeIdealTerm, v.ne_bot]

/-- Exponential-logarithm form of the Euler product for `LFunction χ s` on `1 < s.re`. -/
theorem exp_tsum_LFunction (χ : Character) {s : ℂ} (hs : 1 < s.re) :
    Complex.exp (∑' v : HeightOneSpectrum O,
      -Complex.log (1 - idealChar χ v.asIdeal * (Ideal.absNorm v.asIdeal : ℂ) ^ (-s))) =
      LFunction χ s := by
  have htsum : LFunction χ s = ∑' I : Ideal O, heckeIdealTerm χ s I := by
    rw [LFunction_eq_tsum_ideals χ hs]
    rfl
  rw [htsum, ← exp_tsum_ideal_eulerProduct (F := K) (summable_norm_heckeIdealTerm χ hs)]
  congr 1
  refine tsum_congr fun v => ?_
  simp [heckeIdealTerm, v.ne_bot]

/-- Unconditional nonvanishing of `LFunction χ s` in the half-plane `1 < s.re`. -/
theorem LFunction_ne_zero_of_one_lt_re (χ : Character) {s : ℂ} (hs : 1 < s.re) :
    LFunction χ s ≠ 0 := by
  rw [← exp_tsum_LFunction χ hs]
  exact Complex.exp_ne_zero _

end

end HeckeOnERH

