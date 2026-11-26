/-
**Dirichlet's class number formula for forms, lower bound** (idoneal full chain, session F7).

The idoneal headlines use `IdonealKronecker.DirichletFormulaForms` only through the lower bound
h(−4n) ≥ (2√n/π)·Re L(1, χ_{−4n}) (a `linarith` against the genus upper bound). This file states that one-sided
Prop, `DirichletLowerForms`, and splits it along Dirichlet's lattice-point route (Davenport, *Multiplicative
Number Theory*, ch. 6):

* **(C) analytic, proved here** (`analytic_lower`): if f ≥ 0, f(m) ≥ 2·Σ_{d∣m} Re χ(d) for m ≥ 1 coprime to 4n,
  and (Σ_{m ≤ N} f(m))/N → l, then 2·P·Re L(1, χ) ≤ l, with P = ∏_{p ∣ 4n}(1 − 1/p).
  * Mathlib's Tauberian lemma gives (s − 1)·L(f, s) → l as s → 1⁺.
  * The minorant 2·(χ ⍟ 1) has L-series 2·L(s, χ)·L(s, 1_{4n}); `LFunctionTrivChar_residue_one` gives the limit.
* **(B) geometric** (`GeometricCount`, named Prop): (Σ_{m ≤ N, (m,4n)=1} repCount n m)/N → h·(π/√n)·P.
* **(A) algebraic, one-sided** (`RepLower`, named Prop): repCount n m ≥ 2·Σ_{d∣m} Re χ(d) for m ≥ 1 coprime to 4n.
* `dirichletLower_of`: (A) ∧ (B) ⇒ `DirichletLowerForms`. The idoneal headlines are restated with
  `DirichletLowerForms`, and with (A), (B).
-/
import LeanClassics.IdonealConductor

open Complex Filter Topology Finset
open scoped LSeries.notation

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

noncomputable section

namespace LeanClassics.IdonealDirichlet

open LeanClassics.IdonealList LeanClassics.IdonealKronecker

/-- P = ∏_{p ∣ 4n} (1 − 1/p) = φ(4n)/(4n). -/
def eulerP (n : ℕ) : ℝ := ∏ p ∈ (4 * n).primeFactors, (1 - (p : ℝ)⁻¹)

theorem eulerP_pos (n : ℕ) : 0 < eulerP n := by
  unfold eulerP
  refine Finset.prod_pos fun p hp => ?_
  have h1 : (1 : ℝ) < p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt
  have : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ h1
  linarith

section analytic

variable (n : ℕ) [NeZero n]

/-- The minorant χ ⍟ 1, with 1 the trivial character mod 4n: (χ ⍟ 1)(m) = [(m, 4n) = 1]·Σ_{d∣m} χ(d). -/
def lowerConv : ℕ → ℂ := ↗(kroneckerChar n) ⍟ ↗(1 : DirichletCharacter ℂ (4 * n))

theorem lowerConv_coprime {m : ℕ} (hm : Nat.Coprime m (4 * n)) :
    lowerConv n m = ∑ d ∈ m.divisors, kroneckerChar n d := by
  have H := Nat.sum_divisorsAntidiagonal (n := m)
    (fun a b => kroneckerChar n (a : ZMod (4 * n)) * (1 : DirichletCharacter ℂ (4 * n)) (b : ZMod (4 * n)))
  rw [lowerConv, LSeries.convolution_def]
  simp only at H ⊢
  rw [H]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hu : IsUnit ((m / d : ℕ) : ZMod (4 * n)) := by
    rw [ZMod.isUnit_iff_coprime]
    exact Nat.Coprime.coprime_dvd_left (Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hd)) hm
  rw [MulChar.one_apply hu, mul_one]

theorem lowerConv_not_coprime {m : ℕ} (hm : ¬ Nat.Coprime m (4 * n)) : lowerConv n m = 0 := by
  rw [lowerConv, LSeries.convolution_def]
  refine Finset.sum_eq_zero fun p hp => ?_
  have hpm := Nat.mem_divisorsAntidiagonal.mp hp
  by_cases h1 : IsUnit ((p.1 : ℕ) : ZMod (4 * n))
  · by_cases h2 : IsUnit ((p.2 : ℕ) : ZMod (4 * n))
    · exfalso
      apply hm
      rw [← hpm.1, ← ZMod.isUnit_iff_coprime, Nat.cast_mul]
      exact h1.mul h2
    · rw [MulChar.map_nonunit _ h2, mul_zero]
  · rw [MulChar.map_nonunit _ h1, zero_mul]

theorem lowerConv_summable {s : ℂ} (hs : 1 < s.re) : LSeriesSummable (lowerConv n) s :=
  (DirichletCharacter.LSeriesSummable_of_one_lt_re _ hs).convolution
    (DirichletCharacter.LSeriesSummable_of_one_lt_re _ hs)

theorem LSeries_lowerConv {s : ℂ} (hs : 1 < s.re) :
    LSeries (lowerConv n) s =
      DirichletCharacter.LFunction (kroneckerChar n) s * DirichletCharacter.LFunctionTrivChar (4 * n) s := by
  rw [lowerConv, LSeries_convolution' (DirichletCharacter.LSeriesSummable_of_one_lt_re _ hs)
    (DirichletCharacter.LSeriesSummable_of_one_lt_re _ hs),
    DirichletCharacter.LFunction_eq_LSeries _ hs,
    show DirichletCharacter.LFunctionTrivChar (4 * n) s
      = DirichletCharacter.LFunction (1 : DirichletCharacter ℂ (4 * n)) s from rfl,
    DirichletCharacter.LFunction_eq_LSeries _ hs]

/-- Real s ↦ s as a complex number tends to 1 within s ≠ 1 as s → 1⁺. -/
theorem tendsto_ofReal_nhdsGT_one :
    Tendsto (fun s : ℝ => (s : ℂ)) (𝓝[>] 1) (𝓝[≠] (1 : ℂ)) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, eventually_nhdsWithin_of_forall fun s hs => ?_⟩
  · have := (Complex.continuous_ofReal.tendsto (1 : ℝ)).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (1 : ℝ)))
    simpa using this
  · have : s ≠ 1 := (ne_of_gt (Set.mem_Ioi.mp hs))
    simpa [Set.mem_compl_iff, Set.mem_singleton_iff] using (by exact_mod_cast this : (s : ℂ) ≠ 1)

/-- The term comparison: for real s > 1, 2·Re L(χ ⍟ 1, s) ≤ Re L(f, s). -/
theorem two_re_LSeries_lowerConv_le (f : ℕ → ℝ) (hf0 : ∀ m, 0 ≤ f m)
    (hfb : ∀ m, 0 < m → Nat.Coprime m (4 * n) → 2 * ∑ d ∈ m.divisors, (kroneckerChar n d).re ≤ f m)
    (hfS : ∀ s : ℝ, 1 < s → LSeriesSummable (fun m ↦ (f m : ℂ)) s) (s : ℝ) (hs : 1 < s) :
    2 * (LSeries (lowerConv n) s).re ≤ (LSeries (fun m ↦ (f m : ℂ)) s).re := by
  have hs' : 1 < (s : ℂ).re := by simpa using hs
  have hbS := lowerConv_summable n hs'
  have hfS' := hfS s hs
  rw [LSeries, LSeries, Complex.re_tsum hbS, Complex.re_tsum hfS', ← tsum_mul_left]
  refine Summable.tsum_le_tsum (fun m => ?_) ((Complex.reCLM.summable hbS).mul_left 2)
    (Complex.reCLM.summable hfS')
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  have hm0 : m ≠ 0 := hm.ne'
  have hpow : ((m : ℂ) ^ (s : ℂ)) = (((m : ℝ) ^ s : ℝ) : ℂ) :=
    (Complex.ofReal_cpow (Nat.cast_nonneg m) s).symm.trans (by norm_cast)
  have hpos : 0 < (m : ℝ) ^ s := Real.rpow_pos_of_pos (by exact_mod_cast hm) s
  rw [LSeries.term_of_ne_zero hm0, LSeries.term_of_ne_zero hm0, hpow, Complex.div_ofReal_re,
    Complex.div_ofReal_re, Complex.ofReal_re, ← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ hpos.le
  by_cases hc : Nat.Coprime m (4 * n)
  · rw [lowerConv_coprime n hc, Complex.re_sum]
    exact hfb m hm hc
  · rw [lowerConv_not_coprime n hc, Complex.zero_re, mul_zero]
    exact hf0 m

/-- **(C), proved: the analytic part.** If f ≥ 0 dominates 2·Σ_{d∣m} Re χ(d) at every m ≥ 1 coprime to 4n and the
averages (Σ_{m ≤ N} f(m))/N tend to l, then 2·P·Re L(1, χ_{−4n}) ≤ l. -/
theorem analytic_lower (f : ℕ → ℝ) (hf0 : ∀ m, 0 ≤ f m)
    (hfb : ∀ m, 0 < m → Nat.Coprime m (4 * n) → 2 * ∑ d ∈ m.divisors, (kroneckerChar n d).re ≤ f m)
    {l : ℝ} (hl : Tendsto (fun N : ℕ ↦ (∑ k ∈ Icc 1 N, f k) / (N : ℝ)) atTop (𝓝 l)) :
    2 * eulerP n * (DirichletCharacter.LFunction (kroneckerChar n) 1).re ≤ l := by
  have hfS : ∀ s : ℝ, 1 < s → LSeriesSummable (fun m ↦ (f m : ℂ)) s := fun s hs =>
    LSeriesSummable_of_sum_norm_bigO_and_nonneg
      (Asymptotics.isBigO_atTop_natCast_rpow_of_tendsto_div_rpow (by simpa using hl)) hf0 zero_le_one (by simpa using hs)
  -- the f side
  have hT := LSeries_tendsto_sub_mul_nhds_one_of_tendsto_sum_div_and_nonneg f hl hf0
  have hTre : Tendsto (fun s : ℝ ↦ ((s - 1 : ℂ) * LSeries (fun m ↦ (f m : ℂ)) s).re) (𝓝[>] 1) (𝓝 l) := by
    have := (Complex.continuous_re.tendsto _).comp hT
    rw [Complex.ofReal_re] at this
    exact this
  -- the minorant side
  have hmap := tendsto_ofReal_nhdsGT_one
  have hres := (DirichletCharacter.LFunctionTrivChar_residue_one (N := 4 * n)).comp hmap
  have hL : Tendsto (fun s : ℝ => DirichletCharacter.LFunction (kroneckerChar n) s) (𝓝[>] 1)
      (𝓝 (DirichletCharacter.LFunction (kroneckerChar n) 1)) :=
    ((DirichletCharacter.differentiable_LFunction (kroneckerChar_ne_one n)).continuous.tendsto 1).comp
      (hmap.mono_right nhdsWithin_le_nhds)
  have hprod := (tendsto_const_nhds (x := (2 : ℂ))).mul (hL.mul hres)
  have hP : (∏ p ∈ (4 * n).primeFactors, (1 - (p : ℂ)⁻¹)) = ((eulerP n : ℝ) : ℂ) := by
    simp [eulerP]
  rw [hP] at hprod
  have hgre := (Complex.continuous_re.tendsto _).comp hprod
  have hlim : ((2 : ℂ) * (DirichletCharacter.LFunction (kroneckerChar n) 1 * ((eulerP n : ℝ) : ℂ))).re
      = 2 * eulerP n * (DirichletCharacter.LFunction (kroneckerChar n) 1).re := by
    rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.re_ofReal_mul, Complex.re_mul_ofReal]
    ring
  rw [hlim] at hgre
  refine le_of_tendsto_of_tendsto hgre hTre ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs1 : 1 < s := hs
  have hs' : 1 < (s : ℂ).re := by simpa using hs1
  have hcast : ((s : ℂ) - 1) = ((s - 1 : ℝ) : ℂ) := by push_cast; ring
  simp only [Function.comp_apply]
  have heq : (2 : ℂ) * (DirichletCharacter.LFunction (kroneckerChar n) s
      * (((s : ℂ) - 1) * DirichletCharacter.LFunctionTrivChar (4 * n) s))
      = ((s - 1 : ℝ) : ℂ) * (2 * LSeries (lowerConv n) s) := by
    rw [LSeries_lowerConv n hs', hcast]
    ring
  rw [heq, hcast, Complex.re_ofReal_mul, Complex.re_ofReal_mul,
    show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.re_ofReal_mul]
  exact mul_le_mul_of_nonneg_left (two_re_LSeries_lowerConv_le n f hf0 hfb hfS s hs1) (by linarith)

end analytic

/-! ### The split: (A) and (B) as named Props, and the assembly -/

/-- Q_t(x, y) = a x² + b x y + c y² for t = (a, b, c). -/
def formEval (t : ℤ × ℤ × ℤ) (v : ℤ × ℤ) : ℤ := t.1 * v.1 ^ 2 + t.2.1 * v.1 * v.2 + t.2.2 * v.2 ^ 2

/-- repCount n m = #{(t, (x, y)) : t a reduced form of discriminant −4n, Q_t(x, y) = m}: the total number of
representations of m by the reduced forms. -/
def repCount (n m : ℕ) : ℕ :=
  Set.ncard {p : (ℤ × ℤ × ℤ) × (ℤ × ℤ) | IsReducedForm n p.1.1 p.1.2.1 p.1.2.2 ∧ formEval p.1 p.2 = m}

/-- repCount restricted to m coprime to 4n, as a real number. -/
def coprimeRep (n m : ℕ) : ℝ := if Nat.Coprime m (4 * n) then (repCount n m : ℝ) else 0

/-- **(A), named input, one-sided**: for m ≥ 1 coprime to 4n, the reduced forms of discriminant −4n represent m
at least 2·Σ_{d∣m} χ_{−4n}(d) times. Classically this is an equality, with w = 2 (n ≥ 2): Davenport ch. 6;
Cox, *Primes of the form x² + ny²*, §2 (proper representations ↔ roots of β² ≡ −n mod m). -/
def RepLower (n : ℕ) [NeZero n] : Prop :=
  ∀ m : ℕ, 0 < m → Nat.Coprime m (4 * n) → 2 * ∑ d ∈ m.divisors, (kroneckerChar n d).re ≤ (repCount n m : ℝ)

/-- **(B), named input: the lattice-point count.** Over the reduced forms, the number of (x, y) with
1 ≤ Q(x, y) ≤ N and Q(x, y) coprime to 4n is h·(π/√n)·P·N + o(N): each ellipse Q ≤ N has area πN/√n, and the
residues mod 4n with Q coprime to 4n have density P (Davenport ch. 6). -/
def GeometricCount (n : ℕ) : Prop :=
  Tendsto (fun N : ℕ ↦ (∑ m ∈ Icc 1 N, coprimeRep n m) / (N : ℝ)) atTop
    (𝓝 ((formClassNumber n : ℝ) * Real.pi / Real.sqrt n * eulerP n))

/-- **The lower bound the idoneal chain consumes**: h(−4n) ≥ (2√n/π)·Re L(1, χ_{−4n}) for n ≥ 2. -/
def DirichletLowerForms : Prop :=
  ∀ (n : ℕ) [NeZero n], 2 ≤ n →
    2 * Real.sqrt n / Real.pi * (DirichletCharacter.LFunction (kroneckerChar n) 1).re ≤ (formClassNumber n : ℝ)

theorem dirichletLower_of_formula (hD : DirichletFormulaForms) : DirichletLowerForms :=
  fun n _ hn => (hD n hn).ge

/-- **(A) + (B) ⇒ the lower bound at n**, through (C). -/
theorem dirichletLower_at (n : ℕ) [NeZero n] (hA : RepLower n) (hB : GeometricCount n) :
    2 * Real.sqrt n / Real.pi * (DirichletCharacter.LFunction (kroneckerChar n) 1).re ≤ (formClassNumber n : ℝ) := by
  have hf0 : ∀ m, 0 ≤ coprimeRep n m := fun m => by
    unfold coprimeRep; split_ifs <;> positivity
  have hfb : ∀ m, 0 < m → Nat.Coprime m (4 * n) →
      2 * ∑ d ∈ m.divisors, (kroneckerChar n d).re ≤ coprimeRep n m := fun m hm hc => by
    unfold coprimeRep
    split_ifs
    exact hA m hm hc
  have hC := analytic_lower n (coprimeRep n) hf0 hfb hB
  have hP := eulerP_pos n
  have hsq : 0 < Real.sqrt n := Real.sqrt_pos.mpr (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n))
  have hpi := Real.pi_pos
  set Lr := (DirichletCharacter.LFunction (kroneckerChar n) 1).re
  set hc := (formClassNumber n : ℝ)
  have h1 : 2 * Lr ≤ hc * Real.pi / Real.sqrt n := by
    have : 2 * Lr * eulerP n ≤ hc * Real.pi / Real.sqrt n * eulerP n := by linarith
    exact le_of_mul_le_mul_right this hP
  have h2 : 2 * Lr * Real.sqrt n ≤ hc * Real.pi := (le_div_iff₀ hsq).mp h1
  rw [div_mul_eq_mul_div, div_le_iff₀ hpi]
  linarith

/-- **(A) + (B) for all n ≥ 2 ⇒ `DirichletLowerForms`.** -/
theorem dirichletLower_of (hA : ∀ (n : ℕ) [NeZero n], 2 ≤ n → RepLower n)
    (hB : ∀ (n : ℕ) [NeZero n], 2 ≤ n → GeometricCount n) : DirichletLowerForms :=
  fun n _ hn => dirichletLower_at n (hA n hn) (hB n hn)

/-! ### The idoneal headlines with the lower bound only -/

open LeanClassics.IdonealConductor in
/-- **Every idoneal n is below d0**, from the lower bound `DirichletLowerForms` in place of the full formula. -/
theorem idoneal_lt_d0_of_lower (H : LeanClassics.SiegelExplicit.OAIDirichletSevenEighths)
    (hD : DirichletLowerForms) (hN : IdonealNumericCover) {n : ℕ} (hn : IsIdoneal n) :
    (n : ℝ) < LeanClassics.IdonealConsts.d0 := by
  by_contra hlt
  push Not at hlt
  have hn2 : 2 ≤ n := by exact_mod_cast two_le_d0.trans hlt
  have : NeZero n := ⟨by omega⟩
  set q := (kroneckerChar n).conductor with hq
  set f := condCofactor n with hfdef
  obtain ⟨dlt, hdlt, hcov⟩ := hN n hlt
  have hqle : q ≤ 4 * n := Nat.le_of_dvd (by omega) (kroneckerChar n).conductor_dvd_level
  have hf0 : 0 < f := Nat.pos_of_ne_zero (condCofactor_ne_zero n)
  have hfle : f ^ 2 ≤ 4 * n := Nat.le_of_dvd (by omega) (sq_condCofactor_dvd n)
  have hcv := hcov q f (one_lt_cond n) hqle hf0 hfle
  have hL : Real.exp (oaiRHS dlt q) ≤ (DirichletCharacter.LFunction (chi0 n) 1).re :=
    LeanClassics.IdonealL1.exp_le_L_one_re_of_oai_primitive_odd H (one_lt_cond n)
      (DirichletCharacter.primitiveCharacter_isPrimitive _) (chi0_odd n) (chi0_sq n) hdlt
  have hc : 0 ≤ 2 * Real.sqrt n / Real.pi := by positivity
  have hφ : 0 ≤ (Nat.totient f : ℝ) / f := by positivity
  have hE := re_LFunction_kronecker_ge_cofactor n
  have hmono : 2 * Real.sqrt n / Real.pi * Real.exp (oaiRHS dlt q) * ((Nat.totient f : ℝ) / f)
      ≤ 2 * Real.sqrt n / Real.pi * (DirichletCharacter.LFunction (kroneckerChar n) 1).re := by
    calc 2 * Real.sqrt n / Real.pi * Real.exp (oaiRHS dlt q) * ((Nat.totient f : ℝ) / f)
        ≤ 2 * Real.sqrt n / Real.pi * (DirichletCharacter.LFunction (chi0 n) 1).re * ((Nat.totient f : ℝ) / f) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hL hc) hφ
      _ = 2 * Real.sqrt n / Real.pi
            * ((DirichletCharacter.LFunction (chi0 n) 1).re * ((Nat.totient f : ℝ) / f)) := by ring
      _ ≤ 2 * Real.sqrt n / Real.pi * (DirichletCharacter.LFunction (kroneckerChar n) 1).re :=
          mul_le_mul_of_nonneg_left hE hc
  have hgen : (formClassNumber n : ℝ) ≤ (2 : ℝ) ^ (oddPrimeCount n + 1) := by
    exact_mod_cast LeanClassics.IdonealGenus.genusBound_holds n hn
  have hh := hD n hn2
  linarith

/-- **Every idoneal n is one of Euler's 65**, from the lower bound and the finite search certificate. -/
theorem idoneal_mem_list65_of_lower (H : LeanClassics.SiegelExplicit.OAIDirichletSevenEighths)
    (hD : DirichletLowerForms) (hN : IdonealNumericCover) (hS : IdonealSearchCertificate) {n : ℕ}
    (hn : IsIdoneal n) : n ∈ LeanClassics.IdonealConsts.idonealList65 :=
  hS n (idoneal_lt_d0_of_lower H hD hN hn) hn

/-- **Every idoneal n is one of Euler's 65**, with the class number input split into (A) `RepLower` and
(B) `GeometricCount`; the analytic part (C) is proved. -/
theorem idoneal_mem_list65_of_split (H : LeanClassics.SiegelExplicit.OAIDirichletSevenEighths)
    (hA : ∀ (n : ℕ) [NeZero n], 2 ≤ n → RepLower n) (hB : ∀ (n : ℕ) [NeZero n], 2 ≤ n → GeometricCount n)
    (hN : IdonealNumericCover) (hS : IdonealSearchCertificate) {n : ℕ}
    (hn : IsIdoneal n) : n ∈ LeanClassics.IdonealConsts.idonealList65 :=
  idoneal_mem_list65_of_lower H (dirichletLower_of hA hB) hN hS hn

end LeanClassics.IdonealDirichlet
