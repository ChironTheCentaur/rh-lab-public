/-
**An explicit lower bound for L(1, χ) from a zero-free region (idoneal route C, Part A).**

For a real Dirichlet character χ ≠ 1 mod q (χ² = 1) whose L-function satisfies the Hadamard identity (H) of
Davenport ch. 12 for odd χ,

    (H)  Re L'/L(t) = S(t) − ½ log(q/π) − ½ ψ((t+1)/2),   S(t) = Σ_ρ m_ρ (t − β)/|t − ρ|²   (t real, t ≥ 1),

and whose zeros ρ with Re ρ > 0 all have Re ρ ≤ 1 − g, every δ > 0 gives, with σ₁ = 1 + δ,

    log L(1,χ) ≥ log[ζ(2σ₁)/ζ(σ₁)] − (δ + δ²/(2g))·(−ζ'/ζ(σ₁) + ½ψ(1 + δ/2)) − γδ/2 − δ²·log(q/π)/(4g).

(H) is carried as the named hypothesis `HadamardReChi χ` (an existential over a countable weighted family of zeros of
L(s, χ) with Re ≥ 0, so the true statement for primitive odd χ — the nontrivial zeros with multiplicity — implies it).
It is true for primitive odd χ; discharging it is Part B. Primitivity and oddness are not otherwise used.

Proof (all steps in Lean below):
1. `re_logDeriv_LFunction_le`: Re L'/L(σ) ≤ −ζ'/ζ(σ) for σ > 1 (Dirichlet series of Λχ against Λ).
2. `term_le`: for x = t − β ≥ g and d = σ₁ − t ≥ 0, x/(x²+y²) ≤ (1 + d/g)·(x+d)/((x+d)²+y²); summed, S(t) ≤ c(t) S(σ₁).
3. log ‖L‖ is differentiable on [1, σ₁] with derivative Re L'/L; comparing with an explicit antiderivative V of the
   upper bound gives log ‖L(1)‖ ≥ log ‖L(σ₁)‖ − (V(σ₁) − V(1)). log Γ is convex with slope −γ at 1, so
   log Γ(1 + δ/2) ≥ −γδ/2. `norm_LFunction_ge_zeta_div`: ‖L(σ)‖ ≥ ζ(2σ)/ζ(σ) from ζ·L = Σ (1 ∗ χ)(n) n^{−σ}, whose
   coefficients are ≥ 0 and ≥ 1 on squares.

The left side is `Real.log ‖L(1, χ)‖`; for real χ ≠ 1, L(1, χ) is a positive real, so this is log L(1, χ).
ψ is `digamma x = Γ'(x)/Γ(x)` (Mathlib has no digamma).
-/
import Mathlib
import LeanClassics.SiegelExplicit

open Complex
open scoped ArithmeticFunction ComplexOrder

set_option linter.unusedVariables false

noncomputable section

namespace LeanClassics.IdonealL1

/-- ψ = Γ'/Γ on the reals. -/
def digamma (x : ℝ) : ℝ := deriv Real.Gamma x / Real.Gamma x

/-- The Hadamard identity (H) for L(s, χ) on the real half-line t ≥ 1 (Davenport ch. 12, odd χ, a = 1): there is a
family of zeros ρᵢ of L(s, χ) with Re ρᵢ ≥ 0 and weights mᵢ such that, for every real t ≥ 1, the zero sum converges
and Re L'/L(t) = Σᵢ mᵢ (t − Re ρᵢ)/|t − ρᵢ|² − ½ log(q/π) − ½ ψ((t+1)/2). -/
def HadamardReChi {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) : Prop :=
  ∃ (ι : Type) (ρ : ι → ℂ) (m : ι → ℕ),
    (∀ i, DirichletCharacter.LFunction χ (ρ i) = 0 ∧ 0 ≤ (ρ i).re) ∧
    ∀ t : ℝ, 1 ≤ t →
      Summable (fun i => (m i : ℝ) * ((t - (ρ i).re) / Complex.normSq ((t : ℂ) - ρ i))) ∧
      (logDeriv (DirichletCharacter.LFunction χ) (t : ℂ)).re =
        (∑' i, (m i : ℝ) * ((t - (ρ i).re) / Complex.normSq ((t : ℂ) - ρ i)))
          - Real.log (q / Real.pi) / 2 - digamma ((t + 1) / 2) / 2

/-! ### Step 2: the termwise comparison -/

/-- For x ≥ g > 0 and d ≥ 0: x/(x²+y²) ≤ (1 + d/g)·(x+d)/((x+d)²+y²). -/
theorem term_le {x y d g : ℝ} (hg : 0 < g) (hxg : g ≤ x) (hd : 0 ≤ d) :
    x / (x ^ 2 + y ^ 2) ≤ (1 + d / g) * ((x + d) / ((x + d) ^ 2 + y ^ 2)) := by
  have hx : 0 < x := lt_of_lt_of_le hg hxg
  have hX : 0 < x + d := by linarith
  have h1 : x / (x ^ 2 + y ^ 2) ≤ ((x + d) / x) * ((x + d) / ((x + d) ^ 2 + y ^ 2)) := by
    rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
    have hsq : x ^ 2 ≤ (x + d) ^ 2 := pow_le_pow_left₀ hx.le (by linarith) 2
    nlinarith [mul_le_mul_of_nonneg_right hsq (sq_nonneg y)]
  have h2 : (x + d) / x ≤ 1 + d / g := by
    rw [add_div, div_self hx.ne']
    exact add_le_add_right (div_le_div_of_nonneg_left hd hg hxg) 1
  exact h1.trans (mul_le_mul_of_nonneg_right h2 (by positivity))

theorem normSq_ofReal_sub (t : ℝ) (ρ : ℂ) :
    Complex.normSq ((t : ℂ) - ρ) = (t - ρ.re) ^ 2 + ρ.im ^ 2 := by
  rw [Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im]
  ring

/-- One zero term at t is at most c(t) = 1 + (σ₁ − t)/g times the same term at σ₁. -/
theorem zero_term_le {g t σ₁ : ℝ} (hg : 0 < g) (ht : t ≤ σ₁) {ρ : ℂ} (hρ : g ≤ t - ρ.re) (m : ℕ) :
    (m : ℝ) * ((t - ρ.re) / Complex.normSq ((t : ℂ) - ρ))
      ≤ (1 + (σ₁ - t) / g) * ((m : ℝ) * ((σ₁ - ρ.re) / Complex.normSq ((σ₁ : ℂ) - ρ))) := by
  rw [normSq_ofReal_sub, normSq_ofReal_sub, mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg m)
  have h := term_le (y := ρ.im) hg hρ (sub_nonneg.mpr ht)
  have he : t - ρ.re + (σ₁ - t) = σ₁ - ρ.re := by ring
  rwa [he] at h

/-! ### Step 1: Re L'/L(σ) ≤ −ζ'/ζ(σ) -/

theorem term_ofReal_eq {f : ℕ → ℂ} {σ : ℝ} {n : ℕ} (hn : n ≠ 0) :
    LSeries.term f (σ : ℂ) n = f n / (((n : ℝ) ^ σ : ℝ) : ℂ) := by
  rw [LSeries.term_of_ne_zero hn, Complex.ofReal_cpow (Nat.cast_nonneg n), Complex.ofReal_natCast]

open scoped LSeries.notation in
theorem neg_logDeriv_LFunction_eq {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {s : ℂ}
    (hs : 1 < s.re) :
    -logDeriv (DirichletCharacter.LFunction χ) s = LSeries (↗χ * ↗Λ) s := by
  have hds : deriv (DirichletCharacter.LFunction χ) s = deriv (LSeries (fun n => (χ n : ℂ))) s := by
    refine Filter.EventuallyEq.deriv_eq ?_
    refine Filter.eventuallyEq_iff_exists_mem.mpr ⟨{z | 1 < z.re},
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs, fun z hz => ?_⟩
    exact DirichletCharacter.LFunction_eq_LSeries χ hz
  rw [logDeriv_apply, hds, DirichletCharacter.LFunction_eq_LSeries χ hs,
    DirichletCharacter.LSeries_twist_vonMangoldt_eq χ hs, neg_div]

open scoped LSeries.notation in
theorem neg_logDeriv_riemannZeta_eq {s : ℂ} (hs : 1 < s.re) :
    -logDeriv riemannZeta s = LSeries ↗Λ s := by
  rw [logDeriv_apply, ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs, neg_div]

open scoped LSeries.notation in
/-- Step 1: Re L'/L(σ) ≤ −Re ζ'/ζ(σ) for real σ > 1. -/
theorem re_logDeriv_LFunction_le {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {σ : ℝ}
    (hσ : 1 < σ) :
    (logDeriv (DirichletCharacter.LFunction χ) (σ : ℂ)).re ≤ -(logDeriv riemannZeta (σ : ℂ)).re := by
  have hs : 1 < (σ : ℂ).re := by simpa using hσ
  have h1 := congrArg Complex.re (neg_logDeriv_LFunction_eq χ hs)
  have h2 := congrArg Complex.re (neg_logDeriv_riemannZeta_eq hs)
  rw [Complex.neg_re] at h1 h2
  have hS1 : Summable (LSeries.term (↗χ * ↗Λ) (σ : ℂ)) :=
    DirichletCharacter.LSeriesSummable_twist_vonMangoldt χ hs
  have hS2 : Summable (LSeries.term ↗Λ (σ : ℂ)) := ArithmeticFunction.LSeriesSummable_vonMangoldt hs
  rw [LSeries, Complex.re_tsum hS1] at h1
  rw [LSeries, Complex.re_tsum hS2] at h2
  have hle : ∀ n, -(LSeries.term (↗χ * ↗Λ) (σ : ℂ) n).re ≤ (LSeries.term ↗Λ (σ : ℂ) n).re := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn
    · simp [LSeries.term_zero]
    rw [term_ofReal_eq hn, term_ofReal_eq hn, Complex.div_ofReal_re, Complex.div_ofReal_re]
    have hR : 0 < (n : ℝ) ^ σ := Real.rpow_pos_of_pos (by exact_mod_cast Nat.pos_of_ne_zero hn) σ
    rw [← neg_div]
    refine div_le_div_of_nonneg_right ?_ hR.le
    have hΛ : 0 ≤ Λ n := ArithmeticFunction.vonMangoldt_nonneg
    have hχn : -1 ≤ (χ n).re := by
      have := Complex.abs_re_le_norm (χ n)
      have := DirichletCharacter.norm_le_one χ n
      rw [abs_le] at *
      linarith [this]
    simp only [Pi.mul_apply, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, mul_zero, sub_zero]
    nlinarith
  have := (Complex.reCLM.summable hS1).neg.tsum_le_tsum hle (Complex.reCLM.summable hS2)
  simp only [tsum_neg] at this
  linarith

/-! ### Step 3a: ‖L(σ)‖ ≥ ζ(2σ)/ζ(σ) for quadratic χ -/

/-- An L-series of a real sequence at a real point is real. -/
theorem LSeries_ofReal_eq {a : ℕ → ℝ} {σ : ℝ} :
    LSeries (fun n => (a n : ℂ)) (σ : ℂ)
      = ((∑' n : ℕ, if n = 0 then 0 else a n / (n : ℝ) ^ σ : ℝ) : ℂ) := by
  rw [LSeries, Complex.ofReal_tsum]
  refine tsum_congr fun n => ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simp [LSeries.term_zero]
  simp only [term_ofReal_eq hn, hn, ↓reduceIte, Complex.ofReal_div]

theorem summable_ofReal_term {a : ℕ → ℝ} {σ : ℝ}
    (h : LSeriesSummable (fun n => (a n : ℂ)) (σ : ℂ)) :
    Summable (fun n : ℕ => if n = 0 then 0 else a n / (n : ℝ) ^ σ) := by
  refine Complex.summable_ofReal.mp (h.congr fun n => ?_)
  rcases eq_or_ne n 0 with rfl | hn
  · simp [LSeries.term_zero]
  simp only [term_ofReal_eq hn, hn, ↓reduceIte, Complex.ofReal_div]

theorem zetaMul_eq_ofReal {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (hχ : χ ^ 2 = 1) (n : ℕ) :
    χ.zetaMul n = ((χ.zetaMul n).re : ℂ) := by
  have h := DirichletCharacter.zetaMul_nonneg hχ n
  rw [Complex.le_def] at h
  apply Complex.ext <;> simp [← h.2]

set_option backward.isDefEq.respectTransparency.types false in
theorem one_le_zetaMul_prime_pow_two_mul {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ ^ 2 = 1) {p : ℕ} (hp : p.Prime) (k : ℕ) : 1 ≤ χ.zetaMul (p ^ (2 * k)) := by
  simp only [DirichletCharacter.zetaMul, toArithmeticFunction,
    ArithmeticFunction.coe_zeta_mul_apply, ArithmeticFunction.coe_mk,
    Nat.sum_divisors_prime_pow hp, pow_eq_zero_iff', hp.ne_zero, ne_eq, false_and, ↓reduceIte,
    Nat.cast_pow, map_pow]
  rw [Finset.sum_range_succ']
  simp only [pow_zero]
  rcases MulChar.isQuadratic_iff_sq_eq_one.mpr hχ p with h | h | h
  · simp [h]
  · simp only [h, one_pow]
    refine le_add_of_nonneg_left (Finset.sum_nonneg fun i _ => zero_le_one)
  · have hsum : ∑ i ∈ Finset.range (2 * k), (-1 : ℂ) ^ (i + 1) = 0 := by
      have := neg_one_geom_sum (R := ℂ) (n := 2 * k)
      simp only [even_two_mul, ↓reduceIte] at this
      simp only [pow_succ, mul_neg_one, Finset.sum_neg_distrib, this, neg_zero]
    simp only [h, hsum, zero_add, le_refl]

theorem one_le_zetaMul_sq {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (hχ : χ ^ 2 = 1) {m : ℕ}
    (hm : m ≠ 0) : 1 ≤ χ.zetaMul (m ^ 2) := by
  have hm2 : m ^ 2 ≠ 0 := pow_ne_zero 2 hm
  rw [χ.isMultiplicative_zetaMul.multiplicative_factorization _ hm2, Nat.factorization_pow, Finsupp.prod]
  calc (1 : ℂ) = ∏ _p ∈ (2 • m.factorization).support, (1 : ℂ) := Finset.prod_const_one.symm
    _ ≤ _ := by
      refine Finset.prod_le_prod₀ (fun _ _ => zero_le_one) fun p hp => ?_
      have hp' : p.Prime := Nat.prime_of_mem_primeFactors (by
        simpa [Nat.support_factorization] using Finsupp.support_smul hp)
      simp only [Finsupp.smul_apply, smul_eq_mul]
      exact one_le_zetaMul_prime_pow_two_mul hχ hp' _

theorem zeta_mul_LFunction_eq {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 1 < s.re) :
    riemannZeta s * DirichletCharacter.LFunction χ s = LSeries (fun n => χ.zetaMul n) s := by
  rw [DirichletCharacter.zetaMul, ← ArithmeticFunction.coe_mul, LSeries_convolution']
  · rw [DirichletCharacter.LFunction_eq_LSeries χ hs]
    congr 1
    · simp_rw [← ArithmeticFunction.LSeries_zeta_eq_riemannZeta hs, ← ArithmeticFunction.natCoe_apply]
    · exact LSeries_congr χ.apply_eq_toArithmeticFunction_apply s
  · exact ArithmeticFunction.LSeriesSummable_zeta_iff.mpr hs
  · exact (LSeriesSummable_congr _ fun h ↦ (χ.apply_eq_toArithmeticFunction_apply h).symm).mpr <|
      ZMod.LSeriesSummable_of_one_lt_re χ hs

theorem riemannZeta_ofReal_eq {σ : ℝ} (hσ : 1 < σ) :
    riemannZeta (σ : ℂ) = ((∑' n : ℕ, if n = 0 then 0 else 1 / (n : ℝ) ^ σ : ℝ) : ℂ) := by
  have hs : 1 < (σ : ℂ).re := by simpa using hσ
  rw [← LSeries_one_eq_riemannZeta hs, ← LSeries_ofReal_eq (a := fun _ => 1)]
  exact LSeries_congr (fun {n} _ => by simp) _

/-- Step 3a: ‖L(σ, χ)‖ ≥ ζ(2σ)/ζ(σ) for a quadratic character χ and real σ > 1. -/
theorem norm_LFunction_ge_zeta_div {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (hχ : χ ^ 2 = 1)
    {σ : ℝ} (hσ : 1 < σ) :
    (riemannZeta ((2 * σ : ℝ) : ℂ)).re / (riemannZeta (σ : ℂ)).re
      ≤ ‖DirichletCharacter.LFunction χ (σ : ℂ)‖ := by
  have hs : 1 < (σ : ℂ).re := by simpa using hσ
  set a : ℕ → ℝ := fun n => (χ.zetaMul n).re with ha
  have ha0 : ∀ n, 0 ≤ a n := fun n => by
    have h := DirichletCharacter.zetaMul_nonneg hχ n
    rw [Complex.le_def] at h
    simpa using h.1
  have hLS : LSeries (fun n => χ.zetaMul n) (σ : ℂ) = LSeries (fun n => (a n : ℂ)) (σ : ℂ) :=
    LSeries_congr (fun {n} _ => zetaMul_eq_ofReal hχ n) _
  have hsumm : LSeriesSummable (fun n => (a n : ℂ)) (σ : ℂ) :=
    (LSeriesSummable_congr _ fun {n} _ => (zetaMul_eq_ofReal hχ n).symm).mpr
      (χ.LSeriesSummable_zetaMul hs)
  set b : ℕ → ℝ := fun n => if n = 0 then 0 else a n / (n : ℝ) ^ σ with hb
  have hb0 : ∀ n, 0 ≤ b n := fun n => by
    simp only [hb]; split_ifs
    · exact le_rfl
    · exact div_nonneg (ha0 n) (Real.rpow_nonneg (Nat.cast_nonneg n) σ)
  have hbS : Summable b := summable_ofReal_term hsumm
  -- ζ(σ)·L(σ) = Σ b
  have hprod : riemannZeta (σ : ℂ) * DirichletCharacter.LFunction χ (σ : ℂ) = ((∑' n, b n : ℝ) : ℂ) := by
    rw [zeta_mul_LFunction_eq χ hs, hLS, LSeries_ofReal_eq]
  -- ζ(2σ) = Σ c, c(m) = m^{-2σ}
  have h2σ : 1 < 2 * σ := by linarith
  set c : ℕ → ℝ := fun n => if n = 0 then 0 else 1 / (n : ℝ) ^ (2 * σ) with hc
  have hz2 := riemannZeta_ofReal_eq h2σ
  have hz1 := riemannZeta_ofReal_eq hσ
  set Z1 : ℝ := ∑' n : ℕ, if n = 0 then 0 else 1 / (n : ℝ) ^ σ with hZ1
  have hZ1pos : 0 < Z1 := by
    have := riemannZeta_re_pos_of_one_lt hσ
    rwa [hz1, Complex.ofReal_re] at this
  -- Σ c ≤ Σ b(m²) ≤ Σ b
  have hcb : ∀ m, c m ≤ b (m ^ 2) := by
    intro m
    rcases eq_or_ne m 0 with rfl | hm
    · simp [hc, hb]
    have hm2 : m ^ 2 ≠ 0 := pow_ne_zero 2 hm
    simp only [hc, hb, hm, hm2, ↓reduceIte]
    have hmpos : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero hm
    have hpow : ((m ^ 2 : ℕ) : ℝ) ^ σ = (m : ℝ) ^ (2 * σ) := by
      rw [Real.rpow_mul hmpos.le]; push_cast; rw [Real.rpow_two]
    rw [hpow]
    refine div_le_div_of_nonneg_right ?_ (Real.rpow_nonneg hmpos.le _)
    have h1 := one_le_zetaMul_sq hχ hm
    rw [Complex.le_def] at h1
    simpa [ha] using h1.1
  have hcS : Summable c := by
    have := Real.summable_one_div_nat_rpow.mpr h2σ
    refine this.congr fun n => ?_
    rcases eq_or_ne n 0 with rfl | hn
    · simp [hc, Real.zero_rpow (by linarith : (2 * σ) ≠ 0)]
    · simp [hc, hn]
  have hinj : Function.Injective (fun m : ℕ => m ^ 2) := Nat.pow_left_injective two_ne_zero
  have hle : ∑' m, c m ≤ ∑' n, b n :=
    (hcS.tsum_le_tsum hcb (hbS.comp_injective hinj)).trans
      (tsum_comp_le_tsum_of_inj hbS hb0 hinj)
  -- conclude
  have hnorm : ‖riemannZeta (σ : ℂ)‖ * ‖DirichletCharacter.LFunction χ (σ : ℂ)‖ = ∑' n, b n := by
    rw [← norm_mul, hprod, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (tsum_nonneg hb0)]
  rw [hz1, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hZ1pos] at hnorm
  rw [hz2, hz1, Complex.ofReal_re, Complex.ofReal_re, div_le_iff₀ hZ1pos,
    mul_comm ‖DirichletCharacter.LFunction χ (σ : ℂ)‖ Z1, hnorm]
  exact hle

/-! ### Step 3b: log Γ(1 + u) ≥ −γ u -/

theorem hasDerivAt_logGamma {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun y => Real.log (Real.Gamma y)) (digamma x) x := by
  have hG : HasDerivAt Real.Gamma (deriv Real.Gamma x) x :=
    (Real.differentiableAt_Gamma fun m => by
      have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      linarith).hasDerivAt
  exact hG.log (Real.Gamma_pos_of_pos hx).ne'

theorem logGamma_one_add_ge {u : ℝ} (hu : 0 ≤ u) :
    -Real.eulerMascheroniConstant * u ≤ Real.log (Real.Gamma (1 + u)) := by
  rcases hu.eq_or_lt with rfl | hu
  · simp
  have hconv := Real.convexOn_log_Gamma
  have hd : deriv (Real.log ∘ Real.Gamma) 1 = -Real.eulerMascheroniConstant := by
    have := (hasDerivAt_logGamma (x := 1) one_pos).deriv
    rw [show (Real.log ∘ Real.Gamma) = fun y => Real.log (Real.Gamma y) from rfl, this, digamma,
      Real.Gamma_one, div_one, Real.eulerMascheroniConstant_eq_neg_deriv, neg_neg]
  have hdiff : DifferentiableAt ℝ (Real.log ∘ Real.Gamma) 1 :=
    (hasDerivAt_logGamma (x := 1) one_pos).differentiableAt
  have h := hconv.deriv_le_slope (x := 1) (y := 1 + u) (by norm_num : (1 : ℝ) ∈ Set.Ioi 0)
    (by simp only [Set.mem_Ioi]; linarith) (by linarith) hdiff
  rw [hd, slope_def_field] at h
  simp only [Function.comp, Real.Gamma_one, Real.log_one, sub_zero, add_sub_cancel_left] at h
  rwa [le_div_iff₀ hu] at h

/-! ### Step 3c: the derivative of log ‖f(t)‖ -/

theorem hasDerivAt_log_norm {f : ℂ → ℂ} {t : ℝ} (hf : DifferentiableAt ℂ f (t : ℂ))
    (h0 : f (t : ℂ) ≠ 0) :
    HasDerivAt (fun x : ℝ => Real.log ‖f (x : ℂ)‖) (logDeriv f (t : ℂ)).re t := by
  have h1 : HasDerivAt (fun x : ℝ => f (x : ℂ)) (deriv f (t : ℂ)) t := hf.hasDerivAt.comp_ofReal
  have h2 := h1.norm_sq
  have hn : ‖f (t : ℂ)‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr h0)
  have h3 := (h2.log hn).const_mul (1 / 2 : ℝ)
  have hfun : (fun x : ℝ => Real.log ‖f (x : ℂ)‖) = fun x : ℝ => 1 / 2 * Real.log (‖f (x : ℂ)‖ ^ 2) := by
    funext x
    rw [Real.log_pow]
    push_cast
    ring
  rw [hfun]
  convert h3 using 1
  rw [logDeriv_apply, Complex.div_re, ← Complex.normSq_eq_norm_sq]
  simp only [Complex.inner, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  field_simp
  ring

/-! ### The theorem -/

/-- **log L(1, χ) ≥ log[ζ(2σ₁)/ζ(σ₁)] − (δ + δ²/(2g))(−ζ'/ζ(σ₁) + ½ψ(1 + δ/2)) − γδ/2 − δ² log(q/π)/(4g)**,
σ₁ = 1 + δ, for a quadratic character χ ≠ 1 satisfying (H) whose zeros with Re ρ > 0 have Re ρ ≤ 1 − g. -/
theorem log_L_one_ge {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ1 : χ ≠ 1) (hχ2 : χ ^ 2 = 1)
    (hH : HadamardReChi χ) {g : ℝ} (hg : 0 < g) (hg1 : g ≤ 1)
    (hzf : ∀ s : ℂ, DirichletCharacter.LFunction χ s = 0 → 0 < s.re → s.re ≤ 1 - g)
    {δ : ℝ} (hδ : 0 < δ) :
    Real.log ((riemannZeta ((2 * (1 + δ) : ℝ) : ℂ)).re / (riemannZeta ((1 + δ : ℝ) : ℂ)).re)
        - (δ + δ ^ 2 / (2 * g)) * (-(logDeriv riemannZeta ((1 + δ : ℝ) : ℂ)).re + digamma (1 + δ / 2) / 2)
        - Real.eulerMascheroniConstant * δ / 2 - δ ^ 2 * Real.log (q / Real.pi) / (4 * g)
      ≤ Real.log ‖DirichletCharacter.LFunction χ 1‖ := by
  obtain ⟨ι, ρ, m, hρ, hHt⟩ := hH
  set σ₁ : ℝ := 1 + δ with hσ₁
  have hσ1 : 1 < σ₁ := by linarith
  set lq : ℝ := Real.log (q / Real.pi) with hlq
  set Z : ℝ := -(logDeriv riemannZeta (σ₁ : ℂ)).re with hZ
  set K : ℝ := Z + digamma (1 + δ / 2) / 2 with hK
  set Lχ := DirichletCharacter.LFunction χ with hL
  -- every zero in the family has t − β ≥ g for t ≥ 1
  have hβ : ∀ i, (ρ i).re ≤ 1 - g := by
    intro i
    rcases (hρ i).2.eq_or_lt with h | h
    · rw [← h]; linarith
    · exact hzf _ (hρ i).1 h
  have hgap : ∀ t : ℝ, 1 ≤ t → ∀ i, g ≤ t - (ρ i).re := fun t ht i => by linarith [hβ i]
  -- L(t) ≠ 0 for t ≥ 1
  have hL0 : ∀ t : ℝ, 1 ≤ t → Lχ (t : ℂ) ≠ 0 := by
    intro t ht h
    have := hzf _ h (by simp; linarith)
    simp at this
    linarith
  have hLd : ∀ t : ℝ, DifferentiableAt ℂ Lχ (t : ℂ) := fun t =>
    (DirichletCharacter.differentiable_LFunction hχ1) _
  -- the zero sum S
  let S : ℝ → ℝ := fun t => ∑' i, (m i : ℝ) * ((t - (ρ i).re) / Complex.normSq ((t : ℂ) - ρ i))
  -- step 1 at σ₁: S(σ₁) ≤ K + lq/2
  have hSσ : S σ₁ ≤ K + lq / 2 := by
    have h1 := re_logDeriv_LFunction_le χ hσ1
    have h2 := (hHt σ₁ hσ1.le).2
    have hψ : (σ₁ + 1) / 2 = 1 + δ / 2 := by rw [hσ₁]; ring
    rw [hψ] at h2
    simp only [S, hK, hZ]
    linarith
  -- step 2: S(t) ≤ c(t) S(σ₁)
  have hSt : ∀ t : ℝ, 1 ≤ t → t ≤ σ₁ → S t ≤ (1 + (σ₁ - t) / g) * S σ₁ := by
    intro t ht1 ht2
    simp only [S]
    rw [← tsum_mul_left]
    exact (hHt t ht1).1.tsum_le_tsum (fun i => zero_term_le hg ht2 (hgap t ht1 i) (m i))
      ((hHt σ₁ hσ1.le).1.mul_left _)
  -- the pointwise derivative bound
  let U : ℝ → ℝ := fun t =>
    K * (1 + (σ₁ - t) / g) + lq * (σ₁ - t) / (2 * g) - digamma ((t + 1) / 2) / 2
  have hU : ∀ t : ℝ, 1 ≤ t → t ≤ σ₁ → (logDeriv Lχ (t : ℂ)).re ≤ U t := by
    intro t ht1 ht2
    have hc : 0 ≤ 1 + (σ₁ - t) / g := by
      have : 0 ≤ (σ₁ - t) / g := div_nonneg (by linarith) hg.le
      linarith
    have h1 := (hHt t ht1).2
    have h2 := hSt t ht1 ht2
    have h3 := mul_le_mul_of_nonneg_left hSσ hc
    simp only [U]
    have hlin : (1 + (σ₁ - t) / g) * (K + lq / 2) = K * (1 + (σ₁ - t) / g) + lq * (σ₁ - t) / (2 * g)
        + lq / 2 := by ring
    rw [h1]
    simp only [S] at h2 h3
    linarith
  -- antiderivative V of U
  let V : ℝ → ℝ := fun t =>
    K * (t - (σ₁ - t) ^ 2 / (2 * g)) - lq * (σ₁ - t) ^ 2 / (4 * g) - Real.log (Real.Gamma ((t + 1) / 2))
  have hV : ∀ t : ℝ, 0 < t → HasDerivAt V (U t) t := by
    intro t ht
    have hx : 0 < (t + 1) / 2 := by linarith
    have hlin : HasDerivAt (fun t : ℝ => (t + 1) / 2) (1 / 2) t := by
      simpa using ((hasDerivAt_id t).add_const 1).div_const 2
    have hG := (hasDerivAt_logGamma hx).comp t hlin
    have h0 : HasDerivAt (fun t : ℝ => σ₁ - t) (-1) t := by
      exact (hasDerivAt_id' t).const_sub σ₁
    have hsq : HasDerivAt (fun t : ℝ => (σ₁ - t) ^ 2) (2 * (σ₁ - t) * (-1)) t := by
      convert h0.pow 2 using 1
      ring
    have hall := (((hasDerivAt_id t).sub (hsq.div_const (2 * g))).const_mul K).sub
      ((hsq.const_mul lq).div_const (4 * g)) |>.sub hG
    convert hall using 1
    · rfl
    · simp only [U]
      field_simp
      ring
  -- F = log ‖L‖
  let F : ℝ → ℝ := fun t => Real.log ‖Lχ (t : ℂ)‖
  have hF : ∀ t : ℝ, 1 ≤ t → HasDerivAt F (logDeriv Lχ (t : ℂ)).re t := fun t ht =>
    hasDerivAt_log_norm (hLd t) (hL0 t ht)
  -- V − F is monotone on [1, σ₁]
  have hmono : MonotoneOn (fun t => V t - F t) (Set.Icc 1 σ₁) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 1 σ₁)
      (f' := fun t => U t - (logDeriv Lχ (t : ℂ)).re) ?_ ?_ ?_
    · intro t ht
      exact ((hV t (by linarith [ht.1])).sub (hF t ht.1)).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      exact ((hV t (by linarith [ht.1])).sub (hF t ht.1.le)).hasDerivWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      have := hU t ht.1.le ht.2.le
      linarith
  have hmono1 : V 1 - F 1 ≤ V σ₁ - F σ₁ := hmono ⟨le_rfl, hσ1.le⟩ ⟨hσ1.le, le_rfl⟩ hσ1.le
  have hΓ1 : ((1 : ℝ) + 1) / 2 = 1 := by norm_num
  have hΓσ : (σ₁ + 1) / 2 = 1 + δ / 2 := by rw [hσ₁]; ring
  have key : V σ₁ - V 1 = (δ + δ ^ 2 / (2 * g)) * K + δ ^ 2 * lq / (4 * g)
      - Real.log (Real.Gamma (1 + δ / 2)) := by
    simp only [V]
    rw [hΓ1, hΓσ, Real.Gamma_one, Real.log_one, hσ₁]
    ring
  have hF1 : F 1 = Real.log ‖Lχ 1‖ := by simp only [F, Complex.ofReal_one]
  have hlogΓ : -(Real.eulerMascheroniConstant * δ / 2) ≤ Real.log (Real.Gamma (1 + δ / 2)) := by
    have h := logGamma_one_add_ge (u := δ / 2) (by linarith)
    calc _ = -Real.eulerMascheroniConstant * (δ / 2) := by ring
      _ ≤ _ := h
  -- ‖L(σ₁)‖ ≥ ζ(2σ₁)/ζ(σ₁)
  have hzeta := norm_LFunction_ge_zeta_div hχ2 hσ1
  have hzpos : 0 < (riemannZeta ((2 * σ₁ : ℝ) : ℂ)).re / (riemannZeta (σ₁ : ℂ)).re :=
    div_pos (riemannZeta_re_pos_of_one_lt (by linarith)) (riemannZeta_re_pos_of_one_lt hσ1)
  have hFσ : Real.log ((riemannZeta ((2 * σ₁ : ℝ) : ℂ)).re / (riemannZeta (σ₁ : ℂ)).re) ≤ F σ₁ :=
    Real.log_le_log hzpos hzeta
  rw [← hF1]
  linarith [hmono1, key, hlogΓ, hFσ]

/-- The instance at g = 1/8 from openai/math's Dirichlet 7/8 half-plane (only β ≤ 7/8 is used). -/
theorem log_L_one_ge_of_oai (H : LeanClassics.SiegelExplicit.OAIDirichletSevenEighths)
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ1 : χ ≠ 1) (hχ2 : χ ^ 2 = 1)
    (hH : HadamardReChi χ) {δ : ℝ} (hδ : 0 < δ) :
    Real.log ((riemannZeta ((2 * (1 + δ) : ℝ) : ℂ)).re / (riemannZeta ((1 + δ : ℝ) : ℂ)).re)
        - (δ + δ ^ 2 / (2 * (1 / 8))) * (-(logDeriv riemannZeta ((1 + δ : ℝ) : ℂ)).re + digamma (1 + δ / 2) / 2)
        - Real.eulerMascheroniConstant * δ / 2 - δ ^ 2 * Real.log (q / Real.pi) / (4 * (1 / 8))
      ≤ Real.log ‖DirichletCharacter.LFunction χ 1‖ := by
  refine log_L_one_ge χ hχ1 hχ2 hH (by norm_num) (by norm_num) ?_ hδ
  intro s hs _
  by_contra hlt
  refine H χ (s := s) (by linarith [not_le.mp hlt]) ?_ hs
  exact fun h => hχ1 h.1

end LeanClassics.IdonealL1
