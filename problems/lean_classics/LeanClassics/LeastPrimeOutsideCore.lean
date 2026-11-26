/-
**Least prime outside a proper subgroup of (Z/q)ˣ, from a ψ(x, χ) bound (Mathlib only).**

Ankeny's argument with an unconditional half-plane bound in place of GRH. Let H be a proper subgroup of
(Z/q)ˣ, q ≥ 1. A nontrivial character χ mod q is trivial on H (`exists_char_trivial_on`). If every prime
p ≤ x with p ∤ q lies in H, then χ(n) = 1 for every prime power n ≤ x coprime to q, so

    ψ(x) ≤ ‖ψ(x, χ)‖ + 2 log q log x                                          (`psi_le_norm_add`)
         ≤ ‖ψ(x, χ*)‖ + 4 log q log x       (χ* the primitive inducer, `norm_le_primitive_add`)
         ≤ (C + 4) x^(7/8) log²(q x)         (the input bound, `PsiChiBound C`).

With ψ(x) ≥ x/4 for x ≥ 20 (Mathlib's `Chebyshev.psi_ge'`) and x = (A log² q)^8 this is false as soon as
4 (C + 4) (17 + 8 log A)² < A (`not_trivial_of`). So some prime p ≤ A^8 log^16 q, p ∤ q, lies outside H.

The input `PsiChiBound C` is the shape of `SiegelWalfiszNamed.psiChi_le_named` at b = 7/8; the glue file
supplies it. `psiChiSum` is `SiegelWalfiszB.psiChi` written out (that file is not imported here), and
`fiber_le`, `card_primeFactors_mul_log_two_le`, `sum_not_coprime_le`, `norm_sum_sub_le` are copied verbatim from
`SiegelWalfiszAP` (Mathlib-only proofs) so that this file builds against Mathlib alone.
-/
import Mathlib

open Finset

noncomputable section

namespace LeanClassics.LeastPrimeOutside

open scoped Chebyshev

/-- The sum of `LeanClassics.SiegelWalfiszB.psiChi`, written out (that file is not imported here). -/
def psiChiSum {q : ℕ} (χ : DirichletCharacter ℂ q) (x : ℝ) : ℂ :=
  ∑ n ∈ Ioc 0 ⌊x⌋₊, ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * χ (n : ZMod q)

/-- **The input**: ‖ψ(x, χ)‖ ≤ C x^(7/8) log²(q x) for every primitive χ mod q > 1 and x ≥ 16. -/
def PsiChiBound (C : ℝ) : Prop :=
  ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), 1 < q → χ.IsPrimitive →
    ∀ x : ℝ, 16 ≤ x → ‖psiChiSum χ x‖ ≤ C * (x ^ (7 / 8 : ℝ) * Real.log ((q : ℝ) * x) ^ 2)

/-! ### Prime powers sharing a factor with q (copied from `SiegelWalfiszAP`) -/

lemma fiber_le {N p : ℕ} (hp : p.Prime) (S : Finset ℕ) (hS : ∀ n ∈ S, n ≤ N) :
    ∑ n ∈ S with n.minFac = p, ArithmeticFunction.vonMangoldt n ≤ Real.log N := by
  set Λ := ArithmeticFunction.vonMangoldt
  set L := Nat.log p N
  have hp1 : 1 < p := hp.one_lt
  have hsub : (S.filter (fun n => n.minFac = p)).filter (fun n => Λ n ≠ 0) ⊆
      (Icc 1 L).image (fun k => p ^ k) := by
    intro n hn
    simp only [mem_filter] at hn
    obtain ⟨⟨hnS, hmin⟩, hΛ⟩ := hn
    obtain ⟨r, k, hr, hk, rfl⟩ := (isPrimePow_nat_iff _).1 (ArithmeticFunction.vonMangoldt_ne_zero_iff.1 hΛ)
    have hrp : r = p := by
      rw [Nat.Prime.pow_minFac hr hk.ne'] at hmin; exact hmin
    subst hrp
    refine mem_image.2 ⟨k, mem_Icc.2 ⟨hk, Nat.le_log_of_pow_le hp1 (hS _ hnS)⟩, rfl⟩
  calc ∑ n ∈ S with n.minFac = p, Λ n
      = ∑ n ∈ (S.filter (fun n => n.minFac = p)).filter (fun n => Λ n ≠ 0), Λ n := by
        rw [sum_filter_ne_zero]
    _ ≤ ∑ n ∈ (Icc 1 L).image (fun k => p ^ k), Λ n :=
        sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
    _ = ∑ k ∈ Icc 1 L, Λ (p ^ k) := sum_image (fun a _ b _ h => Nat.pow_right_injective hp.two_le h)
    _ = ∑ k ∈ Icc 1 L, Real.log p := by
        refine sum_congr rfl fun k hk => ?_
        rw [ArithmeticFunction.vonMangoldt_apply_pow (by simp at hk; omega),
          ArithmeticFunction.vonMangoldt_apply_prime hp]
    _ = L * Real.log p := by simp
    _ ≤ Real.log N := by
        rcases Nat.eq_zero_or_pos N with hN | hN
        · simp [L, hN]
        · have h := Nat.pow_log_le_self p hN.ne'
          have h' : ((p : ℝ) ^ L) ≤ (N : ℝ) := by exact_mod_cast h
          have := Real.pow_le_iff_le_log (by positivity : (0:ℝ) < p) (by exact_mod_cast hN) |>.1 h'
          simpa [L] using this

lemma card_primeFactors_mul_log_two_le (q : ℕ) (hq : q ≠ 0) :
    (q.primeFactors.card : ℝ) * Real.log 2 ≤ Real.log q := by
  have hprod : ∏ p ∈ q.primeFactors, p ≤ q := Nat.le_of_dvd (Nat.pos_of_ne_zero hq) (Nat.prod_primeFactors_dvd q)
  calc (q.primeFactors.card : ℝ) * Real.log 2 = ∑ p ∈ q.primeFactors, Real.log 2 := by simp
    _ ≤ ∑ p ∈ q.primeFactors, Real.log p := by
        refine sum_le_sum fun p hp => Real.log_le_log (by norm_num) ?_
        exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    _ = Real.log (∏ p ∈ q.primeFactors, (p : ℝ)) := by
        rw [Real.log_prod]; intro p hp; exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero
    _ ≤ Real.log q := by
        refine Real.log_le_log ?_ (by rw [← Nat.cast_prod]; exact_mod_cast hprod)
        exact prod_pos fun p hp => by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos

/-- ∑_{0 < n ≤ N, (n, q) > 1} Λ(n) ≤ 2 log q log N. -/
theorem sum_not_coprime_le (q N : ℕ) (hq : q ≠ 0) :
    ∑ n ∈ (Ioc 0 N).filter (fun n => ¬ n.Coprime q), ArithmeticFunction.vonMangoldt n ≤
      2 * Real.log q * Real.log N := by
  set Λ := ArithmeticFunction.vonMangoldt
  set S := (Ioc 0 N).filter (fun n => ¬ n.Coprime q)
  have hfib : ∀ y ∉ q.primeFactors, ∑ n ∈ S with n.minFac = y, Λ n ≤ 0 := by
    intro y hy
    refine sum_nonpos fun n hn => ?_
    simp only [S, mem_filter] at hn
    obtain ⟨⟨_, hnc⟩, hmin⟩ := hn
    by_contra hpos
    have hΛ : Λ n ≠ 0 := by intro h; rw [h] at hpos; exact hpos le_rfl
    obtain ⟨r, k, hr, hk, rfl⟩ := (isPrimePow_nat_iff _).1 (ArithmeticFunction.vonMangoldt_ne_zero_iff.1 hΛ)
    rw [Nat.Prime.pow_minFac hr hk.ne'] at hmin
    subst hmin
    apply hy
    refine Nat.mem_primeFactors.2 ⟨hr, ?_, hq⟩
    by_contra hdvd
    exact hnc (Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd hr).2 hdvd))
  have hlogN : 0 ≤ Real.log N := Real.log_natCast_nonneg N
  calc ∑ n ∈ S, Λ n ≤ ∑ y ∈ q.primeFactors, ∑ n ∈ S with n.minFac = y, Λ n :=
        sum_le_sum_fiberwise_of_sum_fiber_nonpos hfib
    _ ≤ ∑ y ∈ q.primeFactors, Real.log N := by
        refine sum_le_sum fun y hy => fiber_le (Nat.prime_of_mem_primeFactors hy) S ?_
        intro n hn; simp only [S, mem_filter, mem_Ioc] at hn; exact hn.1.2
    _ = (q.primeFactors.card : ℝ) * Real.log N := by simp
    _ ≤ 2 * Real.log q * Real.log N := by
        have h1 := card_primeFactors_mul_log_two_le q hq
        have h2 : (1 / 2 : ℝ) < Real.log 2 := by have := Real.log_two_gt_d9; linarith
        have hc : (q.primeFactors.card : ℝ) ≤ 2 * Real.log q := by
          have hc0 : (0 : ℝ) ≤ q.primeFactors.card := by positivity
          nlinarith
        exact mul_le_mul_of_nonneg_right hc hlogN

/-- Two character-like weights that agree on n coprime to q, with f(n) = 0 otherwise and ‖g‖ ≤ 1, give
partial Λ-sums differing by at most the non-coprime Λ-sum. -/
lemma norm_sum_sub_le (q N : ℕ) (f g : ℕ → ℂ) (hf0 : ∀ n, ¬ n.Coprime q → f n = 0)
    (hg : ∀ n, ‖g n‖ ≤ 1) (hfg : ∀ n, n.Coprime q → f n = g n) :
    ‖∑ n ∈ Ioc 0 N, ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * f n -
        ∑ n ∈ Ioc 0 N, ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * g n‖ ≤
      ∑ n ∈ (Ioc 0 N).filter (fun n => ¬ n.Coprime q), ArithmeticFunction.vonMangoldt n := by
  rw [← sum_sub_distrib, sum_filter]
  refine (norm_sum_le _ _).trans (sum_le_sum fun n _ => ?_)
  have hΛ : 0 ≤ ArithmeticFunction.vonMangoldt n := ArithmeticFunction.vonMangoldt_nonneg
  by_cases hc : n.Coprime q
  · rw [hfg n hc, sub_self, norm_zero]
    split_ifs; exact le_rfl
  · rw [hf0 n hc, mul_zero, zero_sub, norm_neg, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg hΛ]
    split_ifs; exact mul_le_of_le_one_right hΛ (hg n)

/-! ### ψ(x) against ψ(x, χ) when χ is 1 on the small primes -/

/-- If χ(p) = 1 for every prime p ≤ x coprime to q, then ψ(x) ≤ ‖ψ(x, χ)‖ + (non-coprime Λ-sum). -/
theorem psi_le_norm_add {q : ℕ} (χ : DirichletCharacter ℂ q) (x : ℝ)
    (h1 : ∀ p : ℕ, p.Prime → p ≤ ⌊x⌋₊ → p.Coprime q → χ (p : ZMod q) = 1) :
    ψ x ≤ ‖psiChiSum χ x‖ +
      ∑ n ∈ (Ioc 0 ⌊x⌋₊).filter (fun n => ¬ n.Coprime q), ArithmeticFunction.vonMangoldt n := by
  set N := ⌊x⌋₊
  have hterm : ∀ n ∈ Ioc 0 N, ArithmeticFunction.vonMangoldt n ≤
      (((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * χ (n : ZMod q)).re +
        (if ¬ n.Coprime q then ArithmeticFunction.vonMangoldt n else 0) := by
    intro n hn
    rw [Complex.re_ofReal_mul]
    have hΛ0 : 0 ≤ ArithmeticFunction.vonMangoldt n := ArithmeticFunction.vonMangoldt_nonneg
    split_ifs with hc
    · rw [add_zero]
      by_cases hΛ : ArithmeticFunction.vonMangoldt n = 0
      · rw [hΛ]; simp
      obtain ⟨p, k, hp, hk, rfl⟩ :=
        (isPrimePow_nat_iff _).1 (ArithmeticFunction.vonMangoldt_ne_zero_iff.1 hΛ)
      have hpn : p ≤ p ^ k := Nat.le_self_pow hk.ne' p
      have hpN : p ≤ N := hpn.trans (mem_Ioc.1 hn).2
      have hpc : p.Coprime q := Nat.Coprime.coprime_dvd_left (dvd_pow_self p hk.ne') hc
      have hχ : χ ((p ^ k : ℕ) : ZMod q) = 1 := by
        rw [Nat.cast_pow, map_pow, h1 p hp hpN hpc, one_pow]
      rw [hχ, Complex.one_re, mul_one]
    · have hχ0 : χ (n : ZMod q) = 0 :=
        MulChar.map_nonunit _ (fun h => hc ((ZMod.isUnit_iff_coprime n q).1 h))
      rw [hχ0, Complex.zero_re, mul_zero, zero_add]
  have hsum : ψ x ≤ (psiChiSum χ x).re +
      ∑ n ∈ (Ioc 0 N).filter (fun n => ¬ n.Coprime q), ArithmeticFunction.vonMangoldt n := by
    calc ψ x = ∑ n ∈ Ioc 0 N, ArithmeticFunction.vonMangoldt n := rfl
      _ ≤ ∑ n ∈ Ioc 0 N, ((((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * χ (n : ZMod q)).re +
            (if ¬ n.Coprime q then ArithmeticFunction.vonMangoldt n else 0)) := sum_le_sum hterm
      _ = (psiChiSum χ x).re +
            ∑ n ∈ (Ioc 0 N).filter (fun n => ¬ n.Coprime q), ArithmeticFunction.vonMangoldt n := by
          rw [sum_add_distrib, psiChiSum, Complex.re_sum, sum_filter]
  have hre : (psiChiSum χ x).re ≤ ‖psiChiSum χ x‖ := Complex.re_le_norm _
  linarith

/-- For χ ≠ 1 mod q: ‖ψ(x, χ)‖ ≤ ‖ψ(x, χ*)‖ + (non-coprime Λ-sum), χ* the primitive inducer. -/
theorem norm_le_primitive_add {q : ℕ} (χ : DirichletCharacter ℂ q) (x : ℝ) :
    ‖psiChiSum χ x‖ ≤ ‖psiChiSum χ.primitiveCharacter x‖ +
      ∑ n ∈ (Ioc 0 ⌊x⌋₊).filter (fun n => ¬ n.Coprime q), ArithmeticFunction.vonMangoldt n := by
  have hdiff : ‖psiChiSum χ x - psiChiSum χ.primitiveCharacter x‖ ≤
      ∑ n ∈ (Ioc 0 ⌊x⌋₊).filter (fun n => ¬ n.Coprime q), ArithmeticFunction.vonMangoldt n := by
    refine norm_sum_sub_le q ⌊x⌋₊ (fun n => χ (n : ZMod q))
      (fun n => χ.primitiveCharacter (n : ZMod χ.conductor)) ?_
      (fun n => DirichletCharacter.norm_le_one χ.primitiveCharacter (n : ZMod χ.conductor)) ?_
    · intro n hn
      exact MulChar.map_nonunit _ (fun h => hn ((ZMod.isUnit_iff_coprime n q).1 h))
    · intro n hn
      have h := χ.primitiveCharacter_apply_of_isCoprime (a := (n : ℤ))
        (Nat.isCoprime_iff_coprime.2 hn)
      simpa using h.symm
  calc ‖psiChiSum χ x‖
      = ‖(psiChiSum χ x - psiChiSum χ.primitiveCharacter x) + psiChiSum χ.primitiveCharacter x‖ := by
        rw [sub_add_cancel]
    _ ≤ _ := (norm_add_le _ _).trans (by linarith)

/-! ### Chebyshev lower bound -/

/-- ψ(x) ≥ x/4 for x ≥ 20, from Mathlib's `Chebyshev.psi_ge'` and log z ≤ z/e. -/
theorem psi_ge_quarter {x : ℝ} (hx : 20 ≤ x) : x / 4 ≤ ψ x := by
  have h := Chebyshev.psi_ge' (by linarith : (0 : ℝ) ≤ x)
  have hl2 := Real.log_two_gt_d9
  have he := Real.exp_one_gt_d9
  have hepos : 0 < Real.exp 1 := Real.exp_pos 1
  -- log (x + 2) ≤ (x + 2)/e
  have hlog : Real.log (x + 2) ≤ (x + 2) / Real.exp 1 := by
    have h1 := Real.log_le_sub_one_of_pos (show 0 < (x + 2) / Real.exp 1 by positivity)
    rw [Real.log_div (by linarith) hepos.ne', Real.log_exp] at h1
    linarith
  have hdiv : (x + 2) / Real.exp 1 ≤ (x + 2) / 2.7182818283 :=
    div_le_div_of_nonneg_left (by linarith) (by norm_num) he.le
  have hm : (x - 1) * 0.6931471803 ≤ (x - 1) * Real.log 2 :=
    mul_le_mul_of_nonneg_left hl2.le (by linarith)
  have hd : (x + 2) / 2.7182818283 ≤ 0.368 * (x + 2) := by
    rw [div_le_iff₀ (by norm_num)]; nlinarith
  nlinarith

/-! ### The real-variable step -/

/-- **The contradiction**: with L = log q ≥ 1, w = A L², x = w⁸, the inequality
x/4 ≤ (C + 4) x^(7/8) log²(q x) fails once 4 (C + 4) (17 + 8 log A)² < A. -/
theorem key_real {C A L q : ℝ} (hC : 0 ≤ C) (hA1 : 1 ≤ A) (hA : 4 * (C + 4) * (17 + 8 * Real.log A) ^ 2 < A)
    (hL : 1 ≤ L) (hq : 0 < q) (hLq : Real.log q = L) :
    ¬ ((A * L ^ 2) ^ 8 / 4 ≤
        (C + 4) * (((A * L ^ 2) ^ 8) ^ (7 / 8 : ℝ) * Real.log (q * (A * L ^ 2) ^ 8) ^ 2)) := by
  intro h
  set w := A * L ^ 2 with hw
  have hL0 : 0 < L := by linarith
  have hw1 : 1 ≤ w := by rw [hw]; nlinarith
  have hw0 : 0 < w := by linarith
  have hrp : (w ^ 8) ^ (7 / 8 : ℝ) = w ^ 7 := by
    rw [← Real.rpow_natCast w 8, ← Real.rpow_mul hw0.le]
    norm_num
  rw [hrp] at h
  set ℓ := Real.log (q * w ^ 8) with hℓ
  have hℓeq : ℓ = L + 8 * Real.log w := by
    rw [hℓ, Real.log_mul hq.ne' (by positivity), Real.log_pow, hLq]; push_cast; ring
  have hlogw : Real.log w = Real.log A + 2 * Real.log L := by
    rw [hw, Real.log_mul (by linarith) (by positivity), Real.log_pow]; push_cast; ring
  have hlogL : Real.log L ≤ L := by
    have := Real.log_le_sub_one_of_pos hL0; linarith
  have hlogL0 : 0 ≤ Real.log L := Real.log_nonneg hL
  have hlogA0 : 0 ≤ Real.log A := Real.log_nonneg hA1
  have hℓ0 : 0 ≤ ℓ := by rw [hℓeq, hlogw]; positivity
  have hℓle : ℓ ≤ L * (17 + 8 * Real.log A) := by
    rw [hℓeq, hlogw]; nlinarith
  -- w ≤ 4 (C + 4) ℓ²
  have hw7 : 0 < w ^ 7 := by positivity
  have h2 : w ≤ 4 * (C + 4) * ℓ ^ 2 := by
    have e : w ^ 8 = w * w ^ 7 := by ring
    rw [e] at h
    have : w * w ^ 7 ≤ (4 * (C + 4) * ℓ ^ 2) * w ^ 7 := by nlinarith
    exact le_of_mul_le_mul_right this hw7
  have h3 : ℓ ^ 2 ≤ L ^ 2 * (17 + 8 * Real.log A) ^ 2 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ hℓ0 hℓle 2
  have hC4 : 0 ≤ 4 * (C + 4) := by linarith
  have h4 : w ≤ 4 * (C + 4) * (L ^ 2 * (17 + 8 * Real.log A) ^ 2) :=
    h2.trans (mul_le_mul_of_nonneg_left h3 hC4)
  have hL2 : 0 < L ^ 2 := by positivity
  have h5 : 4 * (C + 4) * (17 + 8 * Real.log A) ^ 2 * L ^ 2 < A * L ^ 2 :=
    mul_lt_mul_of_pos_right hA hL2
  rw [hw] at h4
  nlinarith

/-! ### The theorem for one character -/

/-- **Least prime with χ(p) ≠ 1**, from `PsiChiBound C`: for q ≥ 3 and χ ≠ 1 mod q there is a prime
p ∤ q with χ(p) ≠ 1 and p ≤ A^8 (log q)^16, whenever 4 (C + 4) (17 + 8 log A)² < A. -/
theorem exists_prime_ne_one {C A : ℝ} (hC : 0 ≤ C) (hψ : PsiChiBound C) (hA1 : 1 ≤ A)
    (hA : 4 * (C + 4) * (17 + 8 * Real.log A) ^ 2 < A)
    {q : ℕ} [NeZero q] (hq : 3 ≤ q) (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) :
    ∃ p : ℕ, p.Prime ∧ p.Coprime q ∧ χ (p : ZMod q) ≠ 1 ∧
      (p : ℝ) ≤ A ^ 8 * Real.log q ^ 16 := by
  by_contra hcon
  push Not at hcon
  set L := Real.log q with hLdef
  have hq3 : (3 : ℝ) ≤ q := by exact_mod_cast hq
  have hq0 : (0 : ℝ) < q := by linarith
  have hL : 1 ≤ L := by
    rw [hLdef, Real.le_log_iff_exp_le hq0]
    have := Real.exp_one_lt_d9; linarith
  set x := (A * L ^ 2) ^ 8 with hx
  have hxeq : x = A ^ 8 * L ^ 16 := by rw [hx]; ring
  have hAL : 1 ≤ A * L ^ 2 := by nlinarith
  have hx1 : 1 ≤ x := one_le_pow₀ hAL
  -- x ≥ 20: A ≥ 4·4·17² > 20
  have hA20 : 20 ≤ A := by
    have h0 : (0 : ℝ) ≤ Real.log A := Real.log_nonneg hA1
    nlinarith
  have hx20 : 20 ≤ x := by
    have : A ≤ A * L ^ 2 := le_mul_of_one_le_right (by linarith) (one_le_pow₀ hL)
    have : A * L ^ 2 ≤ (A * L ^ 2) ^ 8 := le_self_pow₀ hAL (by norm_num)
    linarith
  -- every prime p ≤ x coprime to q has χ(p) = 1
  have h1 : ∀ p : ℕ, p.Prime → p ≤ ⌊x⌋₊ → p.Coprime q → χ (p : ZMod q) = 1 := by
    intro p hp hpx hpc
    by_contra hne
    have hpx' : (p : ℝ) ≤ x := (Nat.cast_le.2 hpx).trans (Nat.floor_le (by linarith))
    exact absurd (hcon p hp hpc hne) (not_lt.2 (by rw [← hxeq]; exact hpx'))
  -- the upper bound
  set E := ∑ n ∈ (Ioc 0 ⌊x⌋₊).filter (fun n => ¬ n.Coprime q), ArithmeticFunction.vonMangoldt n
  have hE : E ≤ 2 * L * Real.log x := by
    have h := sum_not_coprime_le q ⌊x⌋₊ (NeZero.ne q)
    have hN : Real.log ⌊x⌋₊ ≤ Real.log x := by
      have hN1 : (1 : ℝ) ≤ ⌊x⌋₊ := by exact_mod_cast Nat.le_floor (by norm_num; linarith)
      exact Real.log_le_log (by linarith) (Nat.floor_le (by linarith))
    have hL0 : 0 ≤ 2 * L := by linarith
    calc E ≤ 2 * Real.log q * Real.log ⌊x⌋₊ := h
      _ ≤ 2 * L * Real.log x := mul_le_mul_of_nonneg_left hN hL0
  have hcond : χ.conductor ≠ 1 := fun h => hχ ((DirichletCharacter.eq_one_iff_conductor_eq_one).2 h)
  have : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  have hcond1 : 1 < χ.conductor := by have := χ.conductor_ne_zero; omega
  have hcq : (χ.conductor : ℝ) ≤ q := by
    exact_mod_cast Nat.le_of_dvd (by omega) χ.conductor_dvd_level
  have hstar := hψ χ.conductor χ.primitiveCharacter hcond1 χ.primitiveCharacter_isPrimitive x
    (by linarith)
  set ℓ := Real.log (q * x) with hℓ
  have hlx0 : 0 ≤ Real.log x := Real.log_nonneg hx1
  have hℓx : Real.log x ≤ ℓ := Real.log_le_log (by linarith) (by nlinarith)
  have hℓq : L ≤ ℓ := Real.log_le_log hq0 (by nlinarith)
  have hℓ0 : 0 ≤ ℓ := hlx0.trans hℓx
  have hxr : 1 ≤ x ^ (7 / 8 : ℝ) := Real.one_le_rpow hx1 (by norm_num)
  have hstar' : ‖psiChiSum χ.primitiveCharacter x‖ ≤ C * (x ^ (7 / 8 : ℝ) * ℓ ^ 2) := by
    refine hstar.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity)) hC)
    have h0 : 0 ≤ Real.log (χ.conductor * x) :=
      Real.log_nonneg (by nlinarith [show (1 : ℝ) ≤ χ.conductor by exact_mod_cast hcond1.le])
    exact pow_le_pow_left₀ h0 (Real.log_le_log (by positivity) (by nlinarith)) 2
  have hup : ψ x ≤ (C + 4) * (x ^ (7 / 8 : ℝ) * ℓ ^ 2) := by
    have a1 := psi_le_norm_add χ x h1
    have a2 := norm_le_primitive_add χ x
    have hLl : L * Real.log x ≤ ℓ ^ 2 := by rw [sq]; exact mul_le_mul hℓq hℓx hlx0 hℓ0
    have hℓX : ℓ ^ 2 ≤ x ^ (7 / 8 : ℝ) * ℓ ^ 2 := le_mul_of_one_le_left (by positivity) hxr
    nlinarith
  have hlow := psi_ge_quarter hx20
  exact key_real hC hA1 hA hL hq0 hLdef.symm (hlow.trans hup)

/-! ### Subgroups -/

/-- A proper subgroup H of (Z/q)ˣ is contained in the kernel of some nontrivial character. -/
theorem exists_char_trivial_on {q : ℕ} [NeZero q] (H : Subgroup (ZMod q)ˣ) (hH : H ≠ ⊤) :
    ∃ χ : DirichletCharacter ℂ q, χ ≠ 1 ∧ ∀ u ∈ H, χ (u : ZMod q) = 1 := by
  obtain ⟨a, haH⟩ : ∃ a : (ZMod q)ˣ, a ∉ H := by
    by_contra h; push Not at h; exact hH (eq_top_iff.2 fun a _ => h a)
  have ha1 : (QuotientGroup.mk a : (ZMod q)ˣ ⧸ H) ≠ 1 := by
    rwa [Ne, QuotientGroup.eq_one_iff]
  have : NeZero (Monoid.exponent ((ZMod q)ˣ ⧸ H)) := ⟨Monoid.exponent_ne_zero_of_finite (G := (ZMod q)ˣ ⧸ H)⟩
  have : NeZero ((Monoid.exponent ((ZMod q)ˣ ⧸ H) : ℕ) : ℂ) := ⟨by exact_mod_cast NeZero.ne _⟩
  obtain ⟨φ, hφ⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity ((ZMod q)ˣ ⧸ H) ℂ ha1
  set f : (ZMod q)ˣ →* ℂˣ := φ.comp (QuotientGroup.mk' H) with hf
  refine ⟨MulChar.ofUnitHom f, ?_, ?_⟩
  · intro h
    apply hφ
    have := congrArg (fun χ : DirichletCharacter ℂ q => χ (a : ZMod q)) h
    simp only [MulChar.ofUnitHom_coe, MulChar.one_apply (Units.isUnit a)] at this
    rw [hf] at this
    exact Units.ext (by simpa using this)
  · intro u hu
    rw [MulChar.ofUnitHom_coe, hf]
    simp [(QuotientGroup.eq_one_iff u).2 hu]

/-- (Z/q)ˣ has no proper subgroup for q ≤ 2. -/
lemma three_le_of_ne_top {q : ℕ} [NeZero q] (H : Subgroup (ZMod q)ˣ) (hH : H ≠ ⊤) : 3 ≤ q := by
  by_contra h
  push Not at h
  apply hH
  have hsub : Subsingleton (ZMod q)ˣ := by
    have hq : q = 1 ∨ q = 2 := by have := NeZero.ne q; omega
    rcases hq with rfl | rfl
    · infer_instance
    · infer_instance
  exact eq_top_iff.2 fun a _ => by rw [Subsingleton.elim a 1]; exact H.one_mem

/-- **Least prime outside a proper subgroup**, from `PsiChiBound C`: for q ≥ 1 and every proper subgroup H of
(Z/q)ˣ there is a prime p ∤ q, p ∉ H, with p ≤ A^8 (log q)^16, whenever 4 (C + 4) (17 + 8 log A)² < A. -/
theorem exists_prime_not_mem {C A : ℝ} (hC : 0 ≤ C) (hψ : PsiChiBound C) (hA1 : 1 ≤ A)
    (hA : 4 * (C + 4) * (17 + 8 * Real.log A) ^ 2 < A)
    {q : ℕ} (hq0 : 0 < q) (H : Subgroup (ZMod q)ˣ) (hH : H ≠ ⊤) :
    ∃ p : ℕ, ∃ _ : p.Prime, ∃ hpq : p.Coprime q, ZMod.unitOfCoprime p hpq ∉ H ∧
      (p : ℝ) ≤ A ^ 8 * Real.log q ^ 16 := by
  have : NeZero q := ⟨hq0.ne'⟩
  obtain ⟨χ, hχ1, hχH⟩ := exists_char_trivial_on H hH
  obtain ⟨p, hp, hpq, hχp, hple⟩ := exists_prime_ne_one hC hψ hA1 hA (three_le_of_ne_top H hH) χ hχ1
  refine ⟨p, hp, hpq, fun hmem => hχp ?_, hple⟩
  have := hχH _ hmem
  rwa [ZMod.coe_unitOfCoprime] at this

/-! ### Least quadratic non-residue -/

/-- The squares of (Z/ℓ)ˣ form a proper subgroup for an odd prime ℓ. -/
lemma squares_ne_top {ℓ : ℕ} [Fact ℓ.Prime] (hℓ : ℓ ≠ 2) :
    (powMonoidHom 2 : (ZMod ℓ)ˣ →* (ZMod ℓ)ˣ).range ≠ ⊤ := by
  have hc : ringChar (ZMod ℓ) ≠ 2 := by rwa [ZMod.ringChar_zmod_n]
  obtain ⟨a, ha⟩ := FiniteField.exists_nonsquare hc
  have ha0 : a ≠ 0 := by rintro rfl; exact ha ⟨0, by ring⟩
  intro htop
  have hmem : Units.mk0 a ha0 ∈ (powMonoidHom 2 : (ZMod ℓ)ˣ →* (ZMod ℓ)ˣ).range := by
    rw [htop]; exact Subgroup.mem_top _
  obtain ⟨v, hv⟩ := hmem
  apply ha
  refine ⟨(v : ZMod ℓ), ?_⟩
  have := congrArg (fun u : (ZMod ℓ)ˣ => (u : ZMod ℓ)) hv
  simp only [powMonoidHom_apply, Units.val_pow_eq_pow_val, Units.val_mk0] at this
  rw [← this, sq]

/-- **Least quadratic non-residue**, from `PsiChiBound C`: for an odd prime ℓ there is a prime p ≠ ℓ that is
not a square mod ℓ with p ≤ A^8 (log ℓ)^16, whenever 4 (C + 4) (17 + 8 log A)² < A. -/
theorem exists_prime_nonsquare {C A : ℝ} (hC : 0 ≤ C) (hψ : PsiChiBound C) (hA1 : 1 ≤ A)
    (hA : 4 * (C + 4) * (17 + 8 * Real.log A) ^ 2 < A)
    {ℓ : ℕ} [Fact ℓ.Prime] (hℓ : ℓ ≠ 2) :
    ∃ p : ℕ, p.Prime ∧ p ≠ ℓ ∧ ¬ IsSquare (p : ZMod ℓ) ∧ (p : ℝ) ≤ A ^ 8 * Real.log ℓ ^ 16 := by
  have hℓ0 : 0 < ℓ := (Fact.out : ℓ.Prime).pos
  obtain ⟨p, hp, hpq, hpH, hple⟩ :=
    exists_prime_not_mem hC hψ hA1 hA hℓ0 _ (squares_ne_top hℓ)
  refine ⟨p, hp, ?_, ?_, hple⟩
  · rintro rfl
    exact hp.one_lt.ne' ((Nat.coprime_self p).1 hpq)
  · rintro ⟨r, hr⟩
    apply hpH
    have hr0 : r ≠ 0 := by
      rintro rfl
      have hu := (ZMod.unitOfCoprime p hpq).isUnit
      rw [ZMod.coe_unitOfCoprime, hr, mul_zero] at hu
      exact not_isUnit_zero hu
    refine ⟨Units.mk0 r hr0, ?_⟩
    ext
    simp only [powMonoidHom_apply, Units.val_pow_eq_pow_val, Units.val_mk0, ZMod.coe_unitOfCoprime]
    rw [hr, sq]

end LeanClassics.LeastPrimeOutside
