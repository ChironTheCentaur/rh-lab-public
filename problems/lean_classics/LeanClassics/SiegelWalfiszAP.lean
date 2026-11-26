/-
**Primes in progressions on every Dirichlet zero-free half-plane.** For `1/2 ≤ b ≤ 1`, if no
Dirichlet L-function has a zero with `Re s > b` (except the pole of ζ at 1),

    ∃ C, ∀ q ≥ 1, ∀ a ∈ (ZMod q)ˣ, ∀ x ≥ 16,  |ψ(x; q, a) − x / φ(q)| ≤ C · x^b (log(q x))²,

ψ(x; q, a) = ∑_{0 < n ≤ x, n ≡ a (q)} Λ(n). C depends on b only (it is `∃`, not named).

Proof: character orthogonality (`DirichletCharacter.sum_char_inv_mul_char_eq`) writes φ(q) ψ(x; q, a) as
∑_χ χ(a)⁻¹ ψ(x, χ). The principal term is ψ(x) up to the prime powers dividing q, and `PsiSharpB` bounds
ψ(x) − x (ζ = L(·, 1 mod 1)). Every other χ is induced from its primitive character χ* mod the conductor
q* ∣ q, 1 < q*; ψ(x, χ) and ψ(x, χ*) differ only at n sharing a factor with q, and rung 2
(`SiegelWalfiszUniform.psiChi_le_uniform`) bounds ψ(x, χ*) by C₀ x^b log²(q* x). The prime powers sharing a
factor with q contribute at most 2 log q log x (`sum_not_coprime_le`).

The hypothesis is a Prop (`DirichletZeroFree b`); instances at Liu's exponent and at 7/8 are below.
-/
import LeanClassics.SiegelWalfiszUniform

open Finset

noncomputable section

namespace LeanClassics.SiegelWalfiszAP

open LeanClassics.SiegelWalfiszB

/-- No Dirichlet L-function vanishes on `Re s > b` (the pole of ζ at `s = 1` excepted). -/
def DirichletZeroFree (b : ℝ) : Prop :=
  ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ), b < s.re → ¬(χ = 1 ∧ s = 1) →
    DirichletCharacter.LFunction χ s ≠ 0

/-- ψ(x; q, a) = ∑_{0 < n ≤ x, n ≡ a mod q} Λ(n). -/
def psiAP (q : ℕ) (a : ZMod q) (x : ℝ) : ℝ :=
  ∑ n ∈ (Ioc 0 ⌊x⌋₊).filter (fun n : ℕ => ((n : ZMod q) = a)), ArithmeticFunction.vonMangoldt n

/-- The Dirichlet hypothesis contains ζ's (χ = 1 mod 1). -/
theorem zeroFreeRight_of {b : ℝ} (hz : DirichletZeroFree b) : LeanClassics.SBMGen.ZeroFreeRight b := by
  intro s hs
  by_contra h
  push Not at h
  by_cases hs1 : s = 1
  · subst hs1; exact riemannZeta_one_ne_zero hs
  · have := hz 1 (1 : DirichletCharacter ℂ 1) s h (fun h' => hs1 h'.2)
    rw [DirichletCharacter.LFunction_modOne_eq] at this
    exact this hs

/-! ### Prime powers sharing a factor with q -/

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

/-! ### Orthogonality -/

theorem totient_mul_psiAP {q : ℕ} [NeZero q] {a : ZMod q} (ha : IsUnit a) (x : ℝ) :
    (q.totient : ℂ) * (psiAP q a x : ℂ) = ∑ χ : DirichletCharacter ℂ q, χ a⁻¹ * psiChi χ x := by
  unfold psiAP psiChi
  simp_rw [mul_sum]
  rw [sum_comm, sum_filter]
  push_cast
  rw [mul_sum]
  refine sum_congr rfl fun n _ => ?_
  have h := DirichletCharacter.sum_char_inv_mul_char_eq ℂ ha (n : ZMod q)
  have e : ∑ χ : DirichletCharacter ℂ q, χ a⁻¹ * (((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * χ n) =
      ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * ∑ χ : DirichletCharacter ℂ q, χ a⁻¹ * χ n := by
    rw [mul_sum]; exact sum_congr rfl fun χ _ => by ring
  rw [e, h]
  split_ifs with h1 h2 h2
  · ring
  · exact absurd h1.symm h2
  · exact absurd h2.symm h1
  · simp

/-! ### The bound -/

/-- **Primes in progressions, constant in terms of its inputs**: a ψ(x) − x constant Cψ and a uniform ψ(x, χ)
constant C₀ give |ψ(x; q, a) − x/φ(q)| ≤ (max Cψ 0 + max C₀ 0 + 2) x^b (log(q x))². -/
theorem psiAP_le_of {b : ℝ} (hb2 : 1 / 2 ≤ b) (hb1 : b ≤ 1) (hz : DirichletZeroFree b) {Cψ C₀ : ℝ}
    (hCψ : ∀ x : ℝ, 16 ≤ x → |Chebyshev.psi x - x| ≤ Cψ * (x ^ b * Real.log x ^ 2))
    (hC₀ : ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), 1 < q →
      χ.IsPrimitive → ∀ b : ℝ, 1 / 2 ≤ b → b ≤ 1 →
      (∀ s : ℂ, b < s.re → DirichletCharacter.LFunction χ s ≠ 0) →
      ∀ x : ℝ, 16 ≤ x → ‖psiChi χ x‖ ≤ C₀ * (x ^ b * Real.log ((q : ℝ) * x) ^ 2)) :
    ∀ (q : ℕ) [NeZero q] (a : ZMod q), IsUnit a → ∀ x : ℝ, 16 ≤ x →
      |psiAP q a x - x / q.totient| ≤
        (max Cψ 0 + max C₀ 0 + 2) * (x ^ b * Real.log ((q : ℝ) * x) ^ 2) := by
  set Cp := max Cψ 0
  set Cu := max C₀ 0
  intro q _ a ha x hx
  -- basic sizes
  have hq0 : q ≠ 0 := NeZero.ne q
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hq0
  have hx0 : 0 < x := by linarith
  set N := ⌊x⌋₊
  have hN1 : 1 ≤ N := Nat.le_floor (by norm_num; linarith)
  have hNx : (N : ℝ) ≤ x := Nat.floor_le hx0.le
  have hlx : 1 ≤ Real.log x := by
    rw [Real.le_log_iff_exp_le hx0]
    have := Real.exp_one_lt_d9; linarith
  have hlqx : Real.log x ≤ Real.log (q * x) := Real.log_le_log hx0 (by nlinarith)
  have hlq0 : 0 ≤ Real.log q := Real.log_nonneg hq1
  have hlq : Real.log q ≤ Real.log (q * x) := Real.log_le_log (by linarith) (by nlinarith)
  have hlN0 : 0 ≤ Real.log N := Real.log_natCast_nonneg N
  have hlN : Real.log N ≤ Real.log x := Real.log_le_log (by exact_mod_cast hN1) hNx
  have hxb : 1 ≤ x ^ b := Real.one_le_rpow (by linarith) (by linarith)
  set ℓ := Real.log (q * x)
  set X := x ^ b * ℓ ^ 2 with hX
  have hX0 : 0 ≤ X := by positivity
  -- the non-coprime prime powers
  set E := ∑ n ∈ (Ioc 0 N).filter (fun n => ¬ n.Coprime q), ArithmeticFunction.vonMangoldt n
  have hE : E ≤ 2 * X := by
    have h := sum_not_coprime_le q N hq0
    have h2 : Real.log q * Real.log N ≤ ℓ ^ 2 := by
      rw [sq]; exact mul_le_mul hlq (hlN.trans hlqx) hlN0 (by linarith)
    have h3 : ℓ ^ 2 ≤ X := le_mul_of_one_le_left (by positivity) hxb
    linarith
  -- principal character against ψ(x)
  have hprin : ‖psiChi (1 : DirichletCharacter ℂ q) x - (Chebyshev.psi x : ℂ)‖ ≤ E := by
    have e : (Chebyshev.psi x : ℂ) =
        ∑ n ∈ Ioc 0 N, ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * (fun _ => (1 : ℂ)) n := by
      simp [Chebyshev.psi, N]
    rw [e]
    refine norm_sum_sub_le q N (fun n => (1 : DirichletCharacter ℂ q) (n : ZMod q)) _ ?_ (by simp) ?_
    · intro n hn
      exact MulChar.map_nonunit _ (fun h => hn ((ZMod.isUnit_iff_coprime n q).1 h))
    · intro n hn
      exact MulChar.one_apply ((ZMod.isUnit_iff_coprime n q).2 hn)
  have hψ : |Chebyshev.psi x - x| ≤ Cp * X := by
    have h := hCψ x hx
    have h2 : x ^ b * Real.log x ^ 2 ≤ X := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact pow_le_pow_left₀ (by linarith) hlqx 2
    calc |Chebyshev.psi x - x| ≤ Cψ * (x ^ b * Real.log x ^ 2) := h
      _ ≤ Cp * (x ^ b * Real.log x ^ 2) := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
      _ ≤ Cp * X := mul_le_mul_of_nonneg_left h2 (le_max_right _ _)
  have hpart1 : ‖psiChi (1 : DirichletCharacter ℂ q) x - (x : ℂ)‖ ≤ (Cp + 2) * X := by
    have e : psiChi (1 : DirichletCharacter ℂ q) x - (x : ℂ) =
        (psiChi (1 : DirichletCharacter ℂ q) x - (Chebyshev.psi x : ℂ)) +
          ((Chebyshev.psi x - x : ℝ) : ℂ) := by push_cast; ring
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [Complex.norm_real, Real.norm_eq_abs]
    linarith
  -- non-principal characters
  have hnonprin : ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 → ‖χ a⁻¹ * psiChi χ x‖ ≤ (Cu + 2) * X := by
    intro χ hχ
    have : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
    have hcond1 : χ.conductor ≠ 1 := fun h => hχ ((DirichletCharacter.eq_one_iff_conductor_eq_one).2 h)
    have hcond : 1 < χ.conductor := by
      have := χ.conductor_ne_zero; omega
    have hcq : (χ.conductor : ℝ) ≤ q := by
      exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero hq0) χ.conductor_dvd_level
    have hstar := hC₀ χ.conductor χ.primitiveCharacter hcond χ.primitiveCharacter_isPrimitive b hb2 hb1
      (fun s hs => hz _ _ s hs (fun h => by
        have := (DirichletCharacter.eq_one_iff_conductor_eq_one (χ := χ.primitiveCharacter)).1 h.1
        rw [(DirichletCharacter.isPrimitive_def _).1 χ.primitiveCharacter_isPrimitive] at this
        exact hcond1 this)) x hx
    have hℓ' : Real.log (χ.conductor * x) ^ 2 ≤ ℓ ^ 2 := by
      have h0 : 0 ≤ Real.log (χ.conductor * x) :=
        Real.log_nonneg (by nlinarith [show (1 : ℝ) ≤ χ.conductor by exact_mod_cast hcond.le])
      exact pow_le_pow_left₀ h0 (Real.log_le_log (by positivity) (by nlinarith)) 2
    have hstar' : ‖psiChi χ.primitiveCharacter x‖ ≤ Cu * X := by
      calc ‖psiChi χ.primitiveCharacter x‖ ≤ C₀ * (x ^ b * Real.log (χ.conductor * x) ^ 2) := hstar
        _ ≤ Cu * (x ^ b * Real.log (χ.conductor * x) ^ 2) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
        _ ≤ Cu * X := mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hℓ' (by positivity)) (le_max_right _ _)
    have hdiff : ‖psiChi χ x - psiChi χ.primitiveCharacter x‖ ≤ E := by
      refine norm_sum_sub_le q N (fun n => χ (n : ZMod q))
        (fun n => χ.primitiveCharacter (n : ZMod χ.conductor)) ?_
        (fun n => DirichletCharacter.norm_le_one χ.primitiveCharacter (n : ZMod χ.conductor)) ?_
      · intro n hn
        exact MulChar.map_nonunit _ (fun h => hn ((ZMod.isUnit_iff_coprime n q).1 h))
      · intro n hn
        have h := χ.primitiveCharacter_apply_of_isCoprime (a := (n : ℤ))
          (Nat.isCoprime_iff_coprime.2 hn)
        simpa using h.symm
    have hunit : ‖χ a⁻¹‖ ≤ 1 := DirichletCharacter.norm_le_one _ _
    calc ‖χ a⁻¹ * psiChi χ x‖ = ‖χ a⁻¹‖ * ‖psiChi χ x‖ := norm_mul _ _
      _ ≤ 1 * ‖psiChi χ x‖ := mul_le_mul_of_nonneg_right hunit (norm_nonneg _)
      _ = ‖(psiChi χ x - psiChi χ.primitiveCharacter x) + psiChi χ.primitiveCharacter x‖ := by
          rw [one_mul, sub_add_cancel]
      _ ≤ E + Cu * X := (norm_add_le _ _).trans (add_le_add hdiff hstar')
      _ ≤ (Cu + 2) * X := by linarith
  -- assemble
  set φ := q.totient
  have hφ1 : (1 : ℝ) ≤ φ := by exact_mod_cast Nat.totient_pos.2 (Nat.pos_of_ne_zero hq0)
  have hcard : (Finset.univ : Finset (DirichletCharacter ℂ q)).card = φ := by
    rw [card_univ, ← Nat.card_eq_fintype_card]
    exact DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q
  have hsplit := totient_mul_psiAP ha x
  have hinv : IsUnit a⁻¹ := by
    obtain ⟨u, rfl⟩ := ha; rw [ZMod.inv_coe_unit]; exact Units.isUnit _
  rw [← add_sum_erase _ _ (mem_univ (1 : DirichletCharacter ℂ q)), MulChar.one_apply hinv,
    one_mul] at hsplit
  have hrest : ‖∑ χ ∈ univ.erase (1 : DirichletCharacter ℂ q), χ a⁻¹ * psiChi χ x‖ ≤
      ((φ : ℝ) - 1) * ((Cu + 2) * X) := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ χ ∈ univ.erase (1 : DirichletCharacter ℂ q), ‖χ a⁻¹ * psiChi χ x‖
        ≤ ∑ χ ∈ univ.erase (1 : DirichletCharacter ℂ q), (Cu + 2) * X :=
          sum_le_sum fun χ hχ => hnonprin χ (ne_of_mem_erase hχ)
      _ = ((φ : ℝ) - 1) * ((Cu + 2) * X) := by
          rw [sum_const, card_erase_of_mem (mem_univ _), hcard, nsmul_eq_mul]
          rw [Nat.cast_sub (by exact_mod_cast hφ1)]; simp
  have hmain : |(φ : ℝ) * psiAP q a x - x| ≤ (φ : ℝ) * ((Cp + Cu + 2) * X) := by
    have e : (((φ : ℝ) * psiAP q a x - x : ℝ) : ℂ) =
        (psiChi (1 : DirichletCharacter ℂ q) x - (x : ℂ)) +
          ∑ χ ∈ univ.erase (1 : DirichletCharacter ℂ q), χ a⁻¹ * psiChi χ x := by
      push_cast; rw [hsplit]; ring
    have h := congrArg norm e
    rw [Complex.norm_real, Real.norm_eq_abs] at h
    rw [h]
    refine (norm_add_le _ _).trans ?_
    have hCu : 0 ≤ Cu := le_max_right _ _
    have hCp : 0 ≤ Cp := le_max_right _ _
    nlinarith [hpart1, hrest, mul_nonneg hCu hX0, mul_nonneg hCp hX0]
  have hφ0 : (0 : ℝ) < φ := by linarith
  have e2 : |psiAP q a x - x / φ| = |(φ : ℝ) * psiAP q a x - x| / φ := by
    rw [eq_div_iff hφ0.ne', ← abs_of_pos hφ0, ← abs_mul, abs_of_pos hφ0]
    congr 1; field_simp
  rw [e2, div_le_iff₀ hφ0]
  linarith [hmain]

theorem psiAP_le {b : ℝ} (hb2 : 1 / 2 ≤ b) (hb1 : b ≤ 1) (hz : DirichletZeroFree b) :
    ∃ C : ℝ, ∀ (q : ℕ) [NeZero q] (a : ZMod q), IsUnit a → ∀ x : ℝ, 16 ≤ x →
      |psiAP q a x - x / q.totient| ≤ C * (x ^ b * Real.log ((q : ℝ) * x) ^ 2) := by
  obtain ⟨Cψ, hCψ⟩ := LeanClassics.PsiSharpB.psi_sharp_explicit_b (zeroFreeRight_of hz) hb1
  obtain ⟨C₀, hC₀⟩ := LeanClassics.SiegelWalfiszUniform.psiChi_le_uniform
  exact ⟨_, psiAP_le_of hb2 hb1 hz hCψ hC₀⟩

/-- **At Liu's exponent**, given `SiegelExplicit.LiuDirichletHalfPlane`. -/
theorem psiAP_le_of_liu (H : LeanClassics.SiegelExplicit.LiuDirichletHalfPlane) :
    ∃ C : ℝ, ∀ (q : ℕ) [NeZero q] (a : ZMod q), IsUnit a → ∀ x : ℝ, 16 ≤ x →
      |psiAP q a x - x / q.totient| ≤
        C * (x ^ LeanClassics.SiegelExplicit.bLiuD * Real.log ((q : ℝ) * x) ^ 2) :=
  psiAP_le (by norm_num [LeanClassics.SiegelExplicit.bLiuD]) (by norm_num [LeanClassics.SiegelExplicit.bLiuD])
    (LeanClassics.SiegelExplicit.halfPlane_of_liu H)

/-- **At 7/8**, given openai/math's Dirichlet quasi-RH. -/
theorem psiAP_le_of_oai (H : LeanClassics.SiegelExplicit.OAIDirichletSevenEighths) :
    ∃ C : ℝ, ∀ (q : ℕ) [NeZero q] (a : ZMod q), IsUnit a → ∀ x : ℝ, 16 ≤ x →
      |psiAP q a x - x / q.totient| ≤ C * (x ^ (7 / 8 : ℝ) * Real.log ((q : ℝ) * x) ^ 2) :=
  psiAP_le (by norm_num) (by norm_num) (LeanClassics.SiegelExplicit.halfPlane_of_oai H)

end LeanClassics.SiegelWalfiszAP
