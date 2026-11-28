import Mathlib
import CARatiosFC.SixExpPrimes

/-!
# R2: structure of the maximizers of `σ(n)/n^(1+ε)` for a fixed `ε > 0`

Write `g ε n = σ(n) / n^(1+ε)` (`gEps`). This file proves, unconditionally and for every real `ε > 0`:

1. `gEps_mul_of_coprime`, `gEps_eq_prod`: `g ε` is multiplicative and
   `g ε n = ∏ p ∈ P, g ε (p ^ v_p(n))` for any finite `P ⊇ n.primeFactors`.
2. Per prime `p`: `g ε (p^(a+1)) - g ε (p^a) = (1 - δ·σ(p^a)) / c^(a+1)` with `c = p^(1+ε)`, `δ = c - p > 0`
   (`gEps_succ_sub`). Since `σ(p^a)` is strictly increasing, `a ↦ g ε (p^a)` rises strictly up to
   `A = topExp ε p = min {a | 1 ≤ δ σ(p^a)}`, then falls strictly from `A + 1`. Hence (`isMaxExp_iff`) the exponents
   maximizing `g ε (p^·)` are exactly `A`, plus `A + 1` iff `Tie ε p : δ·σ(p^A) = 1`.
   A tie forces `p^ε ∈ ℚ` (`tie_rpow_rat`) and `ε < 1` (`tie_lt_one`). If `p^(1+ε) > p + 1` the only maximizing
   exponent is `0` (`isMaxExp_iff_of_large`).
3. `isMaxG_iff`: `n ≥ 1` maximizes `g ε` over `n ≥ 1` iff every exponent `v_p(n)` maximizes `g ε (p^·)`.
4. `not_three_ties` (six exponentials, via `int_of_three_primes_rpow_rat`): no three distinct primes tie, so
   `encard_maximizers_le_four`: `{n | n maximizes g ε over n ≥ 1}.encard ≤ 4`.

The mathematics is Alaoglu–Erdős (1944, §§3–4); the six exponentials theorem is Lang–Ramachandra's.
-/

open scoped ArithmeticFunction.sigma
open Real

namespace CARatiosFC

/-- `g ε n = σ(n) / n^(1+ε)`, the quantity in formal-conjectures' colossally abundant definitions. -/
noncomputable def gEps (ε : ℝ) (n : ℕ) : ℝ := (σ 1 n : ℝ) / (n : ℝ) ^ (1 + ε)

lemma gEps_one (ε : ℝ) : gEps ε 1 = 1 := by simp [gEps]

lemma gEps_mul_of_coprime (ε : ℝ) {m n : ℕ} (h : m.Coprime n) :
    gEps ε (m * n) = gEps ε m * gEps ε n := by
  unfold gEps
  rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime h]
  push_cast
  rw [Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _), mul_div_mul_comm]

lemma gEps_nonneg (ε : ℝ) (n : ℕ) : 0 ≤ gEps ε n := by
  unfold gEps; positivity

lemma gEps_pos (ε : ℝ) {n : ℕ} (hn : n ≠ 0) : 0 < gEps ε n := by
  unfold gEps
  have h1 : 0 < σ 1 n := ArithmeticFunction.sigma_pos 1 n hn
  have h1' : (0 : ℝ) < σ 1 n := by exact_mod_cast h1
  have hn' : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have := Real.rpow_pos_of_pos hn' (1 + ε)
  positivity

/-- Euler product of `g ε` over any finite set of primes containing the prime factors. -/
lemma gEps_eq_prod (ε : ℝ) {n : ℕ} (hn : n ≠ 0) {P : Finset ℕ} (hP : n.primeFactors ⊆ P) :
    gEps ε n = ∏ p ∈ P, gEps ε (p ^ n.factorization p) := by
  rw [Nat.multiplicative_factorization (gEps ε) (fun x y h => gEps_mul_of_coprime ε h) (gEps_one ε) hn]
  exact Finsupp.prod_of_support_subset _ (by rwa [Nat.support_factorization]) _
    (fun p _ => by simp [gEps_one])

/-! ## One prime -/

/-- `σ(p^a)` as a real number. -/
noncomputable def sig (p a : ℕ) : ℝ := (σ 1 (p ^ a) : ℝ)

lemma sigma_prime_pow_succ {p : ℕ} (hp : p.Prime) (a : ℕ) :
    σ 1 (p ^ (a + 1)) = p * σ 1 (p ^ a) + 1 := by
  rw [ArithmeticFunction.sigma_one_apply_prime_pow hp, ArithmeticFunction.sigma_one_apply_prime_pow hp,
    Finset.sum_range_succ', Finset.mul_sum]
  simp [pow_succ, mul_comm]

lemma sig_zero (p : ℕ) : sig p 0 = 1 := by simp [sig]

lemma sig_succ {p : ℕ} (hp : p.Prime) (a : ℕ) : sig p (a + 1) = p * sig p a + 1 := by
  unfold sig; rw [sigma_prime_pow_succ hp]; push_cast; ring

lemma sig_nonneg (p a : ℕ) : 0 ≤ sig p a := by unfold sig; positivity

lemma sig_ge {p : ℕ} (hp : p.Prime) : ∀ a : ℕ, (a : ℝ) + 1 ≤ sig p a
  | 0 => by simp [sig_zero]
  | a + 1 => by
    have ih := sig_ge hp a
    have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_lt.le
    rw [sig_succ hp]; push_cast
    nlinarith [sig_nonneg p a]

lemma sig_pos {p : ℕ} (hp : p.Prime) (a : ℕ) : 0 < sig p a := by
  have := sig_ge hp a; have : (0 : ℝ) ≤ a := Nat.cast_nonneg a; linarith

lemma sig_strictMono {p : ℕ} (hp : p.Prime) : StrictMono (sig p) := by
  refine strictMono_nat_of_lt_succ fun a => ?_
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_lt.le
  rw [sig_succ hp]; nlinarith [sig_nonneg p a]

lemma gEps_prime_pow (ε : ℝ) (p a : ℕ) : gEps ε (p ^ a) = sig p a / ((p : ℝ) ^ (1 + ε)) ^ a := by
  unfold gEps sig
  push_cast
  rw [Real.rpow_pow_comm (Nat.cast_nonneg p)]

/-- `c = p^(1+ε)` and `δ = c - p`. -/
noncomputable def delta (ε : ℝ) (p : ℕ) : ℝ := (p : ℝ) ^ (1 + ε) - p

lemma delta_pos {ε : ℝ} (hε : 0 < ε) {p : ℕ} (hp : p.Prime) : 0 < delta ε p := by
  unfold delta
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have := Real.rpow_lt_rpow_of_exponent_lt hp1 (show (1 : ℝ) < 1 + ε by linarith)
  rw [Real.rpow_one] at this
  linarith

lemma gEps_succ_sub (ε : ℝ) {p : ℕ} (hp : p.Prime) (a : ℕ) :
    gEps ε (p ^ (a + 1)) - gEps ε (p ^ a) =
      (1 - delta ε p * sig p a) / ((p : ℝ) ^ (1 + ε)) ^ (a + 1) := by
  rw [gEps_prime_pow, gEps_prime_pow, sig_succ hp]
  have hc : 0 < (p : ℝ) ^ (1 + ε) := Real.rpow_pos_of_pos (by exact_mod_cast hp.pos) _
  unfold delta
  field_simp
  ring

/-- The largest exponent at which `a ↦ g ε (p^a)` is still rising: `min {a | 1 ≤ δ σ(p^a)}`. -/
noncomputable def topExp (ε : ℝ) (p : ℕ) : ℕ := sInf {a : ℕ | 1 ≤ delta ε p * sig p a}

/-- `p` ties: two consecutive exponents both maximize `g ε (p^·)`. -/
def Tie (ε : ℝ) (p : ℕ) : Prop := delta ε p * sig p (topExp ε p) = 1

lemma topExp_set_nonempty {ε : ℝ} (hε : 0 < ε) {p : ℕ} (hp : p.Prime) :
    {a : ℕ | 1 ≤ delta ε p * sig p a}.Nonempty := by
  have hδ := delta_pos hε hp
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / delta ε p)
  refine ⟨n, ?_⟩
  have h1 : 1 < n * delta ε p := (div_lt_iff₀ hδ).mp hn
  have h2 := sig_ge hp n
  show 1 ≤ delta ε p * sig p n
  nlinarith

lemma one_le_topExp {ε : ℝ} (hε : 0 < ε) {p : ℕ} (hp : p.Prime) :
    1 ≤ delta ε p * sig p (topExp ε p) :=
  Nat.sInf_mem (topExp_set_nonempty hε hp)

lemma lt_one_of_lt_topExp {ε : ℝ} {p a : ℕ} (h : a < topExp ε p) : delta ε p * sig p a < 1 :=
  not_le.mp (Nat.notMem_of_lt_sInf h)

/-- Exponents maximizing `g ε (p^·)`. -/
def IsMaxExp (ε : ℝ) (p a : ℕ) : Prop := ∀ b : ℕ, gEps ε (p ^ b) ≤ gEps ε (p ^ a)

/-- Per-prime argmax: `{A}` or, exactly when `p` ties, `{A, A + 1}`. -/
theorem isMaxExp_iff {ε : ℝ} (hε : 0 < ε) {p : ℕ} (hp : p.Prime) (a : ℕ) :
    IsMaxExp ε p a ↔ a = topExp ε p ∨ (Tie ε p ∧ a = topExp ε p + 1) := by
  set A := topExp ε p with hAdef
  set f : ℕ → ℝ := fun b => gEps ε (p ^ b) with hf
  have hδ := delta_pos hε hp
  have hc : 0 < (p : ℝ) ^ (1 + ε) := Real.rpow_pos_of_pos (by exact_mod_cast hp.pos) _
  have hden : ∀ k : ℕ, 0 < ((p : ℝ) ^ (1 + ε)) ^ (k + 1) := fun k => pow_pos hc _
  have hdiff : ∀ k, f (k + 1) - f k = (1 - delta ε p * sig p k) / ((p : ℝ) ^ (1 + ε)) ^ (k + 1) :=
    fun k => gEps_succ_sub ε hp k
  have up : ∀ k, k < A → f k < f (k + 1) := by
    intro k hk
    have h1 := lt_one_of_lt_topExp hk
    have : 0 < f (k + 1) - f k := by rw [hdiff]; exact div_pos (by linarith) (hden k)
    linarith
  have down : ∀ k, A + 1 ≤ k → f (k + 1) < f k := by
    intro k hk
    have h1 := one_le_topExp hε hp
    have h2 : sig p A < sig p k := sig_strictMono hp (by omega)
    have h3 : 1 < delta ε p * sig p k := by nlinarith
    have : f (k + 1) - f k < 0 := by rw [hdiff]; exact div_neg_of_neg_of_pos (by linarith) (hden k)
    linarith
  have step_le : f (A + 1) ≤ f A := by
    have h1 := one_le_topExp hε hp
    have : f (A + 1) - f A ≤ 0 := by rw [hdiff]; exact div_nonpos_of_nonpos_of_nonneg (by linarith) (hden A).le
    linarith
  have step_eq : f (A + 1) = f A ↔ Tie ε p := by
    have e := hdiff A
    constructor
    · intro h
      rw [h, sub_self] at e
      have := (div_eq_zero_iff.mp e.symm).resolve_right (hden A).ne'
      show delta ε p * sig p A = 1
      linarith
    · intro h
      have h' : delta ε p * sig p A = 1 := h
      rw [h', sub_self, zero_div, sub_eq_zero] at e
      exact e
  have up_chain : ∀ d b, b + d < A → f b < f (b + d + 1) := by
    intro d
    induction d with
    | zero => intro b hb; simpa using up b (by omega)
    | succ d ih =>
      intro b hb
      have h1 := ih b (by omega)
      have h2 := up (b + d + 1) (by omega)
      have e : b + (d + 1) + 1 = b + d + 1 + 1 := by ring
      rw [e]; linarith
  have below : ∀ b, b < A → f b < f A := by
    intro b hb
    have := up_chain (A - b - 1) b (by omega)
    have e : b + (A - b - 1) + 1 = A := by omega
    rwa [e] at this
  have down_chain : ∀ d, f (A + 1 + d + 1) < f (A + 1) := by
    intro d
    induction d with
    | zero => simpa using down (A + 1) le_rfl
    | succ d ih =>
      have h2 := down (A + 1 + d + 1) (by omega)
      have e : A + 1 + (d + 1) + 1 = A + 1 + d + 1 + 1 := by ring
      rw [e]; linarith
  have above : ∀ b, A + 1 < b → f b < f (A + 1) := by
    intro b hb
    have := down_chain (b - A - 2)
    have e : A + 1 + (b - A - 2) + 1 = b := by omega
    rwa [e] at this
  have hAmax : ∀ b, f b ≤ f A := by
    intro b
    rcases lt_trichotomy b A with h | h | h
    · exact (below b h).le
    · rw [h]
    · rcases Nat.lt_or_ge (A + 1) b with h' | h'
      · linarith [above b h']
      · have : b = A + 1 := by omega
        rw [this]; exact step_le
  constructor
  · intro hmax
    have hmax' : ∀ b, f b ≤ f a := hmax
    rcases lt_trichotomy a A with h | h | h
    · linarith [below a h, hmax' A]
    · exact Or.inl h
    · rcases Nat.lt_or_ge (A + 1) a with h' | h'
      · linarith [above a h', hmax' A]
      · have ha : a = A + 1 := by omega
        refine Or.inr ⟨step_eq.mp ?_, ha⟩
        rw [ha] at hmax'
        exact le_antisymm step_le (hmax' A)
  · rintro (h | ⟨ht, h⟩)
    · intro b; rw [h]; exact hAmax b
    · intro b
      show f b ≤ f a
      rw [h, step_eq.mpr ht]; exact hAmax b

/-- Large primes (`p^(1+ε) > p + 1`): the only maximizing exponent is `0`. -/
theorem isMaxExp_iff_of_large {ε : ℝ} (hε : 0 < ε) {p : ℕ} (hp : p.Prime)
    (hlarge : (p : ℝ) + 1 < (p : ℝ) ^ (1 + ε)) (a : ℕ) : IsMaxExp ε p a ↔ a = 0 := by
  have hδ : 1 < delta ε p := by unfold delta; linarith
  have h0 : topExp ε p = 0 := by
    apply Nat.eq_zero_of_le_zero
    exact Nat.sInf_le (show 1 ≤ delta ε p * sig p 0 by rw [sig_zero, mul_one]; exact hδ.le)
  have hnt : ¬ Tie ε p := by
    unfold Tie; rw [h0, sig_zero, mul_one]; exact hδ.ne'
  rw [isMaxExp_iff hε hp, h0]
  simp [hnt]

lemma tie_delta {ε : ℝ} {p : ℕ} (ht : Tie ε p) : (p : ℝ) ^ (1 + ε) = p + 1 / sig p (topExp ε p) := by
  have h : delta ε p * sig p (topExp ε p) = 1 := ht
  unfold delta at h
  have hs : sig p (topExp ε p) ≠ 0 := by
    intro h0; rw [h0, mul_zero] at h; exact zero_ne_one h
  field_simp
  linarith

/-- A tie makes `p^ε` rational. -/
theorem tie_rpow_rat {ε : ℝ} {p : ℕ} (hp : p.Prime) (ht : Tie ε p) : ∃ x : ℚ, (p : ℝ) ^ ε = x := by
  have h := tie_delta ht
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  rw [Real.rpow_add hp0, Real.rpow_one] at h
  refine ⟨((p : ℚ) + 1 / (σ 1 (p ^ topExp ε p) : ℚ)) / p, ?_⟩
  push_cast
  unfold sig at h
  field_simp
  linarith

/-- A tie forces `ε < 1`. -/
theorem tie_lt_one {ε : ℝ} {p : ℕ} (hp : p.Prime) (ht : Tie ε p) : ε < 1 := by
  have h := tie_delta ht
  have hs1 : 1 ≤ sig p (topExp ε p) := by have := sig_ge hp (topExp ε p); have := Nat.cast_nonneg (α := ℝ) (topExp ε p); linarith
  have hinv : 1 / sig p (topExp ε p) ≤ 1 := by rw [div_le_one (by linarith)]; exact hs1
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp1 : (1 : ℝ) < p := by linarith
  have hlt : (p : ℝ) ^ (1 + ε) < (p : ℝ) ^ (2 : ℝ) := by
    rw [h, Real.rpow_two]; nlinarith
  have := (Real.rpow_lt_rpow_left_iff hp1).mp hlt
  linarith

/-- Six exponentials: no three distinct primes tie for the same `ε > 0`. -/
theorem not_three_ties {ε : ℝ} (hε : 0 < ε) {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) (tp : Tie ε p) (tq : Tie ε q) (tr : Tie ε r) : False := by
  obtain ⟨k, hk⟩ := int_of_three_primes_rpow_rat hp hq hr hpq hpr hqr
    (tie_rpow_rat hp tp) (tie_rpow_rat hq tq) (tie_rpow_rat hr tr)
  have h1 := tie_lt_one hp tp
  rw [hk] at hε h1
  have a : (0 : ℤ) < k := by exact_mod_cast hε
  have b : k < (1 : ℤ) := by exact_mod_cast h1
  omega

/-- All tied primes lie in a set `{q, r}`. -/
theorem ties_subset_pair {ε : ℝ} (hε : 0 < ε) : ∃ q r : ℕ, ∀ p, p.Prime → Tie ε p → p = q ∨ p = r := by
  classical
  by_cases h1 : ∃ q, q.Prime ∧ Tie ε q
  · obtain ⟨q, hq, tq⟩ := h1
    by_cases h2 : ∃ r, r.Prime ∧ Tie ε r ∧ r ≠ q
    · obtain ⟨r, hr, tr, hrq⟩ := h2
      refine ⟨q, r, fun p hp tp => ?_⟩
      by_contra hne
      push Not at hne
      exact not_three_ties hε hq hr hp hrq.symm (Ne.symm hne.1) (Ne.symm hne.2) tq tr tp
    · refine ⟨q, q, fun p hp tp => Or.inl ?_⟩
      by_contra hne
      exact h2 ⟨p, hp, tp, hne⟩
  · exact ⟨0, 0, fun p hp tp => (h1 ⟨p, hp, tp⟩).elim⟩

/-! ## Global maximizers -/

/-- `n ≥ 1` maximizes `g ε` over all `m ≥ 1`. -/
def IsMaxG (ε : ℝ) (n : ℕ) : Prop := 1 ≤ n ∧ ∀ m : ℕ, 1 ≤ m → gEps ε m ≤ gEps ε n

/-- Global argmax = product of the per-prime argmaxes. -/
theorem isMaxG_iff (ε : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    IsMaxG ε n ↔ ∀ p, p.Prime → IsMaxExp ε p (n.factorization p) := by
  have hn0 : n ≠ 0 := by omega
  constructor
  · rintro ⟨-, hmax⟩ p hp b
    by_contra hlt
    push Not at hlt
    set a := n.factorization p
    set k := n / p ^ a with hk
    have hnk : p ^ a * k = n := Nat.ordProj_mul_ordCompl_eq_self n p
    have hk0 : k ≠ 0 := (Nat.ordCompl_pos p hn0).ne'
    have hcop : (p ^ b).Coprime k := (Nat.coprime_ordCompl hp hn0).pow_left b
    have hcop' : (p ^ a).Coprime k := (Nat.coprime_ordCompl hp hn0).pow_left a
    have hm : 1 ≤ p ^ b * k := Nat.one_le_iff_ne_zero.mpr (mul_ne_zero (pow_ne_zero _ hp.ne_zero) hk0)
    have h1 := hmax _ hm
    rw [gEps_mul_of_coprime ε hcop, ← hnk, gEps_mul_of_coprime ε hcop'] at h1
    have := gEps_pos ε hk0
    nlinarith
  · intro h
    refine ⟨hn, fun m hm => ?_⟩
    have hm0 : m ≠ 0 := by omega
    rw [gEps_eq_prod ε hm0 (Finset.subset_union_left (s₂ := n.primeFactors)),
      gEps_eq_prod ε hn0 (Finset.subset_union_right (s₁ := m.primeFactors))]
    refine Finset.prod_le_prod₀ (fun _ _ => gEps_nonneg _ _) fun p hp => ?_
    have hpp : p.Prime := by
      rcases Finset.mem_union.mp hp with h' | h' <;> exact Nat.prime_of_mem_primeFactors h'
    exact h p hpp _

/-- At most four `n ≥ 1` maximize `σ(n)/n^(1+ε)`, for every `ε > 0`. -/
theorem encard_maximizers_le_four {ε : ℝ} (hε : 0 < ε) : {n : ℕ | IsMaxG ε n}.encard ≤ 4 := by
  obtain ⟨q, r, hqr⟩ := ties_subset_pair hε
  set f : ℕ → Bool × Bool :=
    fun n => (decide (n.factorization q = topExp ε q), decide (n.factorization r = topExp ε r)) with hf
  have hinj : Set.InjOn f {n : ℕ | IsMaxG ε n} := by
    intro n hn n' hn' hfn
    have hn0 : n ≠ 0 := by have := hn.1; omega
    have hn0' : n' ≠ 0 := by have := hn'.1; omega
    have key : ∀ p, p.Prime → n.factorization p = n'.factorization p := by
      intro p hp
      have h1 := (isMaxExp_iff hε hp _).mp ((isMaxG_iff ε hn.1).mp hn p hp)
      have h2 := (isMaxExp_iff hε hp _).mp ((isMaxG_iff ε hn'.1).mp hn' p hp)
      by_cases ht : Tie ε p
      · have hsame : (n.factorization p = topExp ε p ↔ n'.factorization p = topExp ε p) := by
          rcases hqr p hp ht with rfl | rfl
          · have := congrArg Prod.fst hfn
            simpa [hf] using this
          · have := congrArg Prod.snd hfn
            simpa [hf] using this
        rcases h1 with h1 | ⟨-, h1⟩ <;> rcases h2 with h2 | ⟨-, h2⟩
        · omega
        · exact absurd (hsame.mp h1) (by omega)
        · exact absurd (hsame.mpr h2) (by omega)
        · omega
      · simp only [ht, false_and, or_false] at h1 h2
        omega
    exact Nat.eq_of_factorization_eq hn0 hn0' fun p => by
      by_cases hp : p.Prime
      · exact key p hp
      · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
  calc {n : ℕ | IsMaxG ε n}.encard = (f '' {n : ℕ | IsMaxG ε n}).encard := hinj.encard_image.symm
    _ ≤ (Set.univ : Set (Bool × Bool)).encard := Set.encard_le_encard (Set.subset_univ _)
    _ = 4 := by simp [Set.encard_univ]

/-! ## Non-vacuity: the tie branch occurs (`p = 2`, `2^(1+ε) = 3`) -/

lemma delta_two_tie : delta (Real.logb 2 3 - 1) 2 = 1 := by
  unfold delta
  rw [show (1 : ℝ) + (Real.logb 2 3 - 1) = Real.logb 2 3 by ring]
  push_cast
  rw [Real.rpow_logb (by norm_num) (by norm_num) (by norm_num)]
  norm_num

lemma topExp_two_tie : topExp (Real.logb 2 3 - 1) 2 = 0 :=
  Nat.eq_zero_of_le_zero (Nat.sInf_le (show 1 ≤ delta _ 2 * sig 2 0 by rw [delta_two_tie, sig_zero]; norm_num))

/-- At `ε = log₂ 3 - 1 > 0` the prime `2` ties: exponents `0` and `1` both maximize. -/
theorem tie_two : Tie (Real.logb 2 3 - 1) 2 := by
  unfold Tie; rw [topExp_two_tie, delta_two_tie, sig_zero, mul_one]

lemma logb_two_three_sub_one_pos : 0 < Real.logb 2 3 - 1 := by
  have : (1 : ℝ) < Real.logb 2 3 := by
    rw [Real.lt_logb_iff_rpow_lt (by norm_num) (by norm_num)]; norm_num
  linarith

end CARatiosFC
