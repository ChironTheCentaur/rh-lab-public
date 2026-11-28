/- rh-lab attribution notice: this file contains text from another repository.
* the body of `Set.partialDensity`, specialised to ℕ: from google-deepmind/formal-conjectures (https://github.com/google-deepmind/formal-conjectures), commit 9097e2f90e66d2f6244209cb1c07f7120d17ec53,
  file `FormalConjecturesForMathlib/Data/Set/Density.lean`.
  Copyright 2025-2026 The Formal Conjectures Authors (Google DeepMind). Licensed under the Apache License, Version 2.0; see NOTICE at the repository root.
Everything else in this file is rh-lab's own (Apache-2.0). -/
import LeanClassics.ChebyshevMod4Basic

/-!
# The √p-weighted prime race modulo 4: reduction to one analytic input

Rung W1 of the weighted-bias ladder (`chebyshev-bias-mod4-2026-11-26/weighted/SCOPE_W.md`).

Target (Hayani, arXiv:2512.23302 v3, Corollary 1.2; Sheth, arXiv:2405.01512, Corollary A): under GRH for
`L(s, χ₄)` the set of `x` with `π_{1/2}(x; 4, 3) > π_{1/2}(x; 4, 1)`, where
`π_{1/2}(x; q, a) = Σ_{p ≤ x, p ≡ a (q)} p^{-1/2}`, has natural density `1`.

This file proves, with NO hypothesis, that the whole arithmetic part of that statement reduces to one analytic
input about `E(n) = Σ_{k ≤ n} χ₄(k) Λ(k) / (√k log k)`:

* `E_sub_W_ge`: `E n − W n ≥ Σ_{k ≤ n} s(k) − C`, where `W n = π_{1/2}(n;4,1) − π_{1/2}(n;4,3)` and
  `s(p²) = 1/(2p)` on prime squares (`χ₄(p²) = 1` for odd `p`), so the right side tends to `+∞`
  (`tendsto_S`, from the divergence of `Σ 1/p`).
* `weightedLeadSet_hasDensity_one_of`: if `E` is **bounded in density** (for every `ε > 0` some `M` has
  `#{n < N : |E n| > M} ≤ ε N` for all large `N`), the weighted lead set has natural density `1`, in
  formal-conjectures' `Set.HasDensity` sense (definition copied below).

The remaining rungs (W2-W4) prove `BoundedInDensity E` from GRH for `L(s, χ₄)`.
-/

open Filter Topology
open scoped ArithmeticFunction.vonMangoldt

noncomputable section

namespace LeanClassics.ChebyshevMod4Weighted

open LeanClassics.ChebyshevMod4

/-! ### Definitions -/

/-- formal-conjectures' `Set.partialDensity` (`FormalConjecturesForMathlib/Data/Set/Density.lean` at `9097e2f9`),
specialised to `β = ℕ` with its default `A = Set.univ`; body verbatim. -/
def partialDensity (S : Set ℕ) (b : ℕ) : ℝ :=
  ((S ∩ Set.univ) ∩ Set.Iio b).ncard / (Set.univ ∩ Set.Iio b).ncard

/-- formal-conjectures' `Set.HasDensity` (same file), specialised to `β = ℕ`, `A = Set.univ`. -/
def HasDensity (S : Set ℕ) (α : ℝ) : Prop :=
  Tendsto (fun b : ℕ => partialDensity S b) atTop (𝓝 α)

/-- `π_{1/2}(x; q, a) = Σ_{p ≤ x prime, p ≡ a (mod q)} 1/√p` (Hayani (1.1)), written like
formal-conjectures' `Nat.primeCountingMod`. -/
def primeSumHalfMod (x q : ℕ) (a : ZMod q) : ℝ :=
  ∑ p ∈ (Finset.range (x + 1)).filter (fun p : ℕ => p.Prime ∧ (p : ZMod q) = a), 1 / Real.sqrt p

/-- The `n` with `π_{1/2}(n; 4, 3) > π_{1/2}(n; 4, 1)` (Hayani's `𝒫_{1/2}(4; 3, 1)`, on integers). -/
def weightedLeadSet : Set ℕ := {n : ℕ | primeSumHalfMod n 4 1 < primeSumHalfMod n 4 3}

/-- The statement of Hayani's Corollary 1.2 (without its hypothesis). -/
def WeightedBiasMod4 : Prop := HasDensity weightedLeadSet 1

/-- `W n = π_{1/2}(n; 4, 1) − π_{1/2}(n; 4, 3) = Σ_{p ≤ n} χ₄(p)/√p`. -/
def W (n : ℕ) : ℝ := primeSumHalfMod n 4 1 - primeSumHalfMod n 4 3

/-- `E n = Σ_{1 ≤ k ≤ n} χ₄(k) Λ(k) / (log k · √k)`. -/
def E (n : ℕ) : ℝ := ∑ k ∈ Finset.Icc 1 n, c4 k * Λ k / (Real.log k * Real.sqrt k)

/-- `f` is bounded outside sets of arbitrarily small upper density. -/
def BoundedInDensity (f : ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ M : ℝ, ∀ᶠ N : ℕ in atTop,
    (((Finset.range N).filter fun n => M < |f n|).card : ℝ) ≤ ε * N

lemma mem_weightedLeadSet_iff (n : ℕ) : n ∈ weightedLeadSet ↔ W n < 0 := by
  simp only [weightedLeadSet, Set.mem_ofPred_eq, W, sub_neg]

/-! ### `W` as a sum over `[1, n]` -/

lemma W_eq_sum (n : ℕ) :
    W n = ∑ k ∈ Finset.Icc 1 n, if k.Prime then c4 k / Real.sqrt k else 0 := by
  have hr : Finset.range (n + 1) = insert 0 (Finset.Icc 1 n) := by
    ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  have h0 : (0 : ℕ) ∉ Finset.Icc 1 n := by simp
  unfold W primeSumHalfMod
  rw [Finset.sum_filter, Finset.sum_filter, hr, Finset.sum_insert h0, Finset.sum_insert h0]
  simp only [Nat.not_prime_zero, false_and, ite_false, zero_add]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [natCast_zmod4_eq_one_iff, natCast_zmod4_eq_three_iff, c4, chi4Int_nat]
  by_cases hp : k.Prime
  · by_cases h1 : k % 4 = 1
    · have h3 : ¬ k % 4 = 3 := by omega
      simp [hp, h1]
    · by_cases h3 : k % 4 = 3
      · simp [hp, h3, neg_div]
      · simp [hp, h1, h3]
  · simp [hp]

/-- The `k`-th term of `E`. -/
def t (k : ℕ) : ℝ := c4 k * Λ k / (Real.log k * Real.sqrt k)

lemma E_sub_W (n : ℕ) :
    E n - W n = ∑ k ∈ Finset.Icc 1 n, if k.Prime then 0 else t k := by
  rw [W_eq_sum, E, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hp : k.Prime
  · have hlog : Real.log k ≠ 0 := (Real.log_pos (by exact_mod_cast hp.one_lt)).ne'
    rw [ArithmeticFunction.vonMangoldt_apply_prime hp]
    simp only [hp, ite_true]
    field_simp
    ring
  · simp [hp, t]

/-! ### Prime squares and the rest -/

open Classical in
/-- `s k = 1/(2√k)` if `k = p²` for a prime `p`, else `0`. -/
def s (k : ℕ) : ℝ := if ∃ p : ℕ, p.Prime ∧ k = p * p then 1 / (2 * Real.sqrt k) else 0

open Classical in
/-- `h k = 1/√k` on prime powers that are neither primes nor squares of odd primes, else `0`. -/
def h (k : ℕ) : ℝ :=
  if IsPrimePow k ∧ ¬ k.Prime ∧ ¬ (∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ k = p * p) then 1 / Real.sqrt k else 0

lemma s_nonneg (k : ℕ) : 0 ≤ s k := by
  unfold s; split_ifs <;> positivity

lemma h_nonneg (k : ℕ) : 0 ≤ h k := by
  unfold h; split_ifs <;> positivity

lemma c4_eq_one_of_mod (k : ℕ) (hk : k % 4 = 1) : c4 k = 1 := by
  rw [c4, chi4Int_nat, if_pos hk]; norm_num

lemma c4_eq_zero_of_even (k : ℕ) (hk : k % 2 = 0) : c4 k = 0 := by
  have h' : k % 4 = 0 ∨ k % 4 = 2 := by omega
  rw [c4, chi4Int_nat]
  split_ifs <;> first | omega | norm_num

lemma abs_t_le (k : ℕ) : |t k| ≤ 1 / Real.sqrt k := by
  unfold t
  have hΛ : 0 ≤ Λ k := ArithmeticFunction.vonMangoldt_nonneg
  have hlog : 0 ≤ Real.log k := Real.log_natCast_nonneg k
  have hsq : 0 ≤ Real.sqrt k := Real.sqrt_nonneg _
  rw [abs_div, abs_mul, abs_of_nonneg hΛ, abs_of_nonneg (mul_nonneg hlog hsq)]
  rcases eq_or_lt_of_le hlog with h0 | hpos
  · rw [← h0, zero_mul, div_zero]; positivity
  rcases eq_or_lt_of_le hsq with h0 | hspos
  · rw [← h0, mul_zero, div_zero]; positivity
  rw [div_le_div_iff₀ (mul_pos hpos hspos) hspos, one_mul]
  calc |c4 k| * Λ k * Real.sqrt k ≤ 1 * Real.log k * Real.sqrt k := by
        gcongr
        · exact abs_c4_le_one k
        · exact ArithmeticFunction.vonMangoldt_le_log
    _ = Real.log k * Real.sqrt k := by ring

/-- On non-primes, `t k ≥ s k − h k`. -/
lemma t_ge (k : ℕ) (hk : ¬ k.Prime) : s k - h k ≤ t k := by
  by_cases hsq : ∃ p : ℕ, p.Prime ∧ k = p * p
  · obtain ⟨p, hp, rfl⟩ := hsq
    have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
    have hsqrt : Real.sqrt ((p * p : ℕ) : ℝ) = p := by
      push_cast; exact Real.sqrt_mul_self (by linarith)
    have hlogp : 0 < Real.log p := Real.log_pos hp1
    have hΛ : Λ (p * p) = Real.log p := by
      rw [← pow_two, ArithmeticFunction.vonMangoldt_apply_pow two_ne_zero,
        ArithmeticFunction.vonMangoldt_apply_prime hp]
    have hlogk : Real.log ((p * p : ℕ) : ℝ) = 2 * Real.log p := by
      push_cast; rw [Real.log_mul (by linarith) (by linarith)]; ring
    have hs : s (p * p) = 1 / (2 * p) := by
      unfold s; rw [if_pos ⟨p, hp, rfl⟩, hsqrt]
    rcases eq_or_ne p 2 with rfl | hp2
    · -- `k = 4`: `t 4 = 0`, `s 4 = 1/4`, `h 4 = 1/2`
      have ht : t (2 * 2) = 0 := by unfold t; rw [c4_eq_zero_of_even _ (by norm_num)]; simp
      have hh : h (2 * 2) = 1 / 2 := by
        unfold h
        rw [if_pos]
        · norm_num
        refine ⟨?_, hk, ?_⟩
        · rw [isPrimePow_nat_iff]; exact ⟨2, 2, Nat.prime_two, by norm_num, by norm_num⟩
        · rintro ⟨q, hq, hq2, hqq⟩
          have : q ≤ 2 := by nlinarith
          have := hq.two_le; omega
      rw [ht, hh, hs]; norm_num
    · -- odd `p`: `χ₄(p²) = 1`, `t = 1/(2p) = s`, `h = 0`
      have hodd : p % 2 = 1 := (hp.eq_one_or_self_of_dvd 2 |>.mt (by omega) |> fun _ =>
        Nat.odd_iff.mp (hp.odd_of_ne_two hp2))
      have hmod : p * p % 4 = 1 := by
        have : p % 4 = 1 ∨ p % 4 = 3 := by omega
        rcases this with h' | h' <;> simp [Nat.mul_mod, h']
      have hh : h (p * p) = 0 := by
        unfold h; rw [if_neg]; rintro ⟨_, _, hn⟩; exact hn ⟨p, hp, hp2, rfl⟩
      have ht : t (p * p) = 1 / (2 * p) := by
        unfold t
        rw [c4_eq_one_of_mod _ hmod, hΛ, hlogk, hsqrt]
        field_simp
      rw [hs, hh, ht, sub_zero]
  · have hs : s k = 0 := by unfold s; rw [if_neg hsq]
    rw [hs, zero_sub]
    by_cases hΛ : Λ k = 0
    · have : t k = 0 := by unfold t; rw [hΛ]; simp
      rw [this, neg_nonpos]; exact h_nonneg k
    · have hpp : IsPrimePow k := ArithmeticFunction.vonMangoldt_ne_zero_iff.mp hΛ
      have hh : h k = 1 / Real.sqrt k := by
        unfold h; rw [if_pos]
        refine ⟨hpp, hk, ?_⟩
        rintro ⟨p, hp, _, rfl⟩; exact hsq ⟨p, hp, rfl⟩
      rw [hh]
      exact neg_le_of_abs_le (abs_t_le k)

/-! ### `Σ h` is bounded -/

/-- `C_h = 1/2 + 4 Σ_{a} a^{-3/2}`. -/
def Ch : ℝ := 1 / 2 + 4 * ∑' a : ℕ, ((a : ℝ) ^ (3 / 2 : ℝ))⁻¹

lemma summable_three_halves : Summable fun a : ℕ => ((a : ℝ) ^ (3 / 2 : ℝ))⁻¹ :=
  Real.summable_nat_rpow_inv.mpr (by norm_num)

/-- `Σ_{3 ≤ m ≤ n} a^{-m/2} ≤ 4 a^{-3/2}` for `a ≥ 2`. -/
lemma inner_le (a n : ℕ) (ha : 2 ≤ a) :
    ∑ m ∈ Finset.Icc 3 n, 1 / Real.sqrt ((a : ℝ) ^ m) ≤ 4 * ((a : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by
  have ha' : (2 : ℝ) ≤ a := by exact_mod_cast ha
  have ha0 : (0 : ℝ) < a := by linarith
  set r : ℝ := 1 / Real.sqrt a with hr
  have hsa : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha0
  have hr0 : 0 ≤ r := by positivity
  have hsqrt2 : (4 / 3 : ℝ) ≤ Real.sqrt a := by
    rw [Real.le_sqrt (by norm_num) ha0.le]; linarith
  have hr34 : r ≤ 3 / 4 := by
    rw [hr, div_le_iff₀ hsa]; linarith
  have hterm : ∀ m : ℕ, 1 / Real.sqrt ((a : ℝ) ^ m) = r ^ m := by
    intro m
    have hp : (a : ℝ) ^ m = (Real.sqrt a ^ m) ^ 2 := by
      rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt ha0.le]
    rw [hr, div_pow, one_pow, hp, Real.sqrt_sq (by positivity)]
  have hIcc : Finset.Icc 3 n = Finset.Ico 3 (n + 1) := by
    ext m; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
  rw [Finset.sum_congr rfl fun m _ => hterm m, hIcc]
  have hgeo := geom_sum_Ico_le_of_lt_one (m := 3) (n := n + 1) hr0 (by linarith : r < 1)
  have hr3 : r ^ 3 = ((a : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by
    rw [hr, div_pow, one_pow, one_div, Real.sqrt_eq_rpow, ← Real.rpow_natCast,
      ← Real.rpow_mul ha0.le]
    norm_num
  calc ∑ i ∈ Finset.Ico 3 (n + 1), r ^ i ≤ r ^ 3 / (1 - r) := hgeo
    _ ≤ r ^ 3 / (1 / 4) := by
        apply div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith)
    _ = 4 * ((a : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by rw [hr3]; ring

lemma sum_h_le (n : ℕ) : ∑ k ∈ Finset.Icc 1 n, h k ≤ Ch := by
  classical
  set P : Finset (ℕ × ℕ) := Finset.Icc 2 n ×ˢ Finset.Icc 3 n
  -- the support of `h` in `[1, n]` lies in `{4} ∪ {a^m : 2 ≤ a ≤ n, 3 ≤ m ≤ n}`
  have hsub : (Finset.Icc 1 n).filter (fun k => h k ≠ 0) ⊆
      insert 4 (P.image fun q => q.1 ^ q.2) := by
    intro k hk
    rw [Finset.mem_filter, Finset.mem_Icc] at hk
    obtain ⟨⟨_, hkn⟩, hk0⟩ := hk
    unfold h at hk0
    split_ifs at hk0 with hc
    swap; · exact absurd rfl hk0
    obtain ⟨hpp, hnp, hnsq⟩ := hc
    obtain ⟨p, m, hp, hm, rfl⟩ := (isPrimePow_nat_iff _).mp hpp
    rcases (show m = 1 ∨ m = 2 ∨ 3 ≤ m by omega) with rfl | rfl | hm3
    · exact absurd (by simpa using hp) hnp
    · rcases eq_or_ne p 2 with rfl | hp2
      · simp
      · exact absurd ⟨p, hp, hp2, sq p⟩ hnsq
    · refine Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨(p, m), ?_, rfl⟩)
      have hp2 := hp.two_le
      have hple : p ≤ p ^ m := Nat.le_self_pow (by omega) p
      have hmle : m < p ^ m := lt_of_lt_of_le (Nat.lt_two_pow_self) (Nat.pow_le_pow_left hp2 m)
      simp only [P, Finset.mem_product, Finset.mem_Icc]
      omega
  have hnn : ∀ k, 0 ≤ h k := h_nonneg
  calc ∑ k ∈ Finset.Icc 1 n, h k
      = ∑ k ∈ (Finset.Icc 1 n).filter (fun k => h k ≠ 0), h k := (Finset.sum_filter_ne_zero _).symm
    _ ≤ ∑ k ∈ insert 4 (P.image fun q => q.1 ^ q.2), h k :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ => hnn k
    _ ≤ h 4 + ∑ k ∈ P.image (fun q => q.1 ^ q.2), h k := by
        by_cases h4 : 4 ∈ P.image (fun q => q.1 ^ q.2)
        · rw [Finset.insert_eq_of_mem h4]; linarith [hnn 4]
        · rw [Finset.sum_insert h4]
    _ ≤ 1 / 2 + ∑ q ∈ P, h (q.1 ^ q.2) := by
        gcongr
        · unfold h; split_ifs <;> norm_num
        · exact Finset.sum_image_le_of_nonneg fun k _ => hnn k
    _ ≤ 1 / 2 + ∑ q ∈ P, 1 / Real.sqrt ((q.1 : ℝ) ^ q.2) := by
        gcongr with q _
        unfold h; split_ifs
        · push_cast; exact le_rfl
        · positivity
    _ = 1 / 2 + ∑ a ∈ Finset.Icc 2 n, ∑ m ∈ Finset.Icc 3 n, 1 / Real.sqrt ((a : ℝ) ^ m) := by
        rw [Finset.sum_product]
    _ ≤ 1 / 2 + ∑ a ∈ Finset.Icc 2 n, 4 * ((a : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by
        gcongr with a ha
        exact inner_le a n (Finset.mem_Icc.mp ha).1
    _ ≤ Ch := by
        unfold Ch
        rw [← Finset.mul_sum]
        gcongr
        exact summable_three_halves.sum_le_tsum _ fun a _ => by positivity

/-! ### `E − W ≥ Σ s − C_h`, and `Σ s → ∞` -/

/-- `S n = Σ_{k ≤ n} s k = (1/2) Σ_{p prime, p² ≤ n} 1/p`. -/
def S (n : ℕ) : ℝ := ∑ k ∈ Finset.Icc 1 n, s k

theorem E_sub_W_ge (n : ℕ) : S n - Ch ≤ E n - W n := by
  rw [E_sub_W]
  calc S n - Ch ≤ S n - ∑ k ∈ Finset.Icc 1 n, h k := by linarith [sum_h_le n]
    _ = ∑ k ∈ Finset.Icc 1 n, (s k - h k) := by rw [S, Finset.sum_sub_distrib]
    _ ≤ ∑ k ∈ Finset.Icc 1 n, if k.Prime then 0 else t k := by
        refine Finset.sum_le_sum fun k _ => ?_
        by_cases hp : k.Prime
        · have hs : s k = 0 := by
            unfold s; rw [if_neg]
            rintro ⟨p, hp', rfl⟩
            exact Nat.not_prime_mul hp'.one_lt.ne' hp'.one_lt.ne' hp
          rw [if_pos hp, hs, zero_sub, neg_nonpos]; exact h_nonneg k
        · rw [if_neg hp]; exact t_ge k hp

/-- `Σ_{p ≤ m prime} 1/p`. -/
def T (m : ℕ) : ℝ := ∑ i ∈ Finset.range m, Set.indicator {p : ℕ | p.Prime} (fun n : ℕ => (1 : ℝ) / n) i

lemma tendsto_T : Tendsto T atTop atTop := by
  have hnn : ∀ n, 0 ≤ Set.indicator {p : ℕ | p.Prime} (fun n : ℕ => (1 : ℝ) / n) n := fun n =>
    Set.indicator_nonneg (fun _ _ => by positivity) n
  exact (not_summable_iff_tendsto_nat_atTop_of_nonneg hnn).mp not_summable_one_div_on_primes

lemma T_le_S (n : ℕ) : T (Nat.sqrt n + 1) / 2 ≤ S n := by
  classical
  set F := (Finset.range (Nat.sqrt n + 1)).filter Nat.Prime
  have hT : T (Nat.sqrt n + 1) = ∑ p ∈ F, (1 : ℝ) / p := by
    unfold T; rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [Set.indicator_apply]
  have hinj : Set.InjOn (fun p : ℕ => p * p) F := by
    intro a _ b _ hab; exact Nat.mul_self_inj.mp hab
  have hsub : F.image (fun p : ℕ => p * p) ⊆ Finset.Icc 1 n := by
    intro k hk
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hk
    rw [Finset.mem_filter, Finset.mem_range] at hp
    rw [Finset.mem_Icc]
    have := hp.2.two_le
    refine ⟨by nlinarith, Nat.le_sqrt.mp (by omega)⟩
  calc T (Nat.sqrt n + 1) / 2 = ∑ p ∈ F, s (p * p) := by
        rw [hT, Finset.sum_div]
        refine Finset.sum_congr rfl fun p hp => ?_
        have hp' := (Finset.mem_filter.mp hp).2
        have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
        unfold s; rw [if_pos ⟨p, hp', rfl⟩]
        push_cast; rw [Real.sqrt_mul_self hp0]; ring
    _ = ∑ k ∈ F.image (fun p : ℕ => p * p), s k := (Finset.sum_image hinj).symm
    _ ≤ S n := Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ => s_nonneg k

lemma tendsto_S : Tendsto S atTop atTop := by
  have hsq : Tendsto (fun n : ℕ => Nat.sqrt n + 1) atTop atTop :=
    tendsto_atTop_atTop.2 fun b => ⟨b * b, fun n hn => by have := Nat.le_sqrt.2 hn; omega⟩
  have h2 : Tendsto (fun n : ℕ => T (Nat.sqrt n + 1) / 2) atTop atTop :=
    (tendsto_T.comp hsq).atTop_div_const (by norm_num)
  exact tendsto_atTop_mono T_le_S h2

/-- For every `M`, eventually `|E n| ≤ M` forces `n` into the weighted lead set. -/
theorem eventually_mem_of_abs_E_le (M : ℝ) :
    ∀ᶠ n : ℕ in atTop, |E n| ≤ M → n ∈ weightedLeadSet := by
  filter_upwards [tendsto_S.eventually_gt_atTop (M + Ch)] with n hn hE
  rw [mem_weightedLeadSet_iff]
  have := E_sub_W_ge n
  have := (abs_le.mp hE).2
  linarith

/-! ### Density -/

lemma partialDensity_eq (S' : Set ℕ) [DecidablePred (· ∈ S')] (b : ℕ) :
    partialDensity S' b = (((Finset.range b).filter (· ∈ S')).card : ℝ) / b := by
  unfold partialDensity
  rw [Set.inter_univ, Set.univ_inter, ← Finset.coe_range, Set.ncard_coe_finset, Finset.card_range]
  congr 2
  rw [show S' ∩ ↑(Finset.range b) = ↑((Finset.range b).filter (· ∈ S')) by
    ext k; simp [and_comm], Set.ncard_coe_finset]

/-- **W1.** If `E` is bounded in density, the √p-weighted lead set mod 4 has natural density `1`. -/
theorem weightedLeadSet_hasDensity_one_of (hE : BoundedInDensity E) : WeightedBiasMod4 := by
  classical
  unfold WeightedBiasMod4 HasDensity
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨M, hM⟩ := hE (ε / 3) (by positivity)
  obtain ⟨n₀, hn₀⟩ := (eventually_mem_of_abs_E_le M).exists_forall_of_atTop
  obtain ⟨N₁, hN₁⟩ := hM.exists_forall_of_atTop
  obtain ⟨N₂, hN₂⟩ : ∃ N₂ : ℕ, (n₀ : ℝ) * 3 / ε < N₂ := exists_nat_gt _
  refine ⟨max (max N₁ N₂) 1, fun N hN => ?_⟩
  have hN1 : N₁ ≤ N := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hN)
  have hN2 : N₂ ≤ N := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hN)
  have hNpos : (0 : ℝ) < N := by
    have : 1 ≤ N := le_trans (le_max_right _ _) hN
    exact_mod_cast this
  rw [partialDensity_eq, Real.dist_eq]
  set G := (Finset.range N).filter (· ∈ weightedLeadSet)
  set B := (Finset.range N).filter (· ∉ weightedLeadSet)
  have hGB : G.card + B.card = N := by
    rw [Finset.card_filter_add_card_filter_not, Finset.card_range]
  have hBsub : B ⊆ Finset.range n₀ ∪ (Finset.range N).filter fun n => M < |E n| := by
    intro n hn
    rw [Finset.mem_filter] at hn
    rw [Finset.mem_union, Finset.mem_range, Finset.mem_filter]
    by_contra hc
    push Not at hc
    exact hn.2 (hn₀ n hc.1 (hc.2 hn.1))
  have hB : (B.card : ℝ) ≤ n₀ + ε / 3 * N := by
    have h1 := Finset.card_le_card hBsub
    have h2 := Finset.card_union_le (Finset.range n₀) ((Finset.range N).filter fun n => M < |E n|)
    rw [Finset.card_range] at h2
    have h3 : (B.card : ℝ) ≤ n₀ + ((Finset.range N).filter fun n => M < |E n|).card := by
      exact_mod_cast h1.trans h2
    linarith [hN₁ N hN1]
  have hn0N : (n₀ : ℝ) < ε / 3 * N := by
    have : (n₀ : ℝ) * 3 / ε < N := lt_of_lt_of_le hN₂ (by exact_mod_cast hN2)
    rw [div_lt_iff₀ hε] at this
    linarith
  have hGR : (G.card : ℝ) = N - B.card := by
    have : (G.card : ℝ) + B.card = N := by exact_mod_cast hGB
    linarith
  rw [hGR, abs_lt]
  have hBnn : (0 : ℝ) ≤ B.card := Nat.cast_nonneg _
  constructor
  · rw [lt_sub_iff_add_lt, lt_div_iff₀ hNpos]
    nlinarith
  · rw [sub_lt_iff_lt_add, div_lt_iff₀ hNpos]
    nlinarith

/-! ### Non-vacuity of the definitions -/

/-- Constants are bounded in density (so `BoundedInDensity` is satisfiable). -/
theorem boundedInDensity_const (c : ℝ) : BoundedInDensity fun _ => c := by
  intro ε hε
  refine ⟨|c|, Eventually.of_forall fun N => ?_⟩
  rw [Finset.filter_false_of_mem (fun n _ => lt_irrefl _), Finset.card_empty, Nat.cast_zero]
  positivity

/-- `n ↦ n` is not bounded in density (so `BoundedInDensity` is not trivially true). -/
theorem not_boundedInDensity_natCast : ¬ BoundedInDensity fun n => (n : ℝ) := by
  intro hb
  obtain ⟨M, hM⟩ := hb (1 / 2) (by norm_num)
  obtain ⟨m, hm⟩ := exists_nat_gt M
  obtain ⟨N, hN⟩ := (hM.and (eventually_ge_atTop (4 * m + 4))).exists
  obtain ⟨hcard, hN4⟩ := hN
  -- every `n ∈ [m, N)` is counted
  have hsub : Finset.Ico m N ⊆ (Finset.range N).filter fun n => M < |(n : ℝ)| := by
    intro n hn
    rw [Finset.mem_Ico] at hn
    rw [Finset.mem_filter, Finset.mem_range, abs_of_nonneg (Nat.cast_nonneg n)]
    exact ⟨hn.2, lt_of_lt_of_le hm (by exact_mod_cast hn.1)⟩
  have h1 := Finset.card_le_card hsub
  rw [Nat.card_Ico] at h1
  have h2 : ((N - m : ℕ) : ℝ) ≤ 1 / 2 * N := le_trans (Nat.cast_le.mpr h1) hcard
  have h3 : ((N - m : ℕ) : ℝ) = N - m := by rw [Nat.cast_sub (by omega)]
  rw [h3] at h2
  have h4 : (4 * m + 4 : ℝ) ≤ N := by exact_mod_cast hN4
  linarith

/-- The empty set does not have density `1` (so `HasDensity _ 1` is not trivially true). -/
theorem not_hasDensity_empty_one : ¬ HasDensity ∅ 1 := by
  intro hd
  have h0 : Tendsto (fun b : ℕ => partialDensity ∅ b) atTop (𝓝 0) := by
    refine tendsto_const_nhds.congr fun b => ?_
    simp [partialDensity]
  exact one_ne_zero (tendsto_nhds_unique hd h0)

/-- `s 9 = 1/6` (`9 = 3²`). -/
theorem s9 : s 9 = 1 / 6 := by
  have h : Real.sqrt ((9 : ℕ) : ℝ) = 3 := by
    rw [show ((9 : ℕ) : ℝ) = 3 * 3 by norm_num, Real.sqrt_mul_self (by norm_num)]
  unfold s; rw [if_pos ⟨3, Nat.prime_three, by norm_num⟩, h]; norm_num

/-- `t 9 = χ₄(9) Λ(9)/(log 9 · 3) = log 3/(2 log 3 · 3) = 1/6`. -/
theorem t9 : t 9 = 1 / 6 := by
  have h : Real.sqrt ((9 : ℕ) : ℝ) = 3 := by
    rw [show ((9 : ℕ) : ℝ) = 3 * 3 by norm_num, Real.sqrt_mul_self (by norm_num)]
  have hΛ : Λ 9 = Real.log 3 := by
    rw [show (9 : ℕ) = 3 ^ 2 by norm_num, ArithmeticFunction.vonMangoldt_apply_pow two_ne_zero,
      ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_three]; norm_num
  have hlog : Real.log ((9 : ℕ) : ℝ) = 2 * Real.log 3 := by
    rw [show ((9 : ℕ) : ℝ) = 3 ^ 2 by norm_num, Real.log_pow]; norm_num
  have hl3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  unfold t; rw [c4_eq_one_of_mod 9 (by norm_num), hΛ, hlog, h]
  field_simp; ring

/-- `3` is in the weighted lead set: `W 3 = −1/√3`. -/
theorem W_three : W 3 = -(1 / Real.sqrt 3) := by
  rw [W_eq_sum]
  simp [Finset.sum_Icc_succ_top, c4, Nat.prime_three, Nat.prime_two, Nat.not_prime_one, neg_div]

theorem three_mem_weightedLeadSet : 3 ∈ weightedLeadSet := by
  rw [mem_weightedLeadSet_iff, W_three, neg_lt_zero]; positivity

end LeanClassics.ChebyshevMod4Weighted
