/- rh-lab attribution notice: this file contains text from another repository.
* the statement of `encard_colossallyAbundant_maximizers_le_four`, verbatim: from google-deepmind/formal-conjectures (https://github.com/google-deepmind/formal-conjectures), commit ea8e3e198ded6fc73efb7f5653b74b28ac4ae1a8,
  file `FormalConjectures/Wikipedia/ColossallyAbundantNumber.lean`.
  Copyright 2025-2026 The Formal Conjectures Authors (Google DeepMind). Licensed under the Apache License, Version 2.0; see NOTICE at the repository root.
Everything else in this file is rh-lab's own (Apache-2.0). -/
import Mathlib
import CARatiosFC.Local

/-!
# R3: formal-conjectures' `encard_colossallyAbundant_maximizers_le_four`

formal-conjectures maximizes `g ε k = σ(k)/k^(1+ε)` over `k > 1`, R2 (`encard_maximizers_le_four`) over `k ≥ 1`.
Write `M₂` for FC's set `{n > 1 | ∀ k > 1, g ε k ≤ g ε n}`. Since `g ε 1 = 1`:

* if every `n ∈ M₂` has `g ε n ≥ 1`, each one also beats `k = 1`, so `M₂ ⊆ {n | IsMaxG ε n}` and R2 gives `≤ 4`;
* otherwise some `n₀ ∈ M₂` has `g ε n₀ < 1`, so `g ε 2 ≤ g ε n₀ < 1`, i.e. `3 < 2^(1+ε)`. Then every prime is
  large (`(p+1)/p^(1+ε) ≤ 3/2^(1+ε) < 1`), each `a ↦ g ε (p^a)` is strictly decreasing, and every `n > 1`, `n ≠ 2`
  has `g ε n < g ε 2` (`gEps_lt_gEps_two`). So `M₂ ⊆ {2}`.

The statement of `encard_colossallyAbundant_maximizers_le_four` is formal-conjectures' (commit `ea8e3e19`) verbatim;
`controls/ca_ratios_fc_fidelity.py` checks it. Unconditional, standard axioms.
-/

open scoped ArithmeticFunction.sigma

namespace CARatiosFC

/-- `g ε (p^1) = (p + 1) / p^(1+ε)`, and for primes `p ≥ 3` this is `< g ε 2` (for any `ε ≥ 0`). -/
lemma gEps_prime_lt_two {ε : ℝ} (hε : 0 ≤ ε) {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    gEps ε p < gEps ε 2 := by
  have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast (Nat.succ_le_of_lt (lt_of_le_of_ne hp.two_le (Ne.symm hp2)))
  have hs' : σ 1 p = p + 1 := by
    have := ArithmeticFunction.sigma_one_apply_prime_pow (i := 1) hp
    simpa [Finset.sum_range_succ, add_comm] using this
  have hs2 : σ 1 2 = 3 := by
    have := ArithmeticFunction.sigma_one_apply_prime_pow (i := 1) Nat.prime_two
    simpa [Finset.sum_range_succ] using this
  unfold gEps
  rw [hs', hs2]
  push_cast
  have hp0 : (0 : ℝ) < p := by linarith
  rw [Real.rpow_add hp0, Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one, Real.rpow_one]
  have hpe : (2 : ℝ) ^ ε ≤ (p : ℝ) ^ ε := Real.rpow_le_rpow (by norm_num) (by linarith) hε
  have h2e : (0 : ℝ) < 2 ^ ε := Real.rpow_pos_of_pos (by norm_num) _
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith

/-- A large prime (`p + 1 < p^(1+ε)`) has `a ↦ g ε (p^a)` strictly decreasing. -/
lemma gEps_pow_strictAnti {ε : ℝ} {p : ℕ} (hp : p.Prime)
    (hlarge : (p : ℝ) + 1 < (p : ℝ) ^ (1 + ε)) : StrictAnti fun a : ℕ => gEps ε (p ^ a) := by
  apply strictAnti_nat_of_succ_lt
  intro a
  have hδ : 1 < delta ε p := by unfold delta; linarith
  have hsig : 1 ≤ sig p a := by have := sig_ge hp a; have : (0 : ℝ) ≤ a := a.cast_nonneg; linarith
  have hc : 0 < ((p : ℝ) ^ (1 + ε)) ^ (a + 1) :=
    pow_pos (Real.rpow_pos_of_pos (by exact_mod_cast hp.pos) _) _
  have hsub := gEps_succ_sub ε hp a
  have hneg : (1 - delta ε p * sig p a) / ((p : ℝ) ^ (1 + ε)) ^ (a + 1) < 0 :=
    div_neg_of_neg_of_pos (by nlinarith) hc
  linarith

/-- If `g ε 2 < 1` then every prime is large: `p + 1 < p^(1+ε)`. -/
lemma large_of_gEps_two_lt_one {ε : ℝ} (hε : 0 < ε) (h2 : gEps ε 2 < 1) {p : ℕ} (hp : p.Prime) :
    (p : ℝ) + 1 < (p : ℝ) ^ (1 + ε) := by
  have hle : gEps ε p ≤ gEps ε 2 := by
    rcases eq_or_ne p 2 with rfl | hp2
    · exact le_rfl
    · exact (gEps_prime_lt_two hε.le hp hp2).le
  have hs' : σ 1 p = p + 1 := by
    have := ArithmeticFunction.sigma_one_apply_prime_pow (i := 1) hp
    simpa [Finset.sum_range_succ, add_comm] using this
  have hlt : gEps ε p < 1 := lt_of_le_of_lt hle h2
  unfold gEps at hlt
  rw [hs'] at hlt
  push_cast at hlt
  have hc : 0 < (p : ℝ) ^ (1 + ε) := Real.rpow_pos_of_pos (by exact_mod_cast hp.pos) _
  rwa [div_lt_one hc] at hlt

/-- If `g ε 2 < 1`, then `g ε k ≤ 1` for every `k ≥ 1` (so `1` is the global maximizer). -/
lemma gEps_le_one_of_two {ε : ℝ} (hε : 0 < ε) (h2 : gEps ε 2 < 1) {k : ℕ} (hk : 1 ≤ k) : gEps ε k ≤ 1 := by
  have h1 : IsMaxG ε 1 := (isMaxG_iff ε le_rfl).mpr fun p hp =>
    (isMaxExp_iff_of_large hε hp (large_of_gEps_two_lt_one hε h2 hp) _).mpr (by simp)
  have := h1.2 k hk
  rwa [gEps_one] at this

/-- Split `n` at a prime `p`: `g ε n = g ε (p^v_p(n)) * g ε (n / p^v_p(n))`. -/
lemma gEps_split (ε : ℝ) {n p : ℕ} (hp : p.Prime) (hn0 : n ≠ 0) :
    gEps ε n = gEps ε (p ^ n.factorization p) * gEps ε (n / p ^ n.factorization p) := by
  have hcop : (p ^ n.factorization p).Coprime (n / p ^ n.factorization p) :=
    (Nat.coprime_ordCompl hp hn0).pow_left _
  rw [← gEps_mul_of_coprime ε hcop, Nat.ordProj_mul_ordCompl_eq_self n p]

/-- If `g ε 2 < 1`, every `n > 1` has `g ε n < 1`. -/
lemma gEps_lt_one_of_two {ε : ℝ} (hε : 0 < ε) (h2 : gEps ε 2 < 1) {n : ℕ} (hn : 1 < n) : gEps ε n < 1 := by
  have hn0 : n ≠ 0 := by omega
  set p := n.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have ha : 1 ≤ n.factorization p :=
    (hp.dvd_iff_one_le_factorization hn0).mp (Nat.minFac_dvd n)
  have hanti := gEps_pow_strictAnti hp (large_of_gEps_two_lt_one hε h2 hp)
  have hpa : gEps ε (p ^ n.factorization p) < 1 := by
    have := hanti (show 0 < n.factorization p by omega)
    simpa [gEps_one] using this
  have hk : 1 ≤ n / p ^ n.factorization p := Nat.ordCompl_pos p hn0
  have hk1 := gEps_le_one_of_two hε h2 hk
  rw [gEps_split ε hp hn0]
  have := gEps_nonneg ε (p ^ n.factorization p)
  have := gEps_nonneg ε (n / p ^ n.factorization p)
  nlinarith

/-- If `g ε 2 < 1`, every `n > 1` other than `2` has `g ε n < g ε 2`. -/
theorem gEps_lt_gEps_two {ε : ℝ} (hε : 0 < ε) (h2 : gEps ε 2 < 1) {n : ℕ} (hn : 1 < n) (hn2 : n ≠ 2) :
    gEps ε n < gEps ε 2 := by
  have hn0 : n ≠ 0 := by omega
  set p := n.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  set a := n.factorization p
  have ha : 1 ≤ a := (hp.dvd_iff_one_le_factorization hn0).mp (Nat.minFac_dvd n)
  set k := n / p ^ a
  have hk : 1 ≤ k := Nat.ordCompl_pos p hn0
  have hanti := gEps_pow_strictAnti hp (large_of_gEps_two_lt_one hε h2 hp)
  have hsplit : gEps ε n = gEps ε (p ^ a) * gEps ε k := gEps_split ε hp hn0
  have hpa0 := gEps_nonneg ε (p ^ a)
  have hk0 := gEps_nonneg ε k
  have hk1 := gEps_le_one_of_two hε h2 hk
  -- `g ε (p^a) ≤ g ε p ≤ g ε 2`
  have hpa_le : gEps ε (p ^ a) ≤ gEps ε p := by
    have := hanti.antitone ha; simpa using this
  have hp_le : gEps ε p ≤ gEps ε 2 := by
    rcases eq_or_ne p 2 with h | h
    · rw [h]
    · exact (gEps_prime_lt_two hε.le hp h).le
  by_cases hstrict : gEps ε (p ^ a) < gEps ε 2
  · rw [hsplit]; nlinarith
  · -- equality forces `p = 2` and `a = 1`, so `k > 1` and `g ε k < 1`
    have hp2 : p = 2 := by
      by_contra h
      have := gEps_prime_lt_two hε.le hp h
      exact hstrict (lt_of_le_of_lt hpa_le this)
    have ha1 : a = 1 := by
      by_contra h
      have := hanti (show 1 < a by omega)
      simp only [pow_one] at this
      exact hstrict (lt_of_lt_of_le this hp_le)
    have hk2 : 1 < k := by
      by_contra h
      have hk1' : k = 1 := by omega
      apply hn2
      have := Nat.ordProj_mul_ordCompl_eq_self n p
      rw [show n / p ^ n.factorization p = k from rfl, hk1', show n.factorization p = a from rfl, ha1, hp2] at this
      omega
    have hklt := gEps_lt_one_of_two hε h2 hk2
    have hpa_pos : 0 < gEps ε (p ^ a) := gEps_pos ε (pow_ne_zero _ hp.ne_zero)
    rw [hsplit]
    nlinarith

/-- By the six exponentials theorem [La66, Ra68], for each $\varepsilon > 0$, at most four integers
$n > 1$ simultaneously maximize $\sigma_1(n) / n^{1+\varepsilon}$ [AE44, EN75]. -/
theorem encard_colossallyAbundant_maximizers_le_four (ε : ℝ) (hε : 0 < ε) :
    Set.encard {n : ℕ | 1 < n ∧ ∀ k : ℕ, 1 < k →
      (σ 1 k : ℝ) / (k : ℝ) ^ (1 + ε) ≤ (σ 1 n : ℝ) / (n : ℝ) ^ (1 + ε)} ≤ 4 := by
  set M := {n : ℕ | 1 < n ∧ ∀ k : ℕ, 1 < k →
      (σ 1 k : ℝ) / (k : ℝ) ^ (1 + ε) ≤ (σ 1 n : ℝ) / (n : ℝ) ^ (1 + ε)} with hM
  by_cases hc : ∀ n ∈ M, 1 ≤ gEps ε n
  · -- every FC maximizer also beats `k = 1`
    have hsub : M ⊆ {n : ℕ | IsMaxG ε n} := by
      intro n hn
      refine ⟨hn.1.le, fun m hm => ?_⟩
      rcases eq_or_lt_of_le hm with rfl | hm1
      · rw [gEps_one]; exact hc n hn
      · exact hn.2 m hm1
    exact (Set.encard_le_encard hsub).trans (encard_maximizers_le_four hε)
  · push Not at hc
    obtain ⟨n₀, hn₀, hlt⟩ := hc
    have h2 : gEps ε 2 < 1 := lt_of_le_of_lt (hn₀.2 2 (by norm_num)) hlt
    have hsub : M ⊆ {2} := by
      intro n hn
      by_contra hn2
      have := gEps_lt_gEps_two hε h2 hn.1 hn2
      exact absurd (hn.2 2 (by norm_num)) (not_le.mpr this)
    calc M.encard ≤ ({2} : Set ℕ).encard := Set.encard_le_encard hsub
      _ = 1 := Set.encard_singleton 2
      _ ≤ 4 := by norm_num

end CARatiosFC
