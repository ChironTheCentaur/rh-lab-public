import LeanClassics.OmegaSum

/-!
# `∑_{n ≤ N} Ω(n) = N log log N + O(N)`

`abs_sum_cardFactors_sub_le`: there is a constant `C` such that for every natural `N ≥ 2`,
`|∑_{1 ≤ n ≤ N} Ω(n) − N log log N| ≤ C N`, where `Ω(n)` is the number of prime factors counted
with multiplicity (Mathlib's `ArithmeticFunction.cardFactors`).

`sum_cardFactors_sub_sum_omega_le`: `0 ≤ ∑_{n ≤ N} (Ω(n) − ω(n)) ≤ 2N` for every `N`, with `ω(n)`
the number of distinct prime factors (Mathlib's `ArithmeticFunction.cardDistinctFactors`).

Proof. `∑_{n ≤ N} Ω(n) = Ω(N!) = ∑_{p ≤ N} v_p(N!)` (`sum_cardFactors_eq`), and
`∑_{n ≤ N} ω(n) = ∑_{p ≤ N} ⌊N/p⌋` (`OmegaSum.sum_omega_eq`). Legendre's
`(p − 1) v_p(N!) ≤ N` (Mathlib's `sub_one_mul_padicValNat_factorial`) gives
`v_p(N!) − ⌊N/p⌋ ≤ N/(p(p − 1)) + 1`, and `∑_{2 ≤ m ≤ N} 1/(m(m − 1)) ≤ 1` (`sum_inv_mul_pred_le`).
`OmegaSum.abs_sum_omega_sub_le` finishes; its `O(N / log N)` error and its constant `B N` are
absorbed into `O(N)`.
-/

open Real Finset

noncomputable section

namespace LeanClassics.BigOmegaSum

/-- `Ω(N!) = ∑_{n ≤ N} Ω(n)`. -/
lemma cardFactors_factorial (N : ℕ) :
    (ArithmeticFunction.cardFactors N.factorial : ℝ) =
      ∑ n ∈ Ioc 0 N, (ArithmeticFunction.cardFactors n : ℝ) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Nat.factorial_succ, ArithmeticFunction.cardFactors_mul (Nat.succ_ne_zero N)
      (Nat.factorial_ne_zero N), sum_Ioc_succ_top (Nat.zero_le N)]
    push_cast
    rw [ih]
    ring

/-- `Ω(N!) = ∑_{p ≤ N} v_p(N!)`. -/
lemma cardFactors_factorial_eq (N : ℕ) :
    (ArithmeticFunction.cardFactors N.factorial : ℝ) =
      ∑ p ∈ Nat.primesLE N, (N.factorial.factorization p : ℝ) := by
  have hsub : N.factorial.factorization.support ⊆ Nat.primesLE N := by
    intro p hp
    rw [Nat.support_factorization] at hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    rw [Nat.primesLE_eq_filter_Ioc_zero, mem_filter, mem_Ioc]
    exact ⟨⟨hpp.pos, (hpp.dvd_factorial).mp (Nat.dvd_of_mem_primeFactors hp)⟩, hpp⟩
  have h : ArithmeticFunction.cardFactors N.factorial =
      ∑ p ∈ Nat.primesLE N, N.factorial.factorization p := by
    rw [ArithmeticFunction.cardFactors_eq_sum_factorization]
    exact Finsupp.sum_of_support_subset _ hsub _ fun _ _ => rfl
  rw [h]
  push_cast
  rfl

/-- `∑_{n ≤ N} Ω(n) = ∑_{p ≤ N} v_p(N!)`. -/
lemma sum_cardFactors_eq (N : ℕ) :
    ∑ n ∈ Ioc 0 N, (ArithmeticFunction.cardFactors n : ℝ) =
      ∑ p ∈ Nat.primesLE N, (N.factorial.factorization p : ℝ) := by
  rw [← cardFactors_factorial, cardFactors_factorial_eq]

/-- Legendre: `(p − 1) v_p(N!) ≤ N`. -/
lemma legendre_le {p : ℕ} (hp : p.Prime) (N : ℕ) :
    ((p : ℝ) - 1) * (N.factorial.factorization p : ℝ) ≤ N := by
  have := Fact.mk hp
  have h := sub_one_mul_padicValNat_factorial (p := p) N
  rw [← Nat.factorization_def _ hp] at h
  have h' : (p - 1) * N.factorial.factorization p ≤ N := by rw [h]; exact Nat.sub_le _ _
  have : (((p - 1 : ℕ) : ℝ)) * (N.factorial.factorization p : ℝ) ≤ N := by exact_mod_cast h'
  rwa [Nat.cast_sub hp.one_le, Nat.cast_one] at this

/-- `∑_{2 ≤ m ≤ N} 1/(m(m − 1)) ≤ 1 − 1/N` for `N ≥ 1`. -/
lemma sum_inv_mul_pred_le {N : ℕ} (hN : 1 ≤ N) :
    ∑ m ∈ Icc 2 N, 1 / ((m : ℝ) * ((m : ℝ) - 1)) ≤ 1 - 1 / N := by
  induction N, hN using Nat.le_induction with
  | base => simp
  | succ N hN ih =>
    rw [sum_Icc_succ_top (by omega)]
    have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have hN0 : (N : ℝ) ≠ 0 := by positivity
    have e : 1 - 1 / (N : ℝ) + 1 / (((N + 1 : ℕ) : ℝ) * (((N + 1 : ℕ) : ℝ) - 1)) =
        1 - 1 / ((N + 1 : ℕ) : ℝ) := by
      push_cast
      rw [add_sub_cancel_right]
      have hN1 : (N : ℝ) + 1 ≠ 0 := by positivity
      field_simp
      ring
    linarith

/-- `v_p(N!) − ⌊N/p⌋ ≤ N/(p(p − 1)) + 1`. -/
lemma term_le {p : ℕ} (hp : p.Prime) (N : ℕ) :
    (N.factorial.factorization p : ℝ) - ((N / p : ℕ) : ℝ) ≤
      N * (1 / ((p : ℝ) * ((p : ℝ) - 1))) + 1 := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  have hv : (N.factorial.factorization p : ℝ) ≤ N / ((p : ℝ) - 1) := by
    rw [le_div_iff₀ hp1, mul_comm]
    exact legendre_le hp N
  have hfl : (N : ℝ) / p - 1 ≤ ((N / p : ℕ) : ℝ) := by
    have := Nat.lt_div_mul_add (a := N) hp.pos
    have h3 : (N : ℝ) < ((N / p : ℕ) : ℝ) * p + p := by exact_mod_cast this
    rw [div_sub_one (by linarith), div_le_iff₀ (by linarith)]
    linarith
  have e : (N : ℝ) / ((p : ℝ) - 1) - ((N : ℝ) / p - 1) =
      N * (1 / ((p : ℝ) * ((p : ℝ) - 1))) + 1 := by
    field_simp
    ring
  linarith

/-- `0 ≤ ∑_{n ≤ N} (Ω(n) − ω(n)) ≤ 2N`. -/
theorem sum_cardFactors_sub_sum_omega_le (N : ℕ) :
    0 ≤ ∑ n ∈ Ioc 0 N, (ArithmeticFunction.cardFactors n : ℝ) -
        ∑ n ∈ Ioc 0 N, (ArithmeticFunction.cardDistinctFactors n : ℝ) ∧
      ∑ n ∈ Ioc 0 N, (ArithmeticFunction.cardFactors n : ℝ) -
        ∑ n ∈ Ioc 0 N, (ArithmeticFunction.cardDistinctFactors n : ℝ) ≤ 2 * N := by
  constructor
  · rw [sub_nonneg]
    refine sum_le_sum fun n _ => ?_
    rw [ArithmeticFunction.cardFactors_apply, ArithmeticFunction.cardDistinctFactors_apply]
    exact_mod_cast (List.dedup_sublist _).length_le
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  rw [sum_cardFactors_eq, LeanClassics.OmegaSum.sum_omega_eq, ← sum_sub_distrib]
  have hsub : Nat.primesLE N ⊆ Icc 2 N := fun p hp => by
    rw [Nat.primesLE_eq_filter_Ioc_zero, mem_filter, mem_Ioc] at hp
    exact mem_Icc.mpr ⟨hp.2.two_le, hp.1.2⟩
  have hcard : (#(Nat.primesLE N) : ℝ) ≤ N := by
    have : #(Nat.primesLE N) ≤ #(Icc 2 N) := card_le_card hsub
    have h2 : #(Icc 2 N) ≤ N := by simp
    exact_mod_cast this.trans h2
  have hT := sum_inv_mul_pred_le (N := N) hN
  have hnn : ∀ m ∈ Icc 2 N, 0 ≤ (N : ℝ) * (1 / ((m : ℝ) * ((m : ℝ) - 1))) := fun m hm => by
    have : (2 : ℝ) ≤ m := by exact_mod_cast (mem_Icc.mp hm).1
    have : 0 < (m : ℝ) * ((m : ℝ) - 1) := by nlinarith
    positivity
  calc ∑ p ∈ Nat.primesLE N, ((N.factorial.factorization p : ℝ) - ((N / p : ℕ) : ℝ))
      ≤ ∑ p ∈ Nat.primesLE N, ((N : ℝ) * (1 / ((p : ℝ) * ((p : ℝ) - 1))) + 1) :=
        sum_le_sum fun p hp => term_le (Nat.prime_of_mem_primesLE hp) N
    _ = ∑ p ∈ Nat.primesLE N, (N : ℝ) * (1 / ((p : ℝ) * ((p : ℝ) - 1))) +
          #(Nat.primesLE N) := by rw [sum_add_distrib, sum_const, nsmul_eq_mul, mul_one]
    _ ≤ ∑ m ∈ Icc 2 N, (N : ℝ) * (1 / ((m : ℝ) * ((m : ℝ) - 1))) + N :=
        add_le_add (sum_le_sum_of_subset_of_nonneg hsub fun m hm _ => hnn m hm) hcard
    _ = N * ∑ m ∈ Icc 2 N, 1 / ((m : ℝ) * ((m : ℝ) - 1)) + N := by rw [mul_sum]
    _ ≤ N * 1 + N := by
        have h1 : 1 - 1 / (N : ℝ) ≤ 1 := by
          have : 0 ≤ 1 / (N : ℝ) := by positivity
          linarith
        have := mul_le_mul_of_nonneg_left (hT.trans h1) (Nat.cast_nonneg (α := ℝ) N)
        linarith
    _ = 2 * N := by ring

theorem abs_sum_cardFactors_sub_le : ∃ C : ℝ, ∀ N : ℕ, 2 ≤ N →
    |∑ n ∈ Ioc 0 N, (ArithmeticFunction.cardFactors n : ℝ) - N * Real.log (Real.log N)| ≤
      C * N := by
  obtain ⟨B, K, hK0, hK⟩ := LeanClassics.OmegaSum.abs_sum_omega_sub_le
  refine ⟨2 + |B| + K / Real.log 2, fun N hN => ?_⟩
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlN : Real.log 2 ≤ Real.log N := Real.log_le_log (by norm_num) (by exact_mod_cast hN)
  have h1 := hK N hN
  obtain ⟨hD0, hD1⟩ := sum_cardFactors_sub_sum_omega_le N
  have hKN : K * N / Real.log N ≤ K / Real.log 2 * N := by
    rw [div_mul_eq_mul_div, mul_comm K]
    exact div_le_div_of_nonneg_left (by positivity) hl2 hlN
  have hB : |B * N| ≤ |B| * N := by rw [abs_mul, abs_of_pos hN0]
  set S := ∑ n ∈ Ioc 0 N, (ArithmeticFunction.cardFactors n : ℝ)
  set W := ∑ n ∈ Ioc 0 N, (ArithmeticFunction.cardDistinctFactors n : ℝ)
  calc |S - N * Real.log (Real.log N)|
      = |(S - W) + (W - N * Real.log (Real.log N) - B * N) + B * N| := by congr 1; ring
    _ ≤ |S - W| + |W - N * Real.log (Real.log N) - B * N| + |B * N| := abs_add_three _ _ _
    _ ≤ 2 * N + K / Real.log 2 * N + |B| * N := by
        rw [abs_of_nonneg hD0]
        linarith
    _ = (2 + |B| + K / Real.log 2) * N := by ring

end LeanClassics.BigOmegaSum
