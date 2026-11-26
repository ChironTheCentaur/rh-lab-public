import Mathlib

/-!
# Dirichlet's divisor problem: `∑_{n ≤ N} d(n) = N log N + (2γ − 1) N + O(√N)`

`abs_sum_sigma_zero_sub_le`: for `N ≥ 1`,
`|∑_{1 ≤ n ≤ N} d(n) − N log N − (2γ − 1) N| ≤ 10 √N`, where `d = σ₀` counts divisors and `γ` is
Mathlib's `eulerMascheroniConstant`.

Proof. Mathlib's `sum_Ioc_sigma0_eq_sum_div` gives `∑ d(n) = ∑_{a ≤ N} ⌊N/a⌋`. The hyperbola
identity (`hyperbola`) gives `∑_{a ≤ N} ⌊N/a⌋ = 2 ∑_{a ≤ M} ⌊N/a⌋ − M²` with `M = ⌊√N⌋`. Then
`∑_{a ≤ M} ⌊N/a⌋ = N H_M − O(M)` (`floor_sum`) and `0 ≤ H_M − log M − γ ≤ 1/M`
(`harmonic_approx`, from Mathlib's bounds on `eulerMascheroniSeq` and `eulerMascheroniSeq'`).
-/

open Real Finset ArithmeticFunction

noncomputable section

namespace LeanClassics.DivisorProblem

/-- **Hyperbola identity**: with `M = ⌊√N⌋`,
`∑_{n ≤ N} ⌊N/n⌋ + M² = 2 ∑_{a ≤ M} ⌊N/a⌋`. -/
lemma hyperbola (N : ℕ) :
    (∑ n ∈ Ioc 0 N, (N / n : ℕ) : ℤ) + (Nat.sqrt N : ℤ) * Nat.sqrt N =
      2 * ∑ a ∈ Ioc 0 (Nat.sqrt N), (N / a : ℕ) := by
  set M := Nat.sqrt N
  have hM : M ≤ N := Nat.sqrt_le_self N
  have hMM : M * M ≤ N := by have := Nat.sqrt_le' N; rwa [sq] at this
  have hlt : N < (M + 1) * (M + 1) := by have := Nat.lt_succ_sqrt' N; rwa [sq] at this
  -- `⌊N/a⌋` counts `b ∈ (0, N]` with `a b ≤ N`
  have hcount : ∀ a ∈ Ioc 0 N, ((N / a : ℕ) : ℤ) =
      ∑ b ∈ Ioc 0 N, if a * b ≤ N then (1 : ℤ) else 0 := fun a ha => by
    have ha0 : 0 < a := (mem_Ioc.mp ha).1
    rw [sum_boole]
    congr 1
    have : (Ioc 0 N).filter (fun b => a * b ≤ N) = Ioc 0 (N / a) := by
      ext b
      simp only [mem_filter, mem_Ioc]
      constructor
      · rintro ⟨⟨hb0, -⟩, hb⟩
        exact ⟨hb0, (Nat.le_div_iff_mul_le ha0).mpr (by linarith [mul_comm a b])⟩
      · rintro ⟨hb0, hb⟩
        have h1 := (Nat.le_div_iff_mul_le ha0).mp hb
        refine ⟨⟨hb0, ?_⟩, by linarith [mul_comm a b]⟩
        exact hb.trans (Nat.div_le_self N a)
    rw [this, Nat.card_Ioc, Nat.sub_zero]
  have hpt : ∀ a ∈ Ioc 0 N, ∀ b ∈ Ioc 0 N, (if a * b ≤ N then (1 : ℤ) else 0) =
      (if a ≤ M ∧ a * b ≤ N then 1 else 0) + (if b ≤ M ∧ a * b ≤ N then 1 else 0) -
        (if a ≤ M ∧ b ≤ M then 1 else 0) := fun a _ b _ => by
    by_cases ha : a ≤ M <;> by_cases hb : b ≤ M
    · have : a * b ≤ N := (Nat.mul_le_mul ha hb).trans hMM
      simp [ha, hb, this]
    · simp [ha, hb]
    · simp [ha, hb]
    · have : N < a * b := lt_of_lt_of_le hlt (Nat.mul_le_mul (by omega) (by omega))
      simp [ha, hb, Nat.not_le.mpr this]
  have hrow : ∀ a ∈ Ioc 0 M, ((N / a : ℕ) : ℤ) =
      ∑ b ∈ Ioc 0 N, if a ≤ M ∧ a * b ≤ N then (1 : ℤ) else 0 := fun a ha => by
    have ha' : a ∈ Ioc 0 N := by
      simp only [mem_Ioc] at ha ⊢; exact ⟨ha.1, ha.2.trans hM⟩
    rw [hcount a ha']
    refine sum_congr rfl fun b _ => ?_
    simp [(mem_Ioc.mp ha).2]
  have hsub : Ioc 0 M ⊆ Ioc 0 N := Ioc_subset_Ioc_right hM
  have hA : (∑ a ∈ Ioc 0 N, ∑ b ∈ Ioc 0 N, if a ≤ M ∧ a * b ≤ N then (1 : ℤ) else 0) =
      ∑ a ∈ Ioc 0 M, ((N / a : ℕ) : ℤ) := by
    rw [← sum_subset hsub fun a ha hna => ?_]
    · exact (sum_congr rfl hrow).symm
    · refine sum_eq_zero fun b _ => ?_
      have : ¬ a ≤ M := fun h => hna (by simp only [mem_Ioc] at ha ⊢; exact ⟨ha.1, h⟩)
      simp [this]
  have hB : (∑ a ∈ Ioc 0 N, ∑ b ∈ Ioc 0 N, if b ≤ M ∧ a * b ≤ N then (1 : ℤ) else 0) =
      ∑ a ∈ Ioc 0 M, ((N / a : ℕ) : ℤ) := by
    rw [sum_comm, ← hA]
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
    rw [mul_comm]
  have hC : (∑ a ∈ Ioc 0 N, ∑ b ∈ Ioc 0 N, if a ≤ M ∧ b ≤ M then (1 : ℤ) else 0) =
      (M : ℤ) * M := by
    have : ∀ a ∈ Ioc 0 N, (∑ b ∈ Ioc 0 N, if a ≤ M ∧ b ≤ M then (1 : ℤ) else 0) =
        if a ≤ M then (M : ℤ) else 0 := fun a _ => by
      split_ifs with ha
      · simp only [ha, true_and]
        rw [sum_boole]
        have : (Ioc 0 N).filter (fun b => b ≤ M) = Ioc 0 M := by
          ext b; simp only [mem_filter, mem_Ioc]; omega
        rw [this, Nat.card_Ioc, Nat.sub_zero]
      · simp [ha]
    rw [sum_congr rfl this, ← sum_filter]
    have : (Ioc 0 N).filter (fun a => a ≤ M) = Ioc 0 M := by
      ext b; simp only [mem_filter, mem_Ioc]; omega
    rw [this, sum_const, Nat.card_Ioc, Nat.sub_zero, nsmul_eq_mul]
  rw [sum_congr rfl hcount, sum_congr rfl fun a _ => sum_congr rfl (hpt a ‹_›)]
  simp only [sum_sub_distrib, sum_add_distrib]
  rw [hA, hB, hC]
  push_cast
  ring

/-- `0 ≤ N H_M − ∑_{a ≤ M} ⌊N/a⌋ ≤ M`. -/
lemma floor_sum (N M : ℕ) :
    0 ≤ (N : ℝ) * (harmonic M : ℝ) - ∑ a ∈ Ioc 0 M, ((N / a : ℕ) : ℝ) ∧
      (N : ℝ) * (harmonic M : ℝ) - ∑ a ∈ Ioc 0 M, ((N / a : ℕ) : ℝ) ≤ M := by
  have hH : (N : ℝ) * (harmonic M : ℝ) = ∑ a ∈ Ioc 0 M, (N : ℝ) / a := by
    rw [harmonic_eq_sum_Icc, show Icc 1 M = Ioc 0 M by ext; simp; omega]
    push_cast
    rw [mul_sum]
    refine sum_congr rfl fun a _ => ?_
    rw [div_eq_mul_inv]
  rw [hH, ← sum_sub_distrib]
  constructor
  · exact sum_nonneg fun a _ => sub_nonneg.mpr (Nat.cast_div_le)
  · have : ∀ a ∈ Ioc 0 M, (N : ℝ) / a - ((N / a : ℕ) : ℝ) ≤ 1 := fun a ha => by
      have ha0 : (0 : ℝ) < a := by exact_mod_cast (mem_Ioc.mp ha).1
      have hdm := Nat.div_add_mod N a
      have hlt : N % a < a := Nat.mod_lt _ (mem_Ioc.mp ha).1
      have e : (N : ℝ) = a * ((N / a : ℕ) : ℝ) + ((N % a : ℕ) : ℝ) := by exact_mod_cast hdm.symm
      have hlt' : ((N % a : ℕ) : ℝ) < a := by exact_mod_cast hlt
      rw [div_sub' ha0.ne', div_le_one ha0, e]
      nlinarith
    refine (sum_le_sum this).trans ?_
    simp

/-- `0 ≤ H_M − Real.log M − γ ≤ 1/M` for `M ≥ 1`. -/
lemma harmonic_approx {M : ℕ} (hM : 1 ≤ M) :
    0 ≤ (harmonic M : ℝ) - Real.log M - eulerMascheroniConstant ∧
      (harmonic M : ℝ) - Real.log M - eulerMascheroniConstant ≤ 1 / M := by
  have hM0 : M ≠ 0 := by omega
  have h1 := eulerMascheroniConstant_lt_eulerMascheroniSeq' M
  have h2 := eulerMascheroniSeq_lt_eulerMascheroniConstant M
  rw [eulerMascheroniSeq', if_neg hM0] at h1
  rw [eulerMascheroniSeq] at h2
  have hMr : (0 : ℝ) < M := by exact_mod_cast Nat.pos_of_ne_zero hM0
  have hl : Real.log ((M : ℝ) + 1) - Real.log M ≤ 1 / M := by
    rw [← Real.log_div (by positivity) hMr.ne']
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < ((M : ℝ) + 1) / M by positivity)
    have e : ((M : ℝ) + 1) / M - 1 = 1 / M := by field_simp; ring
    linarith
  constructor <;> linarith

/-- **Dirichlet's divisor problem, with error `10 √N`**: for `N ≥ 1`,
`|∑_{n ≤ N} d(n) − N Real.log N − (2γ − 1) N| ≤ 10 √N`. -/
theorem abs_sum_sigma_zero_sub_le {N : ℕ} (hN : 1 ≤ N) :
    |∑ n ∈ Ioc 0 N, ((sigma 0 n : ℕ) : ℝ) -
        ((N : ℝ) * Real.log N + (2 * eulerMascheroniConstant - 1) * N)| ≤ 10 * √(N : ℝ) := by
  set M := Nat.sqrt N
  have hM1 : 1 ≤ M := Nat.sqrt_pos.mpr hN
  have hMr : (1 : ℝ) ≤ M := by exact_mod_cast hM1
  set s := √(N : ℝ)
  have hMs : (M : ℝ) ≤ s := Real.nat_sqrt_le_real_sqrt
  have hsM : s < M + 1 := Real.real_sqrt_lt_nat_sqrt_succ
  have hNs : (N : ℝ) = s ^ 2 := (Real.sq_sqrt (Nat.cast_nonneg N)).symm
  have hlogN : Real.log (N : ℝ) = 2 * Real.log s := by
    rw [Real.log_sqrt (Nat.cast_nonneg N)]; ring
  -- the hyperbola identity, over `ℝ`
  have hD : ∑ n ∈ Ioc 0 N, ((sigma 0 n : ℕ) : ℝ) =
      2 * ∑ a ∈ Ioc 0 M, ((N / a : ℕ) : ℝ) - (M : ℝ) * M := by
    have h1 := sum_Ioc_sigma0_eq_sum_div N
    have h1' : (∑ n ∈ Ioc 0 N, ((sigma 0 n : ℕ) : ℝ)) = ∑ n ∈ Ioc 0 N, ((N / n : ℕ) : ℝ) := by
      exact_mod_cast h1
    have h4 : (∑ n ∈ Ioc 0 N, ((N / n : ℕ) : ℝ)) + (M : ℝ) * M =
        2 * ∑ a ∈ Ioc 0 M, ((N / a : ℕ) : ℝ) := by
      exact_mod_cast hyperbola N
    rw [h1']
    linarith
  obtain ⟨hE0, hE1⟩ := floor_sum N M
  obtain ⟨hH0, hH1⟩ := harmonic_approx hM1
  set E := (N : ℝ) * (harmonic M : ℝ) - ∑ a ∈ Ioc 0 M, ((N / a : ℕ) : ℝ)
  set δ := (harmonic M : ℝ) - Real.log M - eulerMascheroniConstant
  have hMpos : (0 : ℝ) < M := by linarith
  -- `Real.log s − Real.log M ∈ [0, 1/M]`
  have hls0 : 0 ≤ Real.log s - Real.log M := by
    have := Real.log_le_log hMpos hMs; linarith
  have hls1 : Real.log s - Real.log M ≤ 1 / M := by
    rw [← Real.log_div (by linarith) hMpos.ne']
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < s / M by positivity)
    have h' : s / M - 1 ≤ 1 / M := by
      rw [div_sub_one hMpos.ne', div_le_div_iff_of_pos_right hMpos]; linarith
    linarith
  -- `N/M ≤ 4M` and `N − M² ∈ [0, 2M]`
  have hNlt : (N : ℝ) < ((M : ℝ) + 1) ^ 2 := by
    rw [hNs]; exact pow_lt_pow_left₀ hsM (by positivity) (by norm_num)
  have hNM : (N : ℝ) / M ≤ 4 * M := by
    rw [div_le_iff₀ hMpos]; nlinarith
  have hNM2 : (M : ℝ) * M ≤ N := by
    rw [hNs]; nlinarith
  have hNM3 : (N : ℝ) - M * M ≤ 2 * M := by
    have : (N : ℝ) ≤ (M : ℝ) * M + 2 * M := by
      have hint : N ≤ M * M + 2 * M := by
        have := Nat.lt_succ_sqrt' N; rw [sq] at this; nlinarith
      exact_mod_cast hint
    linarith
  have key : ∑ n ∈ Ioc 0 N, ((sigma 0 n : ℕ) : ℝ) -
      ((N : ℝ) * Real.log N + (2 * eulerMascheroniConstant - 1) * N) =
      2 * N * δ - 2 * N * (Real.log s - Real.log M) + (N - M * M) - 2 * E := by
    rw [hD, hlogN]; simp only [E, δ]; ring
  have hNd : 2 * N * δ ≤ 8 * M := by
    have : (N : ℝ) * δ ≤ N * (1 / M) := mul_le_mul_of_nonneg_left hH1 (Nat.cast_nonneg N)
    rw [mul_one_div] at this
    nlinarith
  have hNl : 2 * N * (Real.log s - Real.log M) ≤ 8 * M := by
    have : (N : ℝ) * (Real.log s - Real.log M) ≤ N * (1 / M) :=
      mul_le_mul_of_nonneg_left hls1 (Nat.cast_nonneg N)
    rw [mul_one_div] at this
    nlinarith
  have hNd0 : 0 ≤ 2 * N * δ := by positivity
  have hNl0 : 0 ≤ 2 * N * (Real.log s - Real.log M) := by positivity
  rw [key, abs_le]
  constructor <;> nlinarith

end LeanClassics.DivisorProblem
