import LeanClassics.PrimeChainC1Data

/-!
# Prime gaps `7x / log² x` on `[2000, 2.32e8)` from a certified prime chain (rung C1 below the theta range)

`PrimeChainC1Data` (generated) checks the chain step by step in the kernel. Here:
* `isPC_prime`: the coprimality test certifies primality for `67 < n < 15301²`.
* `prime_gap_chain`: **unconditionally**, every `x ∈ [2000, 232385003)` has a prime `p` with
  `x < p ≤ x + 7x / log² x`.
-/

open Real LeanCert.Core.IntervalRat

noncomputable section

namespace LeanClassics.PrimeChainC1

lemma covPC : ∀ d, 2 ≤ d → d ≤ 15300 → Nat.gcd d PC ≠ 1 :=
  PiWalkS.cov_of_all (B := 15300) (P := PC) (by norm_num) (by decide +kernel)

theorem isPC_prime {n : ℕ} (h1 : 67 < n) (h2 : n < 15301 ^ 2) (h : isPC n = true) : n.Prime := by
  unfold isPC at h
  by_cases hn : n < 20259001
  · have hb : Nat.blt n 20259001 = true := Nat.blt_eq.mpr hn
    rw [hb, Bool.cond_true] at h
    exact (PiWalkS.isP_iff h1 hn).mp h
  · have hb : Nat.blt n 20259001 = false := by
      cases hc : Nat.blt n 20259001
      · rfl
      · exact absurd (Nat.blt_eq.mp hc) hn
    rw [hb, Bool.cond_false, Nat.beq_eq] at h
    exact PiWalkS.prime_of_gcd (by norm_num) covPC (by omega) h2 h

lemma ok_at {k : ℕ} (hk : k < K) :
    chain.getD k 0 < chain.getD (k + 1) 0 ∧ 67 < chain.getD (k + 1) 0 ∧ chain.getD (k + 1) 0 < 234120601 ∧
      isPC (chain.getD (k + 1) 0) = true ∧
      (((chain.getD (k + 1) 0 - chain.getD k 0 : ℕ) : ℚ)) *
        (logPointComputable ((chain.getD (k + 1) 0 : ℕ) : ℚ) 12).hi ^ 2 ≤ 7 * ((chain.getD k 0 : ℕ) : ℚ) := by
  have h := ok_all k hk
  unfold okAt at h
  simpa only [Bool.and_eq_true, Nat.blt_eq, decide_eq_true_eq, and_assoc] using h

lemma chain_zero : chain.getD 0 0 = 1999 := rfl
lemma chain_K : chain.getD K 0 = 232385003 := by decide +kernel

lemma bracket {m : ℕ} (h0 : chain.getD 0 0 ≤ m) (hK : m < chain.getD K 0) :
    ∃ k, k < K ∧ chain.getD k 0 ≤ m ∧ m < chain.getD (k + 1) 0 := by
  have key : ∀ j, j ≤ K → m < chain.getD j 0 →
      ∃ k, k < j ∧ chain.getD k 0 ≤ m ∧ m < chain.getD (k + 1) 0 := by
    intro j
    induction j with
    | zero => intro _ h; omega
    | succ j ih =>
      intro hj h
      by_cases hm : m < chain.getD j 0
      · obtain ⟨k, hk, h1, h2⟩ := ih (by omega) hm
        exact ⟨k, by omega, h1, h2⟩
      · exact ⟨j, by omega, by omega, h⟩
  exact key K le_rfl hK

/-- **Unconditionally**, every `x ∈ [2000, 232385003)` has a prime in `(x, x + 7x / log² x]`. -/
theorem prime_gap_chain {x : ℝ} (h1 : 2000 ≤ x) (h2 : x < 232385003) :
    ∃ p : ℕ, p.Prime ∧ x < p ∧ (p : ℝ) ≤ x + 7 * x / log x ^ 2 := by
  have hx0 : 0 < x := by linarith
  set m := ⌊x⌋₊ with hm
  have hm1 : 2000 ≤ m := Nat.le_floor (by exact_mod_cast h1)
  have hm2 : m < 232385003 := (Nat.floor_lt hx0.le).mpr (by exact_mod_cast h2)
  have hmx : (m : ℝ) ≤ x := Nat.floor_le hx0.le
  have hxm : x < m + 1 := Nat.lt_floor_add_one x
  obtain ⟨k, hk, hk1, hk2⟩ := bracket (m := m) (by rw [chain_zero]; omega) (by rw [chain_K]; omega)
  obtain ⟨hpq, h67, hlt, hP, hstep⟩ := ok_at hk
  set p := chain.getD k 0 with hp
  set q := chain.getD (k + 1) 0 with hq
  have hqprime : q.Prime := isPC_prime h67 (by omega) hP
  have hxq : x < (q : ℝ) := by
    have : (m : ℝ) + 1 ≤ (q : ℝ) := by exact_mod_cast hk2
    linarith
  refine ⟨q, hqprime, hxq, ?_⟩
  have hq0 : (0 : ℝ) < q := by linarith
  have hpx : (p : ℝ) ≤ x := le_trans (by exact_mod_cast hk1) hmx
  have hL : 0 < log x := Real.log_pos (by linarith)
  have hlq : log x ≤ log (q : ℝ) := Real.log_le_log hx0 hxq.le
  have hhi : log (q : ℝ) ≤ (((logPointComputable ((q : ℕ) : ℚ) 12).hi : ℚ) : ℝ) := by
    have := RobinPrimorialUncond.lg_hi (q := ((q : ℕ) : ℚ)) (by exact_mod_cast hqprime.pos)
    push_cast at this ⊢
    exact this
  have hstepR : ((q : ℝ) - p) * (((logPointComputable ((q : ℕ) : ℚ) 12).hi : ℚ) : ℝ) ^ 2 ≤ 7 * (p : ℝ) := by
    have := (Rat.cast_le (K := ℝ)).mpr hstep
    push_cast [Nat.cast_sub hpq.le] at this
    exact this
  have hd0 : (0 : ℝ) ≤ (q : ℝ) - p := by
    have : (p : ℝ) < q := by exact_mod_cast hpq
    linarith
  have hsq : log x ^ 2 ≤ (((logPointComputable ((q : ℕ) : ℚ) 12).hi : ℚ) : ℝ) ^ 2 := by
    have := hlq.trans hhi
    nlinarith
  have hmain : ((q : ℝ) - p) * log x ^ 2 ≤ 7 * x := by
    nlinarith [mul_le_mul_of_nonneg_left hsq hd0]
  have hL2 : 0 < log x ^ 2 := by positivity
  have : (q : ℝ) - p ≤ 7 * x / log x ^ 2 := by rw [le_div_iff₀ hL2]; linarith
  linarith

end LeanClassics.PrimeChainC1
