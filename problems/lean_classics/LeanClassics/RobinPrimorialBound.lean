import LeanClassics.RobinOddSquarefree

/-!
# Robin for odd and squarefree `n` from a weaker primorial bound

`LeanClassics.RobinOddSquarefree` proves Robin's inequality for odd `n ∉ {1,3,5,9}` and squarefree
`n ∉ {1,2,3,5,6,10,30}` from `RSPrimorialBound` (Rosser–Schoenfeld 1962 Thm 15 at primorials, constant
2.51). The proof only needs much less. This file states the weaker hypothesis

* `PrimorialLogLogBound`: `∀ k ≥ 5, N_k/φ(N_k) ≤ (11/4) log log N_k`

(numerically the largest ratio `N_k/(φ(N_k) log log N_k)` over `k ≥ 5` is `2.3509…`, at `k = 5`; it tends
to `e^γ ≈ 1.781`), and proves

* `primorialLogLogBound_of_RS`: `RSPrimorialBound → PrimorialLogLogBound`;
* `robinIneq_of_odd_of_loglog`, `robinIneq_of_squarefree_of_loglog`: the two theorems of
  `RobinOddSquarefree` from `PrimorialLogLogBound` alone.

`PrimorialLogLogBound` is **not proved here**; it is the target of rung R2.
-/

open Real Finset LeanClassics.EulerGammaBounds LeanClassics.Robin LeanClassics.Nicolas
open LeanClassics.RobinOddSquarefree
open ArithmeticFunction (sigma)

noncomputable section

namespace LeanClassics.RobinPrimorialBound

/-- `N_k/φ(N_k) ≤ (11/4) log log N_k` for every `k ≥ 5`. **A hypothesis here, not proved.** -/
def PrimorialLogLogBound : Prop :=
  ∀ k : ℕ, 5 ≤ k → (primorialK k : ℝ) / (primorialK k).totient ≤
    11 / 4 * log (log (primorialK k : ℝ))

/-- Rosser–Schoenfeld at primorials implies the weaker bound. -/
theorem primorialLogLogBound_of_RS (hRS : RSPrimorialBound) : PrimorialLogLogBound := by
  intro k hk
  have h := hRS k hk
  have hA2 := two_le_log_log_primorialK hk
  set A := log (log (primorialK k : ℝ))
  have hE := exp_eulerMascheroniConstant_lt
  have hinv : 2.51 / A ≤ 2.51 / 2 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hA2
  have : exp eulerMascheroniConstant * A ≤ 1.78115 * A := by nlinarith
  linarith

/-- Under `PrimorialLogLogBound`: odd `n > 5040` with `ω(n) ≥ 5` satisfies Robin's inequality. -/
theorem robinIneq_of_odd_of_card_ge_loglog (hP : PrimorialLogLogBound) {n : ℕ} (hodd : Odd n)
    (hn : 5040 < n) (hω : 5 ≤ n.primeFactors.card) : RobinIneq n := by
  set j := n.primeFactors.card + 1 with hj
  obtain ⟨h1, hN⟩ := odd_div_totient_le hodd
  rw [← hj] at h1 hN
  set N := primorialK j with hNdef
  have hRSj := hP j (by omega)
  rw [← hNdef] at hRSj
  set A := log (log (N : ℝ)) with hA
  have hA2 : 2 ≤ A := two_le_log_log_primorialK (by omega)
  -- `log n ≥ log N − log 2 ≥ (10/11) log N`
  have hNpos : (0 : ℝ) < N := by exact_mod_cast primorialK_pos j
  have hN2310 : (2310 : ℝ) ≤ N := by
    have := primorialK_mono (show 5 ≤ j by omega)
    rw [primorialK_five_eq] at this
    exact_mod_cast this
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hlogN : (77 / 10 : ℝ) ≤ log N := by
    have h2304 : log (2304 : ℝ) = 8 * log 2 + 2 * log 3 := by
      rw [show (2304 : ℝ) = 2 ^ 8 * 3 ^ 2 by norm_num, Real.log_mul (by norm_num) (by norm_num),
        Real.log_pow, Real.log_pow]; norm_num
    have := log_le_log (by norm_num) (show (2304 : ℝ) ≤ N by linarith)
    linarith [log_two_gt_d9, log_three_gt_d9]
  have hlogn : (10 / 11) * log N ≤ log n := by
    have hle : (N : ℝ) ≤ 2 * n := by exact_mod_cast hN
    have := log_le_log hNpos hle
    rw [Real.log_mul (by norm_num) hnpos.ne'] at this
    nlinarith [log_two_lt_d9]
  have hlln : A - 1 / 10 ≤ log (log (n : ℝ)) := by
    have hpos : 0 < (10 / 11) * log (N : ℝ) := by linarith
    have h := log_le_log hpos hlogn
    rw [Real.log_mul (by norm_num) (by linarith)] at h
    have hl : log (10 / 11 : ℝ) ≥ -(1 / 10) := by
      have := Real.add_one_le_exp (-(1 / 10) : ℝ)
      have h' : log (10 / 11 : ℝ) = -log (11 / 10) := by
        rw [← Real.log_inv]; norm_num
      have h'' : log (11 / 10 : ℝ) ≤ 11 / 10 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
      linarith
    linarith
  have hσ := sigma_div_lt_div_totient (n := n) (by omega)
  have hE := exp_eulerMascheroniConstant_gt
  have hinv : 2.51 / A ≤ 2.51 / 2 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hA2
  have hσ := sigma_div_lt_div_totient (n := n) (by omega)
  have hE := exp_eulerMascheroniConstant_gt
  refine robinIneq_of_div (by omega) (B := (1 / 2) * (11 / 4 * A)) ?_ ?_
  · calc (sigma 1 n : ℝ) / n < (n : ℝ) / n.totient := hσ
      _ ≤ _ := h1
      _ ≤ _ := by gcongr
  · have : exp eulerMascheroniConstant * (A - 1 / 10) ≤
        exp eulerMascheroniConstant * log (log (n : ℝ)) :=
      mul_le_mul_of_nonneg_left hlln (by linarith)
    nlinarith

/-- Under `PrimorialLogLogBound`: squarefree `n > 5040` with `ω(n) ≥ 5` satisfies Robin's inequality. -/
theorem robinIneq_of_squarefree_of_card_ge_loglog (hP : PrimorialLogLogBound) {n : ℕ}
    (hsq : Squarefree n) (hn : 5040 < n) (hω : 5 ≤ n.primeFactors.card) : RobinIneq n := by
  set k := n.primeFactors.card with hk
  have h1 := squarefree_sigma_div_le hsq
  rw [← hk] at h1
  have h2 := prod_one_add_le (k := k) (by omega)
  have hPk := hP k hω
  set N := primorialK k with hNdef
  set A := log (log (N : ℝ)) with hA
  have hA2 : 2 ≤ A := two_le_log_log_primorialK hω
  have hNn : N ≤ n := primorialK_le hsq.ne_zero
  have hAn : A ≤ log (log (n : ℝ)) := by
    have hNpos : (0 : ℝ) < N := by exact_mod_cast primorialK_pos k
    have hle : (N : ℝ) ≤ n := by exact_mod_cast hNn
    have hlogN : 0 < log (N : ℝ) := by
      have : (1 : ℝ) < N := by
        have := primorialK_mono hω
        rw [primorialK_five_eq] at this
        have : (2310 : ℝ) ≤ N := by exact_mod_cast this
        linarith
      exact Real.log_pos this
    exact log_le_log hlogN (log_le_log hNpos hle)
  have hE := exp_eulerMascheroniConstant_gt
  refine robinIneq_of_div hsq.ne_zero.bot_lt (B := 1.77 * A) ?_ ?_
  · calc (sigma 1 n : ℝ) / n ≤ _ := h1
      _ ≤ _ := h2
      _ ≤ 16 / 25 * (11 / 4 * A) := by gcongr
      _ < 1.77 * A := by nlinarith
  · have : exp eulerMascheroniConstant * A ≤ exp eulerMascheroniConstant * log (log (n : ℝ)) :=
      mul_le_mul_of_nonneg_left hAn (by linarith)
    nlinarith

/-- **Robin's inequality for odd `n`** from `PrimorialLogLogBound`: every odd `n ∉ {1, 3, 5, 9}`. -/
theorem robinIneq_of_odd_of_loglog (hP : PrimorialLogLogBound) {n : ℕ} (hodd : Odd n)
    (hx : n ∉ oddExceptions) : RobinIneq n := by
  have hx' := hx
  simp only [oddExceptions, mem_insert, mem_singleton, not_or] at hx'
  have hmod := Nat.odd_iff.mp hodd
  by_cases hn : n ≤ 5040
  · -- the finite range does not use the hypothesis; reuse the RS-form proof's finite branch
    apply RobinFinite.robinIneq_of_le_5040 (by omega) hn
    intro hmem
    have hsub : ∀ m ∈ exceptions, Odd m → m ∈ ({3, 5, 9} : Finset ℕ) := by decide
    have := hsub n hmem hodd
    simp only [mem_insert, mem_singleton] at this
    omega
  · push_neg at hn
    by_cases hω : n.primeFactors.card ≤ 4
    · exact robinIneq_of_odd_of_card_le hodd hn hω
    · exact robinIneq_of_odd_of_card_ge_loglog hP hodd hn (by omega)

/-- **Robin's inequality for squarefree `n`** from `PrimorialLogLogBound`: every squarefree
`n ∉ {1, 2, 3, 5, 6, 10, 30}`. -/
theorem robinIneq_of_squarefree_of_loglog (hP : PrimorialLogLogBound) {n : ℕ} (hsq : Squarefree n)
    (hx : n ∉ squarefreeExceptions) : RobinIneq n := by
  have hn0 : n ≠ 0 := hsq.ne_zero
  by_cases hn : n ≤ 5040
  · have hx' := hx
    simp only [squarefreeExceptions, mem_insert, mem_singleton, not_or] at hx'
    apply RobinFinite.robinIneq_of_le_5040 (by omega) hn
    intro hmem
    have h4 : ¬ (2 * 2 ∣ n) := fun h => by
      have := hsq 2 h; simp at this
    have h9 : ¬ (3 * 3 ∣ n) := fun h => by
      have := hsq 3 h; simp [Nat.isUnit_iff] at this
    have hsub : ∀ m ∈ exceptions, ¬ (2 * 2 ∣ m) → ¬ (3 * 3 ∣ m) →
        m ∈ squarefreeExceptions := by decide
    exact hx (hsub n hmem h4 h9)
  · push_neg at hn
    by_cases hω : n.primeFactors.card ≤ 4
    · exact robinIneq_of_squarefree_of_card_le hsq hn hω
    · exact robinIneq_of_squarefree_of_card_ge_loglog hP hsq hn (by omega)

end LeanClassics.RobinPrimorialBound
