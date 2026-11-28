import Robin1984.Equivalence.LargeHeightRobin
import WashingtonYang.Converse

/-!
# Washington–Yang, direction RH ⇒ odd inequality, large height (rung W2)

Under `RiemannHypothesis` (Mathlib's), every odd `n` with `log n ≥ 100000` satisfies the Washington–Yang
inequality `σ(n) < (e^γ/2) n log log n` (`OddIneq n`, defined in `WashingtonYang.Converse`).

This is Robin1984's large-height argument (`Robin1984.robin_log_margin_lt_zero_of_RH`) with the prime `2` removed.
For odd `n` the prime `2` is absent from the factorization, which gains exactly `log 2` up to `2 log 2/(H log H)`
(`H = log n`), in two places:

* the Mertens sum lower bound `M - γ ≤ Σ_{p ∈ S} m(p)` (all `m(p) ≤ 0`) can be taken over `S ∪ {2}`, so for
  `2 ∉ S` it improves by `-m(2) = log 2 - 1/2`;
* in the complete exponent budget the slot `p = 2` (exponent `0`) pays only `log 2/(H log H)` against a benchmark
  `1/2 - log 2/(H log H)`, so it leaves `1/2 - 2 log 2/(H log H)` unused.

Hence `log(σ(n)/n) - γ - log log H ≤ (Mertens scalar) - (prime cost) - log 2 + 2 log 2/(H log H)`, and the
inequality follows once `(Mertens scalar) + 2 log 2/(H log H) < (113/50) H^{-1/2}/log H ≤ (prime cost)`.

**Why `100000` and not Robin's `74500`.** The prime-cost lemma (`robin_minimum_prime_cost_ge_large_scalar`)
gives `113/50` and Robin1984's scalar bound has only about `0.0012` (relative to `H^{-1/2}/log H`) of room under it
at `H = 74500`, while the extra `2 log 2/(H log H)` costs `2 log 2 · H^{-1/2} ≈ 0.0051` there. At `H ≥ 100000` the
same crude constants (`γ + 2 - log 4π ≤ 1/20`, `log 2π ≤ 46/25`) leave `2.2483 < 2.26`. The finite range
`c₀ ≤ n`, `log n < 100000` is rung W3.
-/

open Real

noncomputable section

namespace WashingtonYang

open Robin1984

/-- The Mertens summand at `2`: `log(1 - 1/2) + 1/2 = 1/2 - log 2`. -/
theorem mertens_summand_two : Mertens.M_eq_summand 2 = 1 / 2 - Real.log 2 := by
  simp only [Mertens.M_eq_summand, if_pos Nat.prime_two]
  push_cast
  rw [show (1 : ℝ) - 1 / 2 = (2 : ℝ)⁻¹ by norm_num, Real.log_inv]
  ring

/-- The Mertens sum lower bound over a set avoiding `2` gains `-m(2) = log 2 - 1/2`. -/
theorem mertens_summand_sum_lower_of_two_notMem (S : Finset ℕ) (h2 : 2 ∉ S) :
    Mertens.M - eulerMascheroniConstant - Mertens.M_eq_summand 2 ≤
      Finset.sum S Mertens.M_eq_summand := by
  have h := robin_mertens_summand_sum_lower (insert 2 S)
  rw [Finset.sum_insert h2] at h
  linarith

theorem two_notMem_support_of_odd {n : ℕ} (hodd : Odd n) : 2 ∉ n.factorization.support := by
  have h2 : ¬ 2 ∣ n := by rcases hodd with ⟨k, rfl⟩; omega
  exact Finsupp.notMem_support_iff.mpr (Nat.factorization_eq_zero_of_not_dvd h2)

/-- Robin1984's `robin_log_abundancy_le_actual_proxy` for odd `n`, with the gain `log 2 - 1/2`. -/
theorem log_abundancy_le_actual_proxy_odd {n : ℕ} (hn : n ≠ 0) (hodd : Odd n) (H : ℝ) :
    Real.log (abundancy n) ≤ eulerMascheroniConstant - Mertens.M + (1 / 2 - Real.log 2) +
      Finset.sum n.factorization.support (fun p => robinExponentLogProxy H p (n.factorization p)) +
        Real.log (n : ℝ) / (H * Real.log H) := by
  classical
  have hPrime (p : ℕ) (hp : p ∈ n.factorization.support) : Nat.Prime p :=
    Nat.prime_of_mem_primeFactors (by simpa only [Nat.support_factorization] using hp)
  have hGain := Finset.sum_le_sum (s := n.factorization.support)
    (fun p hp => robin_prime_factor_gain_le (hPrime p hp) (n.factorization p))
  have hGainEq := factorization_primeTowerTopCorrection_sum_eq_log_abundancy hn
  rw [Finsupp.sum] at hGainEq
  rw [hGainEq, Finset.sum_sub_distrib] at hGain
  have hM := mertens_summand_sum_lower_of_two_notMem n.factorization.support
    (two_notMem_support_of_odd hodd)
  rw [mertens_summand_two] at hM
  have hHeight : Finset.sum n.factorization.support
      (fun p => (n.factorization p : ℝ) * Real.log p / (H * Real.log H)) =
        Real.log (n : ℝ) / (H * Real.log H) := by
    rw [← Finset.sum_div, Real.log_nat_eq_sum_factorization, Finsupp.sum]
  have hProxy : Finset.sum n.factorization.support
      (fun p => robinExponentLogProxy H p (n.factorization p)) =
      Finset.sum n.factorization.support
        (fun p => 1 / (p : ℝ) - (Inv.inv (p : ℝ))^(n.factorization p + 1)) -
        Real.log (n : ℝ) / (H * Real.log H) := by
    rw [← hHeight, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro p hp
    have hNe : ¬ (n.factorization p = 0) := Finsupp.mem_support_iff.mp hp
    rw [robinExponentLogProxy, if_neg hNe]
    ring
  linarith

/-- The slot `p = 2` with exponent `0` in the complete budget, with its unused part made explicit. -/
theorem proxy_plus_cost_two_le {H : ℝ} (hH : 4 ≤ H) :
    robinExponentLogProxy H ((2 : ℕ) : ℝ) 0 +
        (if ((2 : ℕ) : ℝ) ≤ H / 2 then
          min (Real.log ((2 : ℕ) : ℝ) / (H * Real.log H)) ((Inv.inv ((2 : ℕ) : ℝ))^2) else 0) +
        (1 / 2 - 2 * Real.log 2 / (H * Real.log H)) ≤
      (if ((2 : ℕ) : ℝ) ≤ H then
        1 / ((2 : ℕ) : ℝ) - Real.log ((2 : ℕ) : ℝ) / (H * Real.log H) else 0) := by
  have h2a : ((2 : ℕ) : ℝ) ≤ H / 2 := by push_cast; linarith
  have h2b : ((2 : ℕ) : ℝ) ≤ H := by push_cast; linarith
  rw [robinExponentLogProxy, if_pos rfl, if_pos h2a, if_pos h2b]
  have hMin := min_le_left (Real.log ((2 : ℕ) : ℝ) / (H * Real.log H)) ((Inv.inv ((2 : ℕ) : ℝ))^2)
  push_cast at hMin ⊢
  have hEq : 2 * Real.log 2 / (H * Real.log H) =
      Real.log 2 / (H * Real.log H) + Real.log 2 / (H * Real.log H) := by ring
  rw [hEq]
  linarith

/-- Robin1984's `robin_complete_exponent_proxy_bound` when the exponent at `2` is `0`: the slot `p = 2` leaves
`1/2 - 2 log 2/(H log H)` of the benchmark unused. -/
theorem complete_exponent_proxy_bound_two_absent
    {H : ℝ} (hH : 4 ≤ H) (a : ℕ → ℕ) (S : Finset ℕ)
    (hPrime : ∀ p, p ∈ S → Nat.Prime p)
    (hContains : ∀ p, p ∈ Nat.primesLE (Nat.floor H) → p ∈ S)
    (ha2 : a 2 = 0) :
    Finset.sum S (fun p => robinExponentLogProxy H p (a p)) +
        Finset.sum (Nat.primesLE (Nat.floor (H / 2)))
          (fun p => min (Real.log p / (H * Real.log H)) ((Inv.inv (p : ℝ))^2)) +
        (1 / 2 - 2 * Real.log 2 / (H * Real.log H)) ≤
      Finset.sum (Nat.primesLE (Nat.floor H))
        (fun p => 1 / (p : ℝ) - Real.log p / (H * Real.log H)) := by
  classical
  have hTwo : (2 : ℝ) ≤ H := by linarith
  have hHNonneg : 0 ≤ H := by linarith
  have hHalfNonneg : 0 ≤ H / 2 := by linarith
  have hSubset : Nat.primesLE (Nat.floor H) ⊆ S := hContains
  have hHalfSubset : Nat.primesLE (Nat.floor (H / 2)) ⊆ S :=
    (Nat.primesLE_mono (Nat.floor_mono (by linarith : H / 2 ≤ H))).trans hSubset
  have h2S : 2 ∈ S := by
    apply hContains
    rw [Nat.mem_primesLE]
    exact ⟨Nat.le_floor (by push_cast; linarith), Nat.prime_two⟩
  let slack : ℝ := 1 / 2 - 2 * Real.log 2 / (H * Real.log H)
  have hTerm : ∀ p ∈ S,
      robinExponentLogProxy H (p : ℝ) (a p) +
          (if (p : ℝ) ≤ H / 2 then min (Real.log p / (H * Real.log H)) ((Inv.inv (p : ℝ))^2) else 0) +
          (if p = 2 then slack else 0) ≤
        (if (p : ℝ) ≤ H then 1 / (p : ℝ) - Real.log p / (H * Real.log H) else 0) := by
    intro p hp
    by_cases hp2 : p = 2
    · subst hp2
      rw [if_pos rfl, ha2]
      exact proxy_plus_cost_two_le hH
    · rw [if_neg hp2, add_zero]
      exact robin_exponent_proxy_plus_cost_le_benchmark (p := (p : ℝ)) hTwo
        (by exact_mod_cast (hPrime p hp).two_le) (a p)
  have hSum := Finset.sum_le_sum hTerm
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq', if_pos h2S] at hSum
  have hFilter (y : ℝ) (hy : 0 ≤ y) (hSub : Nat.primesLE (Nat.floor y) ⊆ S) :
      S.filter (fun p : ℕ => (p : ℝ) ≤ y) = Nat.primesLE (Nat.floor y) := by
    ext p
    simp only [Finset.mem_filter, Nat.mem_primesLE]
    constructor
    · intro hp
      exact ⟨Nat.le_floor hp.2, hPrime p hp.1⟩
    · intro hp
      exact ⟨hSub (Nat.mem_primesLE.mpr hp), (Nat.le_floor_iff hy).mp hp.1⟩
  rw [← Finset.sum_filter, ← Finset.sum_filter,
    hFilter (H / 2) hHalfNonneg hHalfSubset, hFilter H hHNonneg hSubset] at hSum
  exact hSum

/-- Robin1984's `robin_log_abundancy_le_complete_prime_cost` for odd `n`: the margin improves by
`log 2 - 2 log 2/(H log H)`. -/
theorem log_abundancy_le_complete_prime_cost_odd
    (hRH : RiemannHypothesis) {n : ℕ} (hn : n ≠ 0) (hodd : Odd n)
    (hH : 20000 ≤ Real.log (n : ℝ)) :
    Real.log (abundancy n) - eulerMascheroniConstant -
        Real.log (Real.log (Real.log (n : ℝ))) ≤
      robinMertensWeightedScalar (Real.log (n : ℝ)) -
        Finset.sum (Nat.primesLE (Nat.floor (Real.log (n : ℝ) / 2)))
          (fun p => min (Real.log p / (Real.log (n : ℝ) * Real.log (Real.log (n : ℝ))))
            ((Inv.inv (p : ℝ))^2)) -
        Real.log 2 + 2 * Real.log 2 / (Real.log (n : ℝ) * Real.log (Real.log (n : ℝ))) := by
  classical
  let H : ℝ := Real.log (n : ℝ)
  let S : Finset ℕ := n.factorization.support ∪ Nat.primesLE (Nat.floor H)
  have hHTwo : 2 ≤ H := by dsimp [H]; linarith
  have hHFour : 4 ≤ H := by dsimp [H]; linarith
  have hPrime (p : ℕ) (hp : p ∈ S) : Nat.Prime p := by
    rcases Finset.mem_union.mp hp with hLeft | hRight
    · exact Nat.prime_of_mem_primeFactors (by simpa only [Nat.support_factorization] using hLeft)
    · exact Nat.prime_of_mem_primesLE hRight
  have hContains : ∀ p, p ∈ Nat.primesLE (Nat.floor H) → p ∈ S :=
    fun p hp => Finset.mem_union_right _ hp
  have ha2 : n.factorization 2 = 0 :=
    Finsupp.notMem_support_iff.mp (two_notMem_support_of_odd hodd)
  have hProxy := complete_exponent_proxy_bound_two_absent hHFour n.factorization S hPrime hContains ha2
  have hSubset : n.factorization.support ⊆ S := Finset.subset_union_left
  have hSumEq : Finset.sum n.factorization.support
      (fun p => robinExponentLogProxy H p (n.factorization p)) =
      Finset.sum S (fun p => robinExponentLogProxy H p (n.factorization p)) := by
    apply Finset.sum_subset hSubset
    intro p _ hp
    have hZero : n.factorization p = 0 := Finsupp.notMem_support_iff.mp hp
    rw [robinExponentLogProxy, hZero, if_pos rfl]
  rw [← hSumEq] at hProxy
  have hArithmetic := log_abundancy_le_actual_proxy_odd hn hodd H
  have hPrimeSum := nicolasPrimeReciprocalSum_eq hHTwo
  rw [robin_theta_tail_eq_psi_sub_prime_power hHTwo] at hPrimeSum
  unfold nicolasThetaError at hPrimeSum
  have hTail := robin_prime_power_sub_psi_tail_le_scalar hRH hH
  rw [Finset.sum_sub_distrib, ← Finset.sum_div, ← Chebyshev.theta_eq_sum_primesLE] at hProxy
  simp only [sub_div] at hPrimeSum
  change Real.log (abundancy n) - eulerMascheroniConstant - Real.log (Real.log H) ≤
    robinMertensWeightedScalar H -
      Finset.sum (Nat.primesLE (Nat.floor (H / 2)))
        (fun p => min (Real.log p / (H * Real.log H)) ((Inv.inv (p : ℝ))^2)) -
      Real.log 2 + 2 * Real.log 2 / (H * Real.log H)
  change robinPrimePowerWeightedTail 1 H - robinPsiWeightedErrorIntegral 1 H ≤
    robinMertensWeightedScalar H at hTail
  change Real.log (abundancy n) ≤ eulerMascheroniConstant - Mertens.M + (1 / 2 - Real.log 2) +
    Finset.sum n.factorization.support (fun p => robinExponentLogProxy H p (n.factorization p)) +
      H / (H * Real.log H) at hArithmetic
  linarith

/-- The explicit large-height coefficient: for `H ≥ 100000`, the Mertens scalar plus the cost of the slot
`p = 2` stays below `(113/50) H^{-1/2}/log H` (the prime-cost lower bound). Crude constants suffice:
`2.05 + 1.45 q + 8.2 q² + 1.84/316 + 2 (0.69315)/316 ≤ 2.2484 < 2.26` with `q = 1/log H ≤ 2/23`. -/
theorem mertensScalar_add_two_slot_lt {H : ℝ} (hH : 100000 ≤ H) :
    robinMertensWeightedScalar H + 2 * Real.log 2 / (H * Real.log H) <
      (113 / 50 : ℝ) * (H ^ (-(1 / 2 : ℝ)) * Inv.inv (Real.log H)) := by
  have hHOne : 1 < H := by linarith
  have hHPos : 0 < H := by linarith
  have hLogPos := Real.log_pos hHOne
  -- log H ≥ log 100000 = 5 log 10 ≥ 23/2
  have hLog1e5 : Real.log (100000 : ℝ) = 5 * Real.log 10 := by
    rw [show (100000 : ℝ) = 10 ^ 5 by norm_num, Real.log_pow]; norm_num
  have hLogLow : (23 / 2 : ℝ) ≤ Real.log H := by
    have := Real.log_le_log (by norm_num : (0 : ℝ) < 100000) hH
    linarith [robin_log_ten_bounds.1]
  set q := Inv.inv (Real.log H) with hqdef
  have hQ : q ≤ (2 / 23 : ℝ) := by
    have h := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 23 / 2) hLogLow
    norm_num only [one_div, inv_div, inv_inv] at h
    exact h
  have hQNonneg : 0 ≤ q := inv_nonneg.mpr hLogPos.le
  have hQSq : q ^ 2 ≤ (2 / 23 : ℝ) ^ 2 := by gcongr
  have hLogQ : Real.log H * q = 1 := by rw [hqdef]; field_simp
  -- H^{-1/2} ≤ 1/316
  have hHalf := robin_rpow_neg_div_le_of_pow (a := 1) (d := 2) (b := (1 / 316 : ℝ))
    hHPos (by norm_num) (by omega) (by norm_num; linarith)
  norm_num at hHalf
  set h := H ^ (-(1 / 2 : ℝ)) with hhdef
  have hhNonneg : 0 ≤ h := Real.rpow_nonneg hHPos.le _
  -- H^{-1/6} ≤ (17/10) q
  have hSixthBase := robin_rpow_neg_div_le_of_pow (x := (100000 : ℝ)) (a := 1) (d := 6)
    (b := (147 / 1000 : ℝ)) (by norm_num) (by norm_num) (by omega) (by norm_num)
  norm_num at hSixthBase
  have hMono := robin_log_mul_rpow_neg_le (b := (100000 : ℝ)) (by norm_num) hH
    (r := (1 / 6 : ℝ)) (by norm_num) (by rw [hLog1e5]; nlinarith [robin_log_ten_bounds.1])
  have hBase : Real.log (100000 : ℝ) * (100000 : ℝ) ^ (-(1 / 6 : ℝ)) ≤ (17 / 10 : ℝ) := by
    have hL := hLog1e5 ▸ (show 5 * Real.log 10 ≤ (5 * (288 / 125) : ℝ) by
      linarith [robin_log_ten_bounds.2])
    have hProd := mul_le_mul hL hSixthBase (Real.rpow_nonneg (by norm_num) _) (by norm_num)
    linarith
  have hSixth : H ^ (-(1 / 6 : ℝ)) ≤ (17 / 10 : ℝ) * q := by
    have h1 := mul_le_mul_of_nonneg_right (hMono.trans hBase) hQNonneg
    calc H ^ (-(1 / 6 : ℝ)) = (Real.log H * H ^ (-(1 / 6 : ℝ))) * q := by
          rw [mul_right_comm, hLogQ, one_mul]
      _ ≤ _ := h1
  have hC := mul_le_mul_of_nonneg_right robin_zero_constant_le_one_twentieth
    (show 0 ≤ 1 + q + 4 * q ^ 2 by positivity)
  have hPi := mul_le_mul robin_log_two_pi_upper hHalf hhNonneg (by norm_num : (0 : ℝ) ≤ 46 / 25)
  have hTwoLog := mul_le_mul robin_log_two_upper hHalf hhNonneg (by norm_num : (0 : ℝ) ≤ 69315 / 100000)
  have hPoly :
      (2 + (eulerMascheroniConstant + 2 - Real.log (4 * π))) +
        ((eulerMascheroniConstant + 2 - Real.log (4 * π)) - 2) * q +
        (8 + 4 * (eulerMascheroniConstant + 2 - Real.log (4 * π))) * q ^ 2 +
        2 * H ^ (-(1 / 6 : ℝ)) + Real.log (2 * π) * h + 2 * (Real.log 2 * h) < (113 / 50 : ℝ) := by
    nlinarith
  -- the slot cost in the same scale: 2 log 2/(H log H) = (h q) (2 log 2 h)
  have hhh : h * h = H⁻¹ := by
    rw [hhdef, ← Real.rpow_add hHPos]; norm_num; exact Real.rpow_neg_one H
  have hSlot : 2 * Real.log 2 / (H * Real.log H) = (h * q) * (2 * (Real.log 2 * h)) := by
    have : (h * q) * (2 * (Real.log 2 * h)) = 2 * Real.log 2 * (h * h) * q := by ring
    rw [this, hhh, hqdef]
    field_simp
  rw [robinMertensWeightedScalar_normalized hHOne, hSlot]
  have hScalePos : 0 < h * q := mul_pos (Real.rpow_pos_of_pos hHPos _) (inv_pos.mpr hLogPos)
  nlinarith [mul_lt_mul_of_pos_left hPoly hScalePos]

/-- **Washington–Yang, direction RH ⇒ inequality, large height (W2).** Under RH, every odd `n` with
`log n ≥ 100000` satisfies `σ(n) < (e^γ/2) n log log n`. -/
theorem oddIneq_of_RH_large_log (hRH : RiemannHypothesis) {n : ℕ} (hodd : Odd n)
    (hH : 100000 ≤ Real.log (n : ℝ)) : OddIneq n := by
  have hn : n ≠ 0 := by rintro rfl; norm_num at hH
  have hnPos : 0 < n := Nat.pos_of_ne_zero hn
  have hnReal : (0 : ℝ) < n := by exact_mod_cast hnPos
  set H := Real.log (n : ℝ) with hHdef
  have hHOne : 1 < H := by linarith
  have hLogHPos := Real.log_pos hHOne
  have hBound := log_abundancy_le_complete_prime_cost_odd hRH hn hodd (by linarith)
  have hScalar := mertensScalar_add_two_slot_lt hH
  have hCost := robin_minimum_prime_cost_ge_large_scalar hRH (by linarith : (74500 : ℝ) ≤ H)
  have hLog : Real.log (abundancy n) <
      eulerMascheroniConstant - Real.log 2 + Real.log (Real.log H) := by linarith
  -- `log log n = log H`, so the target bound is `B = (e^γ/2) log H`
  set B := exp eulerMascheroniConstant / 2 * Real.log H with hBdef
  have hBPos : 0 < B := mul_pos (by positivity) hLogHPos
  have hBLog : Real.log B = eulerMascheroniConstant - Real.log 2 + Real.log (Real.log H) := by
    rw [hBdef, Real.log_mul (by positivity) hLogHPos.ne', Real.log_div (exp_pos _).ne' (by norm_num),
      Real.log_exp]
  have hAb : abundancy n < B := by
    rw [← hBLog] at hLog
    exact (Real.log_lt_log_iff (abundancy_pos hnPos) hBPos).mp hLog
  unfold abundancy Core.sigmaOneNat at hAb
  unfold OddIneq
  have := (div_lt_iff₀ hnReal).mp hAb
  rw [hBdef] at this
  have hEq : exp eulerMascheroniConstant / 2 * Real.log H * (n : ℝ) =
      exp eulerMascheroniConstant / 2 * (n : ℝ) * Real.log (Real.log (n : ℝ)) := by rw [hHdef]; ring
  linarith

end WashingtonYang
