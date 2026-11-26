import LeanCert.Tactic
import LeanClassics.IdonealList
import LeanClassics.Nicolas
import LeanClassics.IdonealCoverNumeric
import LeanClassics.IdonealCoverDigamma

/-!
# Idoneal E4b: `IdonealNumericCover` holds

`idonealNumericCover : IdonealNumericCover`, with the single choice δ = 1/12 for every n ≥ d0
(problems/idoneal/e4/E4_BUDGET.md).

* `oaiRHS_twelfth_ge`: `oaiRHS (1/12) q ≥ K − 2 δ² log(q/π)` with the explicit constant `coverK` built from the
  E4a enclosures (`IdonealCoverNumeric`, `IdonealCoverDigamma`) and `γ < 0.57725` (`EulerGammaBounds`).
* `oddPrimeCount_bound`: with `R = r(n) + 1`, `R log 2 ≤ 11 log 2 + α (log n − log d0)`, `α = 11/25`, for n ≥ d0.
  From `N_R ≤ 2n` (`Nicolas.prod_primes_bounds` on {2} ∪ odd prime factors) and `N_{12+j} ≥ N_12 · 41^j`.
* `totient_bound`: for f > 0 with f² ≤ 4n, `log(f/φ(f)) ≤ log M_7 + (β − α)(log n − log d0)`, `β = 1/2 − 2δ²`.
  From `f/φ(f) ≤ M_k`, `N_k ≤ f` (`Nicolas.div_totient_le_primorialK`, `primorialK_le`), `M_{7+j} ≤ M_7 (19/18)^j`
  and `N_{8+j} ≥ N_8 · 23^j`.
* the remaining inequality is one closed numeric comparison at n = d0 (`cover_margin`, LeanCert, kernel trust).
-/

open Real Finset LeanClassics.IdonealList LeanClassics.IdonealConsts LeanClassics.Nicolas

noncomputable section

namespace LeanClassics.IdonealCover

/-! ### Small primes and primorials -/

lemma nth_prime_of_count {k p : ℕ} (hp : p.Prime) (h : Nat.count Nat.Prime p = k) :
    Nat.nth Nat.Prime k = p := by
  rw [← h]; exact Nat.nth_count hp

lemma nth_prime_mono {j k : ℕ} (h : j ≤ k) : Nat.nth Nat.Prime j ≤ Nat.nth Nat.Prime k :=
  (Nat.nth_strictMono primes_infinite).monotone h

lemma nth5 : Nat.nth Nat.Prime 5 = 13 := nth_prime_of_count (by norm_num) (by decide)
lemma nth6 : Nat.nth Nat.Prime 6 = 17 := nth_prime_of_count (by norm_num) (by decide)
lemma nth7 : Nat.nth Nat.Prime 7 = 19 := nth_prime_of_count (by norm_num) (by decide)
lemma nth8 : Nat.nth Nat.Prime 8 = 23 := nth_prime_of_count (by norm_num) (by decide)
lemma nth9 : Nat.nth Nat.Prime 9 = 29 := nth_prime_of_count (by norm_num) (by decide)
lemma nth10 : Nat.nth Nat.Prime 10 = 31 := nth_prime_of_count (by norm_num) (by decide)
lemma nth11 : Nat.nth Nat.Prime 11 = 37 := nth_prime_of_count (by norm_num) (by decide)
lemma nth12 : Nat.nth Nat.Prime 12 = 41 := nth_prime_of_count (by norm_num) (by decide)

lemma primorialK_succ_eq (k : ℕ) : primorialK (k + 1) = primorialK k * Nat.nth Nat.Prime k := by
  simp [primorialK, prod_range_succ]

lemma primorialK_eight : primorialK 8 = 9699690 := by
  simp [primorialK, prod_range_succ, Nat.nth_prime_zero_eq_two, Nat.nth_prime_one_eq_three,
    Nat.nth_prime_two_eq_five, Nat.nth_prime_three_eq_seven, Nat.nth_prime_four_eq_eleven, nth5, nth6, nth7]

lemma primorialK_twelve : primorialK 12 = 7420738134810 := by
  simp [primorialK, prod_range_succ, Nat.nth_prime_zero_eq_two, Nat.nth_prime_one_eq_three,
    Nat.nth_prime_two_eq_five, Nat.nth_prime_three_eq_seven, Nat.nth_prime_four_eq_eleven, nth5, nth6, nth7,
    nth8, nth9, nth10, nth11]

/-- `M_k = N_k/φ(N_k)` as the Euler product. -/
def M (k : ℕ) : ℝ := ∏ i ∈ range k, (1 - 1 / (Nat.nth Nat.Prime i : ℝ))⁻¹

lemma M_seven : M 7 = 17017 / 3072 := by
  simp [M, prod_range_succ, Nat.nth_prime_zero_eq_two, Nat.nth_prime_one_eq_three,
    Nat.nth_prime_two_eq_five, Nat.nth_prime_three_eq_seven, Nat.nth_prime_four_eq_eleven, nth5, nth6]
  norm_num

lemma primorialK_ge_pow (base : ℕ) {b : ℕ} (hb : b ≤ Nat.nth Nat.Prime base) (j : ℕ) :
    primorialK base * b ^ j ≤ primorialK (base + j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [← add_assoc, primorialK_succ_eq, pow_succ, ← mul_assoc]
    exact Nat.mul_le_mul ih (hb.trans (nth_prime_mono (by omega)))

lemma M_le_pow (j : ℕ) : M (7 + j) ≤ M 7 * (19 / 18 : ℝ) ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hstep : M (7 + (j + 1)) = M (7 + j) * (1 - 1 / (Nat.nth Nat.Prime (7 + j) : ℝ))⁻¹ := by
      rw [← add_assoc, M, prod_range_succ]; rfl
    have hp : (1 - 1 / (Nat.nth Nat.Prime (7 + j) : ℝ))⁻¹ ≤ 19 / 18 := by
      have h := inv_one_sub_anti (p := 19) (q := Nat.nth Nat.Prime (7 + j)) (by norm_num)
        (nth7 ▸ nth_prime_mono (by omega))
      norm_num at h ⊢; exact h
    have hM0 : 0 ≤ M (7 + j) := prod_nonneg fun i _ => (inv_one_sub_pos (nth_prime_prime i)).le
    rw [hstep, pow_succ, ← mul_assoc]
    have hM7 : 0 ≤ M 7 := prod_nonneg fun i _ => (inv_one_sub_pos (nth_prime_prime i)).le
    exact mul_le_mul ih hp (inv_one_sub_pos (nth_prime_prime _)).le (by positivity)

/-! ### `r(n)` and `φ(f)/f` -/

/-- `N_{r(n)+1} ≤ 2n`: the odd prime factors with 2 adjoined are `r(n) + 1` distinct primes. -/
lemma primorialK_oddPrimeCount_le {n : ℕ} (hn : n ≠ 0) : primorialK (oddPrimeCount n + 1) ≤ 2 * n := by
  set S := n.primeFactors.filter (· ≠ 2)
  have h2 : (2 : ℕ) ∉ S := by simp [S]
  have hT := (prod_primes_bounds (insert 2 S) fun p hp => by
    rcases mem_insert.mp hp with rfl | hp
    · exact Nat.prime_two
    · exact Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1).1
  rw [card_insert_of_notMem h2, prod_insert h2] at hT
  have hS : ∏ p ∈ S, p ≤ n :=
    Nat.le_of_dvd (Nat.pos_of_ne_zero hn)
      ((prod_dvd_prod_of_subset _ _ _ (filter_subset _ _)).trans (Nat.prod_primeFactors_dvd n))
  exact hT.trans (Nat.mul_le_mul_left 2 hS)

lemma log_d0_le {n : ℕ} (hn : d0 ≤ n) : (d0Exponent : ℝ) ≤ Real.log n ∧ (0 : ℝ) < n := by
  have hpos : (0 : ℝ) < n := (Real.exp_pos _).trans_le hn
  exact ⟨(Real.le_log_iff_exp_le hpos).mpr hn, hpos⟩

/-! ### Closed numeric facts (LeanCert, kernel trust) -/

lemma num_a1 : Real.log 2 ≤ 11 / 25 * (Real.log 7420738134810 - Real.log 2 - (d0Exponent : ℝ)) := by
  rw [d0Exponent]; push_cast
  leancert (trust := kernel)

lemma num_a2 : Real.log 2 ≤ 11 / 25 * Real.log 41 := by
  leancert (trust := kernel)

lemma num_b1 : Real.log (19 / 18) ≤
    (1 / 2 - 2 * (1 / 12) ^ 2 - 11 / 25) * (2 * Real.log 9699690 - Real.log 4 - (d0Exponent : ℝ)) := by
  rw [d0Exponent]; push_cast
  leancert (trust := kernel)

lemma num_b2 : Real.log (19 / 18) ≤ (1 / 2 - 2 * (1 / 12) ^ 2 - 11 / 25) * (2 * Real.log 23) := by
  leancert (trust := kernel)

/-! ### The two growth bounds -/

/-- `(r(n) + 1) log 2 ≤ 11 log 2 + (11/25)(log n − log d0)` for `n ≥ d0`. -/
theorem oddPrimeCount_bound {n : ℕ} (hn : d0 ≤ n) :
    ((oddPrimeCount n + 1 : ℕ) : ℝ) * Real.log 2 ≤ 11 * Real.log 2 + 11 / 25 * (Real.log n - d0Exponent) := by
  obtain ⟨hlog, hpos⟩ := log_d0_le hn
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rcases Nat.lt_or_ge (oddPrimeCount n + 1) 12 with h | h
  · have hR : ((oddPrimeCount n + 1 : ℕ) : ℝ) ≤ 11 := by exact_mod_cast Nat.lt_succ_iff.mp h
    nlinarith
  · obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le h
    have hP := (primorialK_ge_pow 12 (b := 41) nth12.ge j).trans
      (hj ▸ primorialK_oddPrimeCount_le (n := n) (by exact_mod_cast hpos.ne'))
    rw [primorialK_twelve] at hP
    have hPr : (7420738134810 : ℝ) * 41 ^ j ≤ 2 * n := by exact_mod_cast hP
    have hlogP : Real.log 7420738134810 + j * Real.log 41 ≤ Real.log 2 + Real.log n := by
      have := Real.log_le_log (by positivity) hPr
      rwa [Real.log_mul (by norm_num) (by positivity), Real.log_pow, Real.log_mul (by norm_num) hpos.ne'] at this
    rw [hj]; push_cast
    have ha1 := num_a1
    have ha2 := num_a2
    have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    nlinarith

/-- `log(f/φ(f)) ≤ log M_7 + (β − α)(log n − log d0)` for `n ≥ d0`, `f > 0`, `f² ≤ 4n`. -/
theorem totient_bound {n f : ℕ} (hn : d0 ≤ n) (hf : 0 < f) (hf2 : f ^ 2 ≤ 4 * n) :
    Real.log ((f : ℝ) / f.totient) ≤
      Real.log (M 7) + (1 / 2 - 2 * (1 / 12) ^ 2 - 11 / 25) * (Real.log n - d0Exponent) := by
  obtain ⟨hlog, hpos⟩ := log_d0_le hn
  have hfr : (0 : ℝ) < f := by exact_mod_cast hf
  have htot : (0 : ℝ) < f.totient := by exact_mod_cast Nat.totient_pos.mpr hf
  have hdiv : (f : ℝ) / f.totient ≤ M f.primeFactors.card := by
    have := div_totient_le_primorialK hf.ne'
    rwa [primorialK_div_totient] at this
  have hfpos : 0 < (f : ℝ) / f.totient := div_pos hfr htot
  have hMpos : ∀ k, 0 < M k := fun k => prod_pos fun i _ => inv_one_sub_pos (nth_prime_prime i)
  have hM7 : 0 < M 7 := hMpos 7
  have hc : (0 : ℝ) ≤ 1 / 2 - 2 * (1 / 12) ^ 2 - 11 / 25 := by norm_num
  set k := f.primeFactors.card with hk
  rcases Nat.lt_or_ge k 8 with h | h
  · have hmono : M k ≤ M 7 := by
      have := primorialK_div_totient_mono (Nat.lt_succ_iff.mp h)
      rwa [primorialK_div_totient, primorialK_div_totient] at this
    have := Real.log_le_log hfpos (hdiv.trans hmono)
    nlinarith
  · obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le h
    have hMk : M k ≤ M 7 * (19 / 18 : ℝ) ^ (j + 1) := by
      rw [hj, show 8 + j = 7 + (j + 1) by omega]; exact M_le_pow (j + 1)
    have hP : primorialK 8 * 23 ^ j ≤ f :=
      (primorialK_ge_pow 8 (b := 23) nth8.ge j).trans (hj ▸ primorialK_le hf.ne')
    rw [primorialK_eight] at hP
    have hPr : ((9699690 : ℝ) * 23 ^ j) ^ 2 ≤ 4 * n := by
      have h1 : (9699690 : ℝ) * 23 ^ j ≤ f := by exact_mod_cast hP
      have h2 : (f : ℝ) ^ 2 ≤ 4 * n := by exact_mod_cast hf2
      exact (pow_le_pow_left₀ (by positivity) h1 2).trans h2
    have hlogP : 2 * (Real.log 9699690 + j * Real.log 23) ≤ Real.log 4 + Real.log n := by
      have := Real.log_le_log (by positivity) hPr
      rwa [Real.log_pow, Real.log_mul (by norm_num) (by positivity), Real.log_pow,
        Real.log_mul (by norm_num) hpos.ne'] at this
    have hlf : Real.log ((f : ℝ) / f.totient) ≤ Real.log (M 7) + (j + 1) * Real.log (19 / 18) := by
      have := Real.log_le_log hfpos (hdiv.trans hMk)
      rw [Real.log_mul hM7.ne' (by positivity), Real.log_pow] at this
      push_cast at this; exact this
    have hb1 := num_b1
    have hb2 := num_b2
    have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    nlinarith

/-! ### The q-free part of `oaiRHS (1/12)` -/

/-- The constant `K` with `oaiRHS (1/12) q ≥ K − 2 δ² log(q/π)`. -/
def coverK : ℝ :=
  Real.log ((Atoms.Z2lo : ℝ) / (Atoms.Z1hi : ℝ))
    - (1 / 12 + (1 / 12) ^ 2 / (2 * (1 / 8))) * ((Atoms.ZDhi : ℝ) / (Atoms.Z1lo : ℝ) + (-0.4236) / 2)
    - 0.57725 * (1 / 12) / 2

theorem oaiRHS_twelfth_ge (q : ℕ) :
    coverK - 2 * (1 / 12) ^ 2 * Real.log (q / Real.pi) ≤ oaiRHS (1 / 12) q := by
  have e1 : ((1 + 1 / 12 : ℝ) : ℂ) = ((13 / 12 : ℝ) : ℂ) := by norm_num
  have e2 : ((2 * (1 + 1 / 12) : ℝ) : ℂ) = ((13 / 6 : ℝ) : ℂ) := by norm_num
  have e3 : (1 : ℝ) + 1 / 12 / 2 = 1 + 1 / 24 := by norm_num
  rw [oaiRHS, e1, e2, e3]
  have hz1 := zeta_thirteen_twelfths_le
  have hz1' := zeta_thirteen_twelfths_ge
  have hz2 := zeta_thirteen_sixths_ge
  have hld := neg_logDeriv_zeta_thirteen_twelfths_le
  have hpsi := digamma_one_add_twentyfourth_le
  have hg := LeanClassics.EulerGammaBounds.eulerMascheroniConstant_lt
  have hZ2 : (0 : ℝ) < (Atoms.Z2lo : ℝ) := by rw [Atoms.Z2lo]; norm_num
  have hZ1 : (0 : ℝ) < (Atoms.Z1hi : ℝ) := by rw [Atoms.Z1hi]; norm_num
  have hZ1lo : (0 : ℝ) < (Atoms.Z1lo : ℝ) := by rw [Atoms.Z1lo]; norm_num
  have hld' : -(logDeriv riemannZeta ((13 / 12 : ℝ) : ℂ)).re ≤ (Atoms.ZDhi : ℝ) / (Atoms.Z1lo : ℝ) := by
    simpa [Complex.neg_re] using hld
  have hlog : Real.log ((Atoms.Z2lo : ℝ) / (Atoms.Z1hi : ℝ)) ≤
      Real.log ((riemannZeta ((13 / 6 : ℝ) : ℂ)).re / (riemannZeta ((13 / 12 : ℝ) : ℂ)).re) := by
    apply Real.log_le_log (div_pos hZ2 hZ1)
    exact div_le_div₀ (hZ2.le.trans hz2) hz2 (by linarith [hz1, hz1', hZ1lo]) hz1
  have hbr : -(logDeriv riemannZeta ((13 / 12 : ℝ) : ℂ)).re + IdonealL1.digamma (1 + 1 / 24) / 2 ≤
      (Atoms.ZDhi : ℝ) / (Atoms.Z1lo : ℝ) + (-0.4236) / 2 := by linarith
  have hcoef : (0 : ℝ) ≤ 1 / 12 + (1 / 12) ^ 2 / (2 * (1 / 8)) := by norm_num
  have hmul := mul_le_mul_of_nonneg_left hbr hcoef
  rw [coverK]
  have e4 : (1 / 12 : ℝ) ^ 2 * Real.log (q / Real.pi) / (4 * (1 / 8)) = 2 * (1 / 12) ^ 2 * Real.log (q / Real.pi) := by
    ring
  rw [e4]
  nlinarith

/-! ### The closed check at n = d0 -/

lemma log_two_mem : 0.693147 ≤ Real.log 2 ∧ Real.log 2 ≤ 0.693148 :=
  ⟨by leancert (trust := kernel), by leancert (trust := kernel)⟩

lemma log_pi_mem : 1.144729 ≤ Real.log Real.pi ∧ Real.log Real.pi ≤ 1.144730 :=
  ⟨by leancert (trust := kernel), by leancert (trust := kernel)⟩

lemma log_Z_ge : -2.123821 ≤ Real.log ((Atoms.Z2lo : ℝ) / (Atoms.Z1hi : ℝ)) := by
  rw [Atoms.Z2lo, Atoms.Z1hi]; push_cast
  leancert (trust := kernel)

lemma log_M7_le : Real.log (17017 / 3072) ≤ 1.711885 := by
  leancert (trust := kernel)

lemma cover_margin :
    11 * Real.log 2 + Real.log (17017 / 3072) - (1 / 2 - 2 * (1 / 12) ^ 2) * (d0Exponent : ℝ) <
      Real.log 2 - Real.log Real.pi + coverK - 2 * (1 / 12) ^ 2 * (Real.log 4 - Real.log Real.pi) := by
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  obtain ⟨h2a, h2b⟩ := log_two_mem
  obtain ⟨hpa, hpb⟩ := log_pi_mem
  have hZ := log_Z_ge
  have hM := log_M7_le
  rw [h4, coverK, d0Exponent, Atoms.ZDhi, Atoms.Z1lo]
  push_cast
  norm_num
  linarith

/-! ### The cover -/

/-- **`IdonealNumericCover` holds**, with δ = 1/12 for every n ≥ d0. -/
theorem idonealNumericCover : IdonealNumericCover := by
  intro n hn
  refine ⟨1 / 12, by norm_num, ?_⟩
  intro q f hq1 hq4 hf0 hf2
  obtain ⟨hlog, hpos⟩ := log_d0_le hn
  have hA := oddPrimeCount_bound hn
  have hB := totient_bound hn hf0 hf2
  have hO := oaiRHS_twelfth_ge q
  have hM := cover_margin
  rw [M_seven] at hB
  have hfr : (0 : ℝ) < f := by exact_mod_cast hf0
  have htot : (0 : ℝ) < f.totient := by exact_mod_cast Nat.totient_pos.mpr hf0
  have hqr : (0 : ℝ) < q := by exact_mod_cast (zero_lt_one.trans hq1)
  have hq4r : (q : ℝ) ≤ 4 * n := by exact_mod_cast hq4
  have hpi := Real.pi_pos
  -- log(q/π) ≤ log 4 + log n − log π
  have hq : Real.log (q / Real.pi) ≤ Real.log 4 + Real.log n - Real.log Real.pi := by
    have := Real.log_le_log (div_pos hqr hpi) (div_le_div_of_nonneg_right hq4r hpi.le)
    rw [Real.log_div hqr.ne' hpi.ne', Real.log_div (by positivity) hpi.ne',
      Real.log_mul (by norm_num) hpos.ne'] at this
    rw [Real.log_div hqr.ne' hpi.ne']; linarith
  -- log(φ(f)/f) = −log(f/φ(f))
  have hphi : Real.log ((f.totient : ℝ) / f) = -Real.log ((f : ℝ) / f.totient) := by
    rw [← Real.log_inv, inv_div]
  -- the logarithm of the right side
  set o := oaiRHS (1 / 12) q
  have hsqrt : Real.sqrt n = Real.exp (Real.log n / 2) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hpos]; ring_nf
  have hR : 2 * Real.sqrt n / Real.pi * Real.exp o * ((f.totient : ℝ) / f) =
      Real.exp (Real.log 2 + Real.log n / 2 - Real.log Real.pi + o + Real.log ((f.totient : ℝ) / f)) := by
    rw [Real.exp_add, Real.exp_add, Real.exp_sub, Real.exp_add, Real.exp_log (by norm_num), Real.exp_log hpi,
      Real.exp_log (div_pos htot hfr), hsqrt]
  have hL : (2 : ℝ) ^ (oddPrimeCount n + 1) = Real.exp (((oddPrimeCount n + 1 : ℕ) : ℝ) * Real.log 2) := by
    rw [mul_comm, Real.exp_mul, Real.exp_log (by norm_num), Real.rpow_natCast]
  rw [hR, hL, Real.exp_lt_exp, hphi]
  have hlogn : 0 ≤ (1 / 12 : ℝ) := by norm_num
  nlinarith

end LeanClassics.IdonealCover
