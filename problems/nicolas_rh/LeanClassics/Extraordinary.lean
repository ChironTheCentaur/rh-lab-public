import LeanClassics.ExtraordinaryCerts
import LeanClassics.Gronwall
import LeanClassics.RobinSuperabundant

/-!
# Caveney–Nicolas–Sondow: Robin's inequality holds iff `4` is the only extraordinary number

`σ(n) = ∑_{d ∣ n} d` is Mathlib's `ArithmeticFunction.sigma 1`, `γ` is Mathlib's
`Real.eulerMascheroniConstant`, `G n = σ(n) / (n log log n)` (`ExtraordinaryDefs.G`), and
`IsExtraordinary N` is Definition 1 of G. Caveney, J.-L. Nicolas, J. Sondow, *Robin's theorem, primes,
and a new elementary reformulation of the Riemann Hypothesis*, Integers 11 (2011) A33
(arXiv:1110.5078v2): `N` composite, `G(N/p) ≤ G(N)` for every prime `p ∣ N`, and `G(aN) ≤ G(N)` for
every `a ≥ 1`.

* `robinStatement_iff_forall_isExtraordinary_iff`: `RobinStatement` (`σ(n) < e^γ n log log n` for
  every `n > 5040`, `Robin.RobinStatement`) holds iff, for every `N`, `IsExtraordinary N ↔ N = 4`.
  Combined with Robin's criterion (`RobinStatement ↔ RH`) this is their Theorem 5. **Robin's
  criterion itself is not proved in this package**; see `NicolasRH.Extraordinary` in
  `problems/nicolas_rh` for the composition with Robin1984's proof of it.
* `exists_isExtraordinary_of_not_robinStatement`: their Corollary 1 in the form used: if Robin's
  inequality fails for some `n > 5040`, then `G` attains its maximum over `n > 5040`, and the least
  `N > 5040` where it does is extraordinary.
* `exists_G_gt`: their Lemma 1, lower half: for every `n₀ ≥ 1` and `c < e^γ` there is `a ≥ 1` with
  `c < G(a n₀)` (from Gronwall's lower half and `k σ(m) ≤ σ(k m)`).
* `isExtraordinary_four`: under `RobinStatement`, `4` is extraordinary. (The paper uses Robin's
  unconditional bound `G(n) < e^γ + 0.6483/(log log n)²` here; that bound is not formalized, so this
  file uses `RobinStatement` for `n > 5040` and `σ(n)/n < 19345/5040` below.)

Proof (as in the paper, with one change). (⇒) An extraordinary `N` has `G(N) ≥ e^γ` by (ii) and
Lemma 1, so `N ≤ 5040` by `RobinStatement`, so `N` is one of Robin's 26 exceptions
(`RobinFinite.robinIneq_iff_of_le_5040`), and for each composite exception `N ≠ 4` a certificate
`G(N) < G(N/p)` contradicts (i) (Lemma 2). (⇐) If Robin's inequality fails above 5040, take the least
maximiser `N` of `G` on `n > 5040`; it is composite (a prime `N > 5040` has `G(N) < 1`), satisfies
(ii) by maximality, and satisfies (i): `r = N/p > 5040` by minimality, `r ≤ 5040` off the exceptions
by Robin's inequality at `r`, and `r` an exception is impossible because then `G(N) < e^γ`. The change:
the paper rules out `p ≤ 7` here by a computation of `G` on `5041 ≤ n ≤ 35280`; this file instead
checks `G(pr) < 1.78095` at the eight products `pr > 5040` with `p ∈ {2, 3, 5, 7}` (`big_n`) and uses
Lemma 3 (`eleven_r`) for `p ≥ 11`.
-/

open Real Filter Finset LeanClassics.EulerGammaBounds LeanClassics.Robin LeanClassics.RobinFinite
open ArithmeticFunction (sigma sigma_one_apply)

noncomputable section

namespace LeanClassics.Extraordinary

/-- `k σ(m) ≤ σ(k m)`: the divisors `k d` (`d ∣ m`) are among the divisors of `k m`. -/
lemma mul_sigma_le_sigma_mul (k m : ℕ) (hk : 0 < k) (hm : 0 < m) :
    k * sigma 1 m ≤ sigma 1 (k * m) := by
  rw [sigma_one_apply, sigma_one_apply, Finset.mul_sum]
  have himg : ∑ d ∈ m.divisors, k * d = ∑ e ∈ m.divisors.image (fun d => k * d), e := by
    rw [Finset.sum_image]
    intro a _ b _ h
    exact Nat.eq_of_mul_eq_mul_left hk h
  rw [himg]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro e he
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp he
    rw [Nat.mem_divisors] at hd ⊢
    exact ⟨Nat.mul_dvd_mul_left k hd.1, (Nat.mul_pos hk hm).ne'⟩
  · intros
    exact Nat.zero_le _

/-- **Lemma 1, lower half** (Caveney–Nicolas–Sondow): for `n₀ ≥ 1` and `1 ≤ c < e^γ` there is
`a ≥ 1` with `c < G(a n₀)`. -/
theorem exists_G_gt {n₀ : ℕ} (hn₀ : 0 < n₀) {c : ℝ} (hc1 : 1 ≤ c)
    (hc : c < exp eulerMascheroniConstant) : ∃ a : ℕ, 0 < a ∧ c < G (a * n₀) := by
  set E := exp eulerMascheroniConstant with hE
  set ε := (E - c) / 2 with hε
  have hε0 : 0 < ε := by rw [hε]; linarith
  set B := 2 * c * log 2 / (E - c) with hB
  have hlog : Tendsto (fun n : ℕ => log (log (n : ℝ))) atTop atTop :=
    tendsto_log_atTop.comp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hev : ∀ᶠ ν : ℕ in atTop, n₀ ≤ ν ∧ 3 ≤ ν ∧ B ≤ log (log (ν : ℝ)) :=
    (eventually_ge_atTop n₀).and ((eventually_ge_atTop 3).and (hlog.eventually_ge_atTop B))
  obtain ⟨ν, hν, hν0, hν3, hνB⟩ := ((Gronwall.gronwall_lower hε0).and_eventually hev).exists
  refine ⟨ν, by omega, ?_⟩
  have hνr : (3 : ℝ) ≤ ν := by exact_mod_cast hν3
  have hν0r : (0 : ℝ) < ν := by linarith
  have hn₀r : (1 : ℝ) ≤ n₀ := by exact_mod_cast hn₀
  have hX3 : 3 ≤ ν * n₀ := le_trans hν3 (Nat.le_mul_of_pos_right ν hn₀)
  have hlν : 1 < log (ν : ℝ) := one_lt_log_of_three_le hν3
  have hln₀ : log (n₀ : ℝ) ≤ log ν := log_le_log (by linarith) (by exact_mod_cast hν0)
  have hln₀0 : 0 ≤ log (n₀ : ℝ) := log_nonneg hn₀r
  have hLX : log (log ((ν * n₀ : ℕ) : ℝ)) ≤ log 2 + log (log ν) := by
    rw [Nat.cast_mul, log_mul hν0r.ne' (by linarith : (0 : ℝ) < n₀).ne',
      ← log_mul (x := 2) (y := log ν) two_ne_zero (by linarith)]
    exact log_le_log (by linarith) (by linarith)
  have hσ : n₀ * sigma 1 ν ≤ sigma 1 (ν * n₀) := by
    rw [mul_comm ν n₀]; exact mul_sigma_le_sigma_mul n₀ ν hn₀ (by omega)
  have hσr : (n₀ : ℝ) * sigma 1 ν ≤ sigma 1 (ν * n₀) := by exact_mod_cast hσ
  have hkey : c * log 2 ≤ log (log (ν : ℝ)) * ε := by
    have h1 : c * log 2 / ε ≤ log (log (ν : ℝ)) := by
      calc c * log 2 / ε = B := by
            rw [hB, hε]; field_simp
        _ ≤ _ := hνB
    rwa [div_le_iff₀ hε0] at h1
  have hc0 : (0 : ℝ) ≤ c := by linarith
  have hXnn : (0 : ℝ) ≤ ((ν * n₀ : ℕ) : ℝ) := Nat.cast_nonneg _
  unfold G
  rw [lt_div_iff₀ (denom_pos hX3)]
  calc c * (((ν * n₀ : ℕ) : ℝ) * log (log ((ν * n₀ : ℕ) : ℝ)))
      ≤ c * (((ν * n₀ : ℕ) : ℝ) * (log 2 + log (log ν))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hLX hXnn) hc0
    _ = ((ν : ℝ) * n₀) * (c * log 2 + c * log (log ν)) := by push_cast; ring
    _ ≤ ((ν : ℝ) * n₀) * ((E - ε) * log (log ν)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have : E - ε = c + ε := by rw [hε]; ring
        rw [this]; nlinarith
    _ = n₀ * ((E - ε) * ν * log (log ν)) := by ring
    _ < n₀ * sigma 1 ν := mul_lt_mul_of_pos_left hν (by linarith)
    _ ≤ sigma 1 (ν * n₀) := hσr

/-- If Robin's inequality fails at some `n₁ > 5040`, then `G` has a maximiser on `n > 5040`, and
there is a least one: `G n ≤ G N` for all `n > 5040`, and `G n < G N` for `5040 < n < N`. -/
theorem exists_least_max_G {n₁ : ℕ} (h₁ : 5040 < n₁) (hG₁ : exp eulerMascheroniConstant ≤ G n₁) :
    ∃ N, 5040 < N ∧ (∀ n, 5040 < n → G n ≤ G N) ∧ ∀ n, 5040 < n → n < N → G n < G N := by
  set E := exp eulerMascheroniConstant with hE
  have hmax : ∃ M, 5040 < M ∧ ∀ n, 5040 < n → G n ≤ G M := by
    by_cases hc : ∃ m, 5040 < m ∧ E < G m
    · obtain ⟨m, hm, hGm⟩ := hc
      have hε : 0 < (G m - E) / 2 := by linarith
      obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp (Gronwall.gronwall_upper hε)
      have hT : ((Finset.range (K + m + 1)).filter (fun n => 5040 < n)).Nonempty :=
        ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hm⟩⟩
      obtain ⟨M, hM, hMmax⟩ := Finset.exists_max_image _ G hT
      rw [Finset.mem_filter] at hM
      refine ⟨M, hM.2, fun n hn => ?_⟩
      rcases Nat.lt_or_ge n (K + m + 1) with hlt | hge
      · exact hMmax n (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, hn⟩)
      · have h3 : 3 ≤ n := by omega
        have hb := hK n (by omega)
        have hGn : G n ≤ E + (G m - E) / 2 := by
          unfold G
          rw [div_le_iff₀ (denom_pos h3), ← mul_assoc]
          exact hb
        have := hMmax m (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hm⟩)
        linarith
    · push Not at hc
      exact ⟨n₁, h₁, fun n hn => (hc n hn).trans hG₁⟩
  obtain ⟨M, hM, hMmax⟩ := hmax
  classical
  have hex : ∃ n, 5040 < n ∧ G n = G M := ⟨M, hM, rfl⟩
  refine ⟨Nat.find hex, (Nat.find_spec hex).1, fun n hn => ?_, fun n hn hlt => ?_⟩
  · rw [(Nat.find_spec hex).2]; exact hMmax n hn
  · have hne := Nat.find_min hex hlt
    rw [(Nat.find_spec hex).2]
    exact lt_of_le_of_ne (hMmax n hn) (fun h => hne ⟨hn, h⟩)

/-- A prime `N > 5040` has `G(N) < 1`. -/
theorem G_prime_lt_one {N : ℕ} (hp : N.Prime) (h : 5040 < N) : G N < 1 := by
  have h3 : 3 ≤ N := by omega
  have hl := log_smooth 4 2 1 1
  norm_num at hl
  have hNr : (5040 : ℝ) ≤ N := by exact_mod_cast h.le
  have hlogN : (8.5 : ℝ) ≤ log N := by
    have := log_le_log (by norm_num) hNr
    linarith [log_two_gt_d9, log_three_gt_d9, log_five_gt_d9, log_seven_gt]
  have he2 : exp 2 < 7.39 := by
    have : exp (2 : ℝ) = exp 1 * exp 1 := by rw [← exp_add]; norm_num
    rw [this]
    have h1 := Real.exp_one_lt_d9
    have h0 := exp_pos (1 : ℝ)
    nlinarith
  have hLL : 2 ≤ log (log N) := by
    have := log_le_log (exp_pos 2) (by linarith : exp 2 ≤ log N)
    rwa [log_exp] at this
  have hN0 : (0 : ℝ) < N := by linarith
  unfold G
  rw [div_lt_iff₀ (denom_pos h3), sigma_prime hp]
  push_cast
  nlinarith

/-- `G n < 5.3` for `8 ≤ n ≤ 5040`, from `σ(n)/n < 19345/5040` and `log log n ≥ log log 8`. -/
theorem G_lt_of_le_5040 {n : ℕ} (h8 : 8 ≤ n) (h : n ≤ 5040) : G n < 5.3 := by
  have h3 : 3 ≤ n := by omega
  have hnr : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hs := sigma_div_lt_of_le_5040 (show 0 < n by omega) h
  rw [div_lt_iff₀ hnr] at hs
  have hL8 := loglog_eight_ge
  have hmono : log (log (8 : ℝ)) ≤ log (log (n : ℝ)) := by
    have h8r : (8 : ℝ) ≤ n := by exact_mod_cast h8
    exact log_le_log (log_pos (by norm_num)) (log_le_log (by norm_num) h8r)
  unfold G
  rw [div_lt_iff₀ (denom_pos h3)]
  nlinarith

/-- Under `RobinStatement`, `4` is extraordinary. -/
theorem isExtraordinary_four (h : RobinStatement) : IsExtraordinary 4 := by
  refine ⟨by norm_num, by norm_num, ?_, ?_⟩
  · intro p hp hpd
    have hp2 : p = 2 :=
      (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
        (hp.dvd_of_dvd_pow (show p ∣ 2 ^ 2 by norm_num; exact hpd))
    subst hp2
    norm_num
    linarith [G_two_neg, G_four_gt]
  · intro a ha
    rcases Nat.lt_or_ge 5040 (a * 4) with hbig | hsmall
    · have := (robinIneq_iff_G_lt (by omega)).mp (h _ hbig)
      linarith [G_four_gt, exp_eulerMascheroniConstant_lt]
    · rcases Nat.lt_or_ge a 2 with ha1 | ha2
      · obtain rfl : a = 1 := by omega
        simp
      · linarith [G_lt_of_le_5040 (show 8 ≤ a * 4 by omega) hsmall, G_four_gt]

/-- Under `RobinStatement`, every extraordinary number is `4`. -/
theorem eq_four_of_isExtraordinary (h : RobinStatement) {N : ℕ} (hN : IsExtraordinary N) :
    N = 4 := by
  obtain ⟨h1, hnp, hi, hii⟩ := hN
  have hEgt := exp_eulerMascheroniConstant_gt
  have hGN : exp eulerMascheroniConstant ≤ G N := by
    by_contra hlt
    push Not at hlt
    obtain ⟨a, ha, hGa⟩ := exists_G_gt (n₀ := N) (by omega) (c := max (G N) 1)
      (le_max_right _ _) (max_lt hlt (by linarith))
    linarith [hii a ha, le_max_left (G N) 1]
  have h4 : 4 ≤ N := by
    by_contra hlt
    interval_cases N <;> norm_num at hnp
  have h3 : 3 ≤ N := by omega
  have hR : ¬ RobinIneq N := fun hr => absurd ((robinIneq_iff_G_lt h3).mp hr) (not_lt.mpr hGN)
  have hle : N ≤ 5040 := by
    by_contra hgt
    exact hR (h N (by omega))
  have hx : N ∈ exceptions := by
    by_contra hx
    exact hR ((robinIneq_iff_of_le_5040 hle).mpr ⟨h3, hx⟩)
  simp only [exceptions, Finset.mem_insert, Finset.mem_singleton] at hx
  obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl := hx
  · exact absurd Nat.prime_three hnp
  · rfl
  · exact absurd Nat.prime_five hnp
  · exact absurd (hi 2 (by norm_num) (by norm_num)) (not_le.mpr drop_6)
  · exact absurd (hi 2 (by norm_num) (by norm_num)) (not_le.mpr drop_8)
  · exact absurd (hi 3 (by norm_num) (by norm_num)) (not_le.mpr drop_9)
  · exact absurd (hi 2 (by norm_num) (by norm_num)) (not_le.mpr drop_10)
  · exact absurd (hi 3 (by norm_num) (by norm_num)) (not_le.mpr drop_12)
  · exact absurd (hi 2 (by norm_num) (by norm_num)) (not_le.mpr drop_16)
  · exact absurd (hi 3 (by norm_num) (by norm_num)) (not_le.mpr drop_18)
  · exact absurd (hi 5 (by norm_num) (by norm_num)) (not_le.mpr drop_20)
  · exact absurd (hi 2 (by norm_num) (by norm_num)) (not_le.mpr drop_24)
  · exact absurd (hi 5 (by norm_num) (by norm_num)) (not_le.mpr drop_30)
  · exact absurd (hi 3 (by norm_num) (by norm_num)) (not_le.mpr drop_36)
  · exact absurd (hi 2 (by norm_num) (by norm_num)) (not_le.mpr drop_48)
  · exact absurd (hi 5 (by norm_num) (by norm_num)) (not_le.mpr drop_60)
  · exact absurd (hi 3 (by norm_num) (by norm_num)) (not_le.mpr drop_72)
  · exact absurd (hi 7 (by norm_num) (by norm_num)) (not_le.mpr drop_84)
  · exact absurd (hi 5 (by norm_num) (by norm_num)) (not_le.mpr drop_120)
  · exact absurd (hi 3 (by norm_num) (by norm_num)) (not_le.mpr drop_180)
  · exact absurd (hi 2 (by norm_num) (by norm_num)) (not_le.mpr drop_240)
  · exact absurd (hi 3 (by norm_num) (by norm_num)) (not_le.mpr drop_360)
  · exact absurd (hi 2 (by norm_num) (by norm_num)) (not_le.mpr drop_720)
  · exact absurd (hi 7 (by norm_num) (by norm_num)) (not_le.mpr drop_840)
  · exact absurd (hi 7 (by norm_num) (by norm_num)) (not_le.mpr drop_2520)
  · exact absurd (hi 2 (by norm_num) (by norm_num)) (not_le.mpr drop_5040)

/-- For an exception `r` and a prime `p ≥ 11`, `G(p r) < e^γ` (Lemma 3). -/
theorem G_mul_exception_lt_of_eleven_le {r p : ℕ} (hx : r ∈ exceptions) (hp : p.Prime)
    (hp11 : 11 ≤ p) : G (p * r) < exp eulerMascheroniConstant := by
  simp only [exceptions, Finset.mem_insert, Finset.mem_singleton] at hx
  obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl := hx
  · exact eleven_3 hp hp11
  · exact eleven_4 hp hp11
  · exact eleven_5 hp hp11
  · exact eleven_6 hp hp11
  · exact eleven_8 hp hp11
  · exact eleven_9 hp hp11
  · exact eleven_10 hp hp11
  · exact eleven_12 hp hp11
  · exact eleven_16 hp hp11
  · exact eleven_18 hp hp11
  · exact eleven_20 hp hp11
  · exact eleven_24 hp hp11
  · exact eleven_30 hp hp11
  · exact eleven_36 hp hp11
  · exact eleven_48 hp hp11
  · exact eleven_60 hp hp11
  · exact eleven_72 hp hp11
  · exact eleven_84 hp hp11
  · exact eleven_120 hp hp11
  · exact eleven_180 hp hp11
  · exact eleven_240 hp hp11
  · exact eleven_360 hp hp11
  · exact eleven_720 hp hp11
  · exact eleven_840 hp hp11
  · exact eleven_2520 hp hp11
  · exact eleven_5040 hp hp11

/-- For an exception `r` and `p ∈ {2, 3, 5, 7}` with `p r > 5040`, `G(p r) < e^γ`. -/
theorem G_mul_exception_lt_of_le_seven {r p : ℕ} (hx : r ∈ exceptions)
    (hp : p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7) (h : 5040 < p * r) :
    G (p * r) < exp eulerMascheroniConstant := by
  simp only [exceptions, Finset.mem_insert, Finset.mem_singleton] at hx
  have hE := exp_eulerMascheroniConstant_gt
  rcases hp with rfl | rfl | rfl | rfl <;>
  obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl := hx <;>
  first
  | omega
  | (norm_num; linarith [big_5880, big_7560, big_10080, big_12600, big_15120, big_17640, big_25200, big_35280])

/-- For an exception `r` and a prime `p` with `p r > 5040`, `G(p r) < e^γ`. -/
theorem G_mul_exception_lt {r p : ℕ} (hx : r ∈ exceptions) (hp : p.Prime) (h : 5040 < p * r) :
    G (p * r) < exp eulerMascheroniConstant := by
  rcases Nat.lt_or_ge p 11 with hp11 | hp11
  · refine G_mul_exception_lt_of_le_seven hx ?_ h
    interval_cases p <;> first
      | (left; rfl) | (right; left; rfl) | (right; right; left; rfl) | (right; right; right; rfl)
      | exact absurd hp (by norm_num)
  · exact G_mul_exception_lt_of_eleven_le hx hp hp11

/-- **Corollary 1** (Caveney–Nicolas–Sondow): if `RobinStatement` fails, some `N > 5040` (in
particular `N ≠ 4`) is extraordinary. -/
theorem exists_isExtraordinary_of_not_robinStatement (hR : ¬ RobinStatement) :
    ∃ N, 5040 < N ∧ IsExtraordinary N := by
  unfold RobinStatement at hR
  push Not at hR
  obtain ⟨n₁, h₁, hn₁⟩ := hR
  have hG₁ : exp eulerMascheroniConstant ≤ G n₁ :=
    not_lt.mp (fun hlt => hn₁ ((robinIneq_iff_G_lt (by omega)).mpr hlt))
  obtain ⟨N, hN, hmax, hmin⟩ := exists_least_max_G h₁ hG₁
  have hGN : exp eulerMascheroniConstant ≤ G N := hG₁.trans (hmax n₁ h₁)
  have hE := exp_eulerMascheroniConstant_gt
  refine ⟨N, hN, by omega, fun hp => ?_, fun p hp hpN => ?_, fun a ha => ?_⟩
  · linarith [G_prime_lt_one hp hN]
  · have hNr : N = p * (N / p) := (Nat.mul_div_cancel' hpN).symm
    have hp2 := hp.two_le
    have hr0 : 0 < N / p := Nat.div_pos (Nat.le_of_dvd (by omega) hpN) hp.pos
    rcases Nat.lt_or_ge 5040 (N / p) with hbig | hsmall
    · refine (hmin _ hbig ?_).le
      calc N / p < 2 * (N / p) := by omega
        _ ≤ p * (N / p) := Nat.mul_le_mul_right _ hp2
        _ = N := hNr.symm
    · rcases Nat.lt_or_ge (N / p) 3 with hr3 | hr3
      · rcases (show N / p = 1 ∨ N / p = 2 by omega) with h | h <;> rw [h]
        · rw [G_one]; linarith
        · linarith [G_two_neg]
      · by_cases hx : N / p ∈ exceptions
        · exfalso
          have := G_mul_exception_lt hx hp (by rw [← hNr]; exact hN)
          rw [← hNr] at this
          linarith
        · have := (robinIneq_iff_G_lt hr3).mp ((robinIneq_iff_of_le_5040 hsmall).mpr ⟨hr3, hx⟩)
          linarith
  · exact hmax _ (by nlinarith)

/-- **Caveney–Nicolas–Sondow, Theorem 5 relative to Robin's inequality**: `RobinStatement` holds iff
`4` is the only extraordinary number. -/
theorem robinStatement_iff_forall_isExtraordinary_iff :
    RobinStatement ↔ ∀ N : ℕ, IsExtraordinary N ↔ N = 4 := by
  constructor
  · intro h N
    constructor
    · exact eq_four_of_isExtraordinary h
    · rintro rfl
      exact isExtraordinary_four h
  · intro h
    by_contra hR
    obtain ⟨N, hN, hext⟩ := exists_isExtraordinary_of_not_robinStatement hR
    have := (h N).mp hext
    omega

end LeanClassics.Extraordinary
