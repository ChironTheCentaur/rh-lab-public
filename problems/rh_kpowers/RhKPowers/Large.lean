module

public import RhKPowers.PsiBound
public import RhKPowers.Certs.Soundness
public import Mathlib.NumberTheory.PrimeCounting

/-!
# RH implies a prime between `N ^ 2.9` and `(N + 1) ^ 2.9` for `N ≥ 9000000`

Same route as `GRHCorollaries/PrimeBetweenCubes.lean` of ryankalfus/rh-mills-cubes-lean, with the
exponent `k = 29/10` in place of `3`. Write `n = N`, `m = n + 1`, `B = n ^ (9/20)`, `x = n ^ k`,
`y = m ^ k - 2`. Then

* `y - x ≥ k n B² - 2` (Bernoulli: `(1 + 1/n) ^ k ≥ 1 + k/n`, and `n ^ k = n² B²`);
* `√x, √y ≤ c n B` and `log x, log y ≤ k L'` with `c = 1 + 10⁻⁶`, `L' = log n + 10⁻⁶`;
* `k B ≥ c ((7/4) k² L'² + 2 k L') + 1` for `n ≥ 9000000` (`key_ineq`; `n = 9000000 r²⁰`).

With the explicit bound `|ψ t - t| ≤ (7/8) √t log² t` (`RhKPowers.abs_psi_sub_self_le_of_RH`) and
Mathlib's `0 ≤ ψ - θ ≤ 2 √t log t` this gives `θ y > θ x`, so a prime `p` has `x < p ≤ y`.
This is the only place where RH is used.
-/

@[expose] public section

namespace RhKPowers

open Real Chebyshev

/-- `log 9000000 ≤ 16.02`. -/
private lemma log_nine_million_le : Real.log 9000000 ≤ 16.02 := by
  rw [Real.log_le_iff_le_exp (by norm_num)]
  have h1 : (2.7182818283 : ℝ) ^ 16 ≤ Real.exp 1 ^ 16 :=
    pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le 16
  have h2 : Real.exp 1 ^ 16 = Real.exp 16 := by
    rw [← Real.exp_nat_mul]; norm_num
  have h3 : (0.02 : ℝ) + 1 ≤ Real.exp 0.02 := Real.add_one_le_exp _
  have h4 : Real.exp 16.02 = Real.exp 16 * Real.exp 0.02 := by
    rw [← Real.exp_add]; norm_num
  have h5 : (9000000 : ℝ) ≤ (2.7182818283 : ℝ) ^ 16 * 1.02 := by norm_num
  have h6 : 0 ≤ Real.exp 16 := (Real.exp_pos _).le
  nlinarith

/-- `(1 + v) ^ 9 ≥ 1 + 9 v + 36 v²` for `v ≥ 0`. -/
private lemma pow_nine_ge {v : ℝ} (hv : 0 ≤ v) : 1 + 9 * v + 36 * v ^ 2 ≤ (1 + v) ^ 9 := by
  have h : (1 + v) ^ 9 - (1 + 9 * v + 36 * v ^ 2) =
      v ^ 3 * (84 + 126 * v + 126 * v ^ 2 + 84 * v ^ 3 + 36 * v ^ 4 + 9 * v ^ 5 + v ^ 6) := by ring
  have : 0 ≤ v ^ 3 * (84 + 126 * v + 126 * v ^ 2 + 84 * v ^ 3 + 36 * v ^ 4 + 9 * v ^ 5 + v ^ 6) := by
    positivity
  linarith

/-- **The analytic inequality.** For `n ≥ 9000000`, with `B = n ^ (9/20)` and
`L' = log n + 10⁻⁶`: `k B ≥ c ((7/4) k² L'² + 2 k L') + 1`, `k = 29/10`, `c = 1 + 10⁻⁶`. -/
lemma key_ineq {n : ℝ} (hn : 9000000 ≤ n) :
    (1 + 1 / 1000000) * (7 / 4 * (29 / 10) ^ 2 * (Real.log n + 1 / 1000000) ^ 2 +
      2 * (29 / 10) * (Real.log n + 1 / 1000000)) + 1 ≤ 29 / 10 * n ^ (9 / 20 : ℝ) := by
  have hn0 : 0 < n := by linarith
  set q : ℝ := n / 9000000 with hq
  have hq1 : 1 ≤ q := by rw [hq, le_div_iff₀ (by norm_num)]; linarith
  set r : ℝ := q ^ (1 / 20 : ℝ) with hr
  have hr0 : 0 ≤ r := Real.rpow_nonneg (by linarith) _
  have hr1 : 1 ≤ r := Real.one_le_rpow hq1 (by norm_num)
  have hr20 : r ^ 20 = q := by
    rw [hr, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
  have hnr : n = 9000000 * r ^ 20 := by rw [hr20, hq]; field_simp
  -- `B = 9000000 ^ (9/20) * r ^ 9`
  have hB : n ^ (9 / 20 : ℝ) = (9000000 : ℝ) ^ (9 / 20 : ℝ) * r ^ 9 := by
    rw [hnr, Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_natCast r 20,
      ← Real.rpow_mul hr0]
    norm_num
  have hC : (1347 : ℝ) ≤ (9000000 : ℝ) ^ (9 / 20 : ℝ) := by
    set a : ℝ := (9000000 : ℝ) ^ (9 / 20 : ℝ) with ha
    have ha0 : 0 ≤ a := Real.rpow_nonneg (by norm_num) _
    have ha20 : a ^ 20 = (9000000 : ℝ) ^ 9 := by
      rw [ha, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    by_contra hlt
    push Not at hlt
    have := pow_lt_pow_left₀ hlt ha0 (by norm_num : (20 : ℕ) ≠ 0)
    rw [ha20] at this
    norm_num at this
  -- `log n ≤ 16.02 + 20 (r - 1)`
  set v : ℝ := r - 1 with hv
  have hv0 : 0 ≤ v := by linarith
  have hlogn : Real.log n ≤ 16.02 + 20 * v := by
    have hrpos : 0 < r := by linarith
    rw [hnr, Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    have := Real.log_le_sub_one_of_pos hrpos
    have := log_nine_million_le
    push_cast
    linarith
  have hlog0 : 0 ≤ Real.log n := Real.log_nonneg (by linarith)
  have hr9 : 1 + 9 * v + 36 * v ^ 2 ≤ r ^ 9 := by
    have := pow_nine_ge hv0
    rwa [show 1 + v = r by rw [hv]; ring] at this
  have hBlow : 1347 * (1 + 9 * v + 36 * v ^ 2) ≤ n ^ (9 / 20 : ℝ) := by
    rw [hB]
    exact mul_le_mul hC hr9 (by positivity) (by positivity)
  set L : ℝ := Real.log n + 1 / 1000000 with hL
  have hL0 : 0 ≤ L := by rw [hL]; linarith
  have hLu : L ≤ 16.020001 + 20 * v := by rw [hL]; linarith
  have hL2 : L ^ 2 ≤ (16.020001 + 20 * v) ^ 2 := pow_le_pow_left₀ hL0 hLu 2
  nlinarith [hv0, sq_nonneg v]

/-- Under RH, `θ` strictly increases from `N ^ 2.9` to `(N + 1) ^ 2.9 - 2` once `N ≥ 9000000`. -/
theorem theta_gap_pos (hRH : RiemannHypothesis) {N : ℕ} (hN : 9000000 ≤ N) :
    θ ((N : ℝ) ^ (29 / 10 : ℝ)) < θ (((N : ℝ) + 1) ^ (29 / 10 : ℝ) - 2) := by
  set n : ℝ := (N : ℝ) with hn_def
  have hn : (9000000 : ℝ) ≤ n := by rw [hn_def]; exact_mod_cast hN
  have hn0 : 0 < n := by linarith
  set k : ℝ := 29 / 10 with hk
  set B : ℝ := n ^ (9 / 20 : ℝ) with hB_def
  have hB0 : 0 ≤ B := Real.rpow_nonneg hn0.le _
  have hB1 : 1 ≤ B := Real.one_le_rpow (by linarith) (by norm_num)
  set x : ℝ := n ^ k with hx_def
  set m : ℝ := n + 1 with hm_def
  set y : ℝ := m ^ k - 2 with hy_def
  -- `n ^ k = n² B²`
  have hxB : x = n ^ 2 * B ^ 2 := by
    rw [hx_def, hB_def, ← Real.rpow_natCast n 2, ← Real.rpow_natCast (n ^ (9 / 20 : ℝ)) 2,
      ← Real.rpow_mul hn0.le, ← Real.rpow_add hn0]
    norm_num
  have hx1 : (5000 : ℝ) ≤ x := by
    rw [hxB]
    have : (9000000 : ℝ) ^ 2 ≤ n ^ 2 := pow_le_pow_left₀ (by norm_num) hn 2
    nlinarith
  -- Bernoulli: `m ^ k ≥ x + k n B²`
  have hmk : m ^ k = x * (1 + 1 / n) ^ k := by
    rw [hx_def, ← Real.mul_rpow hn0.le (by positivity)]
    congr 1
    rw [hm_def]; field_simp
  have hbern : 1 + k * (1 / n) ≤ (1 + 1 / n) ^ k :=
    one_add_mul_self_le_rpow_one_add (by have : 0 < 1 / n := (by positivity); linarith)
      (by rw [hk]; norm_num)
  have hlow : x + k * n * B ^ 2 ≤ m ^ k := by
    rw [hmk]
    have hx0 : 0 ≤ x := by linarith
    have := mul_le_mul_of_nonneg_left hbern hx0
    have hxe : x * (1 + k * (1 / n)) = x + k * n * B ^ 2 := by
      rw [hxB]; field_simp
    linarith
  -- upper: `m ^ k ≤ c x`, `c = 1 + 10⁻⁶`
  set c : ℝ := 1 + 1 / 1000000 with hc
  have hup : m ^ k ≤ c * x := by
    rw [hmk]
    have hb1 : (1 : ℝ) ≤ 1 + 1 / n := by have : 0 < 1 / n := (by positivity); linarith
    have h3 : (1 + 1 / n) ^ k ≤ (1 + 1 / n) ^ (3 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hb1 (by rw [hk]; norm_num)
    have h3' : (1 + 1 / n) ^ (3 : ℝ) = (1 + 1 / n) ^ (3 : ℕ) := by
      rw [← Real.rpow_natCast]; norm_num
    have he : 1 / n ≤ 1 / 9000000 := one_div_le_one_div_of_le (by norm_num) hn
    have he0 : 0 ≤ 1 / n := by positivity
    have h4 : (1 + 1 / n) ^ (3 : ℕ) ≤ c := by
      rw [hc]
      have : (1 + 1 / n) ^ 3 = 1 + 3 * (1 / n) + 3 * (1 / n) ^ 2 + (1 / n) ^ 3 := by ring
      rw [this]
      nlinarith [pow_le_pow_left₀ he0 he 2, pow_le_pow_left₀ he0 he 3]
    have hx0 : 0 ≤ x := by linarith
    nlinarith [mul_le_mul_of_nonneg_left (h3.trans (h3'.le.trans h4)) hx0]
  have hxy : x ≤ y := by
    rw [hy_def]
    have : (2 : ℝ) ≤ k * n * B ^ 2 := by
      have : (1 : ℝ) ≤ B ^ 2 := one_le_pow₀ hB1
      rw [hk]; nlinarith
    linarith
  have hy5000 : (5000 : ℝ) ≤ y := le_trans hx1 hxy
  have hx0 : 0 < x := by linarith
  have hy0 : 0 < y := by linarith
  -- square roots: `√y ≤ c n B`, `√x ≤ √y`
  have hcn : (0 : ℝ) ≤ c * n * B := by positivity
  have hsqrty : Real.sqrt y ≤ c * n * B := by
    rw [Real.sqrt_le_left hcn]
    have hyc : y ≤ c * x := by rw [hy_def]; linarith
    rw [hxB] at hyc
    have hc1 : (1 : ℝ) ≤ c := by rw [hc]; norm_num
    have : c * (n ^ 2 * B ^ 2) ≤ (c * n * B) ^ 2 := by
      have : (c * n * B) ^ 2 = c * (c * (n ^ 2 * B ^ 2)) := by ring
      rw [this]
      have h0 : 0 ≤ c * (n ^ 2 * B ^ 2) := by positivity
      nlinarith
    linarith
  have hsqrtxy : Real.sqrt x ≤ Real.sqrt y := Real.sqrt_le_sqrt hxy
  -- logs: `log x ≤ log y ≤ k L'`
  set L : ℝ := Real.log n + 1 / 1000000 with hL
  have hlogm : Real.log m ≤ L := by
    have hm : m = n * (1 + 1 / n) := by rw [hm_def]; field_simp
    rw [hm, Real.log_mul hn0.ne' (by positivity), hL]
    have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + 1 / n by positivity)
    have he : 1 / n ≤ 1 / 9000000 := one_div_le_one_div_of_le (by norm_num) hn
    linarith
  have hlogy : Real.log y ≤ k * L := by
    have hym : y ≤ m ^ k := by rw [hy_def]; linarith
    have h1 : Real.log y ≤ Real.log (m ^ k) := Real.log_le_log hy0 hym
    rw [Real.log_rpow (by rw [hm_def]; linarith)] at h1
    have : k * Real.log m ≤ k * L := mul_le_mul_of_nonneg_left hlogm (by rw [hk]; norm_num)
    linarith
  have hlogx0 : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  have hlogxy : Real.log x ≤ Real.log y := Real.log_le_log hx0 hxy
  have hlogy0 : 0 ≤ Real.log y := le_trans hlogx0 hlogxy
  have hkL0 : 0 ≤ k * L := le_trans hlogy0 hlogy
  -- the error terms
  have hT1 : Real.sqrt y * (Real.log y) ^ 2 ≤ c * n * B * (k * L) ^ 2 :=
    mul_le_mul hsqrty (pow_le_pow_left₀ hlogy0 hlogy 2) (by positivity) hcn
  have hT1' : Real.sqrt x * (Real.log x) ^ 2 ≤ Real.sqrt y * (Real.log y) ^ 2 :=
    mul_le_mul hsqrtxy (pow_le_pow_left₀ hlogx0 hlogxy 2) (by positivity) (Real.sqrt_nonneg _)
  have hT2 : Real.sqrt y * Real.log y ≤ c * n * B * (k * L) :=
    mul_le_mul hsqrty hlogy hlogy0 hcn
  have hψx := abs_psi_sub_self_le_of_RH hRH hx1
  have hψy := abs_psi_sub_self_le_of_RH hRH hy5000
  have hψx' : ψ x ≤ x + 7 / 8 * Real.sqrt x * (Real.log x) ^ 2 := by
    have := (abs_le.mp hψx).2; linarith
  have hψy' : y - 7 / 8 * Real.sqrt y * (Real.log y) ^ 2 ≤ ψ y := by
    have := (abs_le.mp hψy).1; linarith
  have hθx : θ x ≤ ψ x := theta_le_psi x
  have hθy : ψ y - θ y ≤ 2 * Real.sqrt y * Real.log y := psi_sub_theta_le (by linarith)
  -- the key inequality, multiplied by `n B`
  have hkey := key_ineq hn
  rw [← hB_def, ← hL] at hkey
  have hnB : 0 ≤ n * B := by positivity
  have hkey' : n * B * (c * (7 / 4 * k ^ 2 * L ^ 2 + 2 * k * L) + 1) ≤ n * B * (k * B) :=
    mul_le_mul_of_nonneg_left (by rw [hk, hc]; linarith only [hkey]) hnB
  have hnB2 : (2 : ℝ) < n * B := by
    have := mul_le_mul hn hB1 (by norm_num) hn0.le
    linarith
  have hy_x : x + k * n * B ^ 2 - 2 ≤ y := by rw [hy_def]; linarith
  have e1 : n * B * (c * (7 / 4 * k ^ 2 * L ^ 2 + 2 * k * L) + 1) =
      7 / 4 * (c * n * B * (k * L) ^ 2) + 2 * (c * n * B * (k * L)) + n * B := by ring
  have e2 : n * B * (k * B) = k * n * B ^ 2 := by ring
  have e3 : 7 / 8 * Real.sqrt x * (Real.log x) ^ 2 = 7 / 8 * (Real.sqrt x * (Real.log x) ^ 2) := by ring
  have e4 : 7 / 8 * Real.sqrt y * (Real.log y) ^ 2 = 7 / 8 * (Real.sqrt y * (Real.log y) ^ 2) := by ring
  have e5 : 2 * Real.sqrt y * Real.log y = 2 * (Real.sqrt y * Real.log y) := by ring
  rw [e3] at hψx'
  rw [e4] at hψy'
  rw [e5] at hθy
  rw [e1, e2] at hkey'
  set P := Real.sqrt y * (Real.log y) ^ 2 with hP
  set Q := Real.sqrt y * Real.log y with hQ
  clear_value P Q L c y m x B k n
  have hA : y - x - 7 / 4 * P - 2 * Q ≤ θ y - θ x := by
    linarith only [hψx', hψy', hθx, hθy, hT1']
  have hB2 : 7 / 4 * P + 2 * Q ≤ 7 / 4 * (c * n * B * (k * L) ^ 2) + 2 * (c * n * B * (k * L)) := by
    linarith only [hT1, hT2]
  linarith only [hA, hB2, hkey', hy_x, hnB2]

/-- If `θ x < θ y`, some prime `p` has `x < p ≤ y`. -/
theorem exists_prime_of_theta_lt {x y : ℝ} (h : θ x < θ y) :
    ∃ p : ℕ, p.Prime ∧ x < p ∧ (p : ℝ) ≤ y := by
  by_contra hno
  push Not at hno
  rw [theta_eq_theta_coe_floor x, theta_eq_theta_coe_floor y, theta_eq_sum_primesLE_log,
    theta_eq_sum_primesLE_log] at h
  have hsub : Nat.primesLE ⌊y⌋₊ ⊆ Nat.primesLE ⌊x⌋₊ := by
    intro p hp
    simp only [Nat.mem_primesLE] at hp ⊢
    refine ⟨?_, hp.2⟩
    by_contra hlt
    push Not at hlt
    have hpx : x < p := by
      have := Nat.lt_floor_add_one x
      have h2 : ((⌊x⌋₊ + 1 : ℕ) : ℝ) ≤ p := by exact_mod_cast hlt
      push_cast at h2
      linarith
    have hpy : (p : ℝ) ≤ y := by
      have hy0 : 0 ≤ y := by
        by_contra hy; push Not at hy
        have : ⌊y⌋₊ = 0 := Nat.floor_eq_zero.mpr (by linarith)
        have := hp.1; have := hp.2.two_le; omega
      exact (Nat.le_floor_iff hy0).mp hp.1
    exact (hno p hp.2 hpx).not_ge hpy
  have := Finset.sum_le_sum_of_subset_of_nonneg hsub
    (fun p hp _ => Real.log_nonneg (by
      exact Nat.one_le_cast.mpr (Nat.mem_primesLE.mp hp).2.one_lt.le))
  linarith

/-- **Under RH, a prime between `N ^ 2.9` and `(N + 1) ^ 2.9` for `N ≥ 9000000`.** -/
theorem exists_prime_of_RH_of_ge (hRH : RiemannHypothesis) {N : ℕ} (hN : 9000000 ≤ N) :
    Certs.PrimeBetween N := by
  obtain ⟨p, hp, hxp, hpy⟩ :=
    exists_prime_of_theta_lt (theta_gap_pos hRH hN)
  refine ⟨p, hp, ?_, ?_⟩
  · have h := pow_lt_pow_left₀ hxp (Real.rpow_nonneg (Nat.cast_nonneg _) _) (by norm_num : (10 : ℕ) ≠ 0)
    rw [← Real.rpow_natCast ((N : ℝ) ^ (29 / 10 : ℝ)), ← Real.rpow_mul (Nat.cast_nonneg _)] at h
    norm_num at h
    exact_mod_cast h
  · have hlt : (p : ℝ) < ((N : ℝ) + 1) ^ (29 / 10 : ℝ) := by linarith
    have h := pow_lt_pow_left₀ hlt (Nat.cast_nonneg _) (by norm_num : (10 : ℕ) ≠ 0)
    rw [← Real.rpow_natCast (((N : ℝ) + 1) ^ (29 / 10 : ℝ)), ← Real.rpow_mul (by positivity)] at h
    norm_num at h
    exact_mod_cast h

end RhKPowers
