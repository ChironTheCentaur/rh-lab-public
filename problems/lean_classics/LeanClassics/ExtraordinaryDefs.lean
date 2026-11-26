import LeanClassics.Robin

/-!
# Extraordinary numbers (Caveney–Nicolas–Sondow): definitions and certificate shapes

`σ(n) = ∑_{d ∣ n} d` is Mathlib's `ArithmeticFunction.sigma 1`, `γ` is Mathlib's
`Real.eulerMascheroniConstant`, and `log` is `Real.log` (so `log 0 = 0` and `x / 0 = 0`).

* `G n = σ(n) / (n log log n)`, Gronwall's function. As stated in Caveney–Nicolas–Sondow
  (arXiv:1110.5078v2, Integers 11 (2011) A33) it is defined for `n > 1`; here it is a total function
  with `G 0 = G 1 = 0` (the denominator is `0`), and `G 2 < 0` (`log log 2 < 0`).
* `IsExtraordinary N` (their Definition 1): `N` is composite and
  (i) `G(N) ≥ G(N/p)` for every prime factor `p` of `N`, and
  (ii) `G(N) ≥ G(aN)` for every positive integer `a`.
* `robinIneq_iff_G_lt`: for `n ≥ 3`, Robin's inequality `σ(n) < e^γ n log log n` is `G n < e^γ`.
* `G_lt_of`, `lt_G_of`: the two certificate shapes used for numerical values of `G`
  (a lower or an upper bound on `log log n`, then a rational check on `σ(n)`).
* `G_mul_prime_lt`: for `p ≥ 11` prime with `p ∤ r`, a lower bound `V ≤ log log (11 r)` and
  `12 σ(r) < 1.78095 · 11 r V` give `G(p r) < e^γ` (the monotonicity step of their Lemma 3).
* `log_smooth_eleven`: `log (11 · 2^a 3^b 5^c 7^d)`, and `log_eleven_gt`: `2.3978952 < log 11`.
-/

open Real Finset LeanClassics.EulerGammaBounds LeanClassics.Robin
open ArithmeticFunction (sigma isMultiplicative_sigma sigma_one_apply_prime_pow)

noncomputable section

namespace LeanClassics.Extraordinary

/-- Gronwall's function `G(n) = σ(n) / (n log log n)` (total: `0` where the denominator is `0`). -/
def G (n : ℕ) : ℝ := (sigma 1 n : ℝ) / (n * log (log n))

/-- An extraordinary number (Caveney–Nicolas–Sondow, Definition 1): `N` is composite,
(i) `G(N/p) ≤ G(N)` for every prime `p ∣ N`, and (ii) `G(aN) ≤ G(N)` for every `a ≥ 1`. -/
def IsExtraordinary (N : ℕ) : Prop :=
  1 < N ∧ ¬ N.Prime ∧ (∀ p : ℕ, p.Prime → p ∣ N → G (N / p) ≤ G N) ∧
    ∀ a : ℕ, 0 < a → G (a * N) ≤ G N

lemma one_lt_log_of_three_le {n : ℕ} (hn : 3 ≤ n) : 1 < log n := by
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have := log_le_log (by norm_num) hn3
  linarith [log_three_gt_d9]

lemma loglog_pos {n : ℕ} (hn : 3 ≤ n) : 0 < log (log n) :=
  log_pos (one_lt_log_of_three_le hn)

lemma denom_pos {n : ℕ} (hn : 3 ≤ n) : 0 < (n : ℝ) * log (log n) := by
  have : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  exact mul_pos this (loglog_pos hn)

/-- For `n ≥ 3`, Robin's inequality at `n` says exactly `G n < e^γ`. -/
theorem robinIneq_iff_G_lt {n : ℕ} (hn : 3 ≤ n) :
    RobinIneq n ↔ G n < exp eulerMascheroniConstant := by
  unfold RobinIneq G
  rw [div_lt_iff₀ (denom_pos hn), mul_assoc]

lemma G_one : G 1 = 0 := by simp [G]

lemma G_two_neg : G 2 < 0 := by
  unfold G
  have h1 : log (2 : ℝ) < 1 := by linarith [log_two_lt_d9]
  have h0 : 0 < log (2 : ℝ) := log_pos (by norm_num)
  have hll : log (log (2 : ℝ)) < 0 := log_neg h0 h1
  have hs : (0 : ℝ) < (sigma 1 2 : ℕ) := by
    have : 0 < sigma 1 2 := by decide
    exact_mod_cast this
  push_cast
  exact div_neg_of_pos_of_neg hs (by nlinarith)

/-- Certificate shape: `L ≤ log n`, `V ≤ log L` (`L, V > 0`) and `σ(n) < c n V` give `G n < c`. -/
lemma G_lt_of {n : ℕ} {L V c : ℝ} (hn : 0 < n) (hL0 : 0 < L) (hL : L ≤ log n) (hV0 : 0 < V)
    (hV : V ≤ log L) (hσ : (sigma 1 n : ℝ) < c * n * V) : G n < c := by
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have hll : V ≤ log (log n) := hV.trans (log_le_log hL0 hL)
  have hden : 0 < (n : ℝ) * log (log n) := mul_pos hnr (hV0.trans_le hll)
  unfold G
  rw [div_lt_iff₀ hden]
  calc (sigma 1 n : ℝ) < c * n * V := hσ
    _ ≤ c * (n * log (log n)) := by
      rcases le_or_gt c 0 with hc | hc
      · have : (0 : ℝ) ≤ sigma 1 n := Nat.cast_nonneg _
        nlinarith
      · rw [mul_assoc]; gcongr

/-- Certificate shape: `log n ≤ U`, `log U ≤ V` and `c n V < σ(n)` give `c < G n` (`n ≥ 3`). -/
lemma lt_G_of {n : ℕ} {U V c : ℝ} (hn : 3 ≤ n) (hU : log n ≤ U) (hV : log U ≤ V)
    (hσ : c * n * V < sigma 1 n) : c < G n := by
  have hlog := one_lt_log_of_three_le hn
  have hll : log (log n) ≤ V := (log_le_log (by linarith) hU).trans hV
  have hden := denom_pos hn
  have hnr : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  unfold G
  rw [lt_div_iff₀ hden]
  rcases le_or_gt c 0 with hc | hc
  · have : 0 < sigma 1 n := ArithmeticFunction.sigma_pos 1 n (by omega)
    have : (0 : ℝ) < sigma 1 n := by exact_mod_cast this
    nlinarith
  · calc c * (n * log (log n)) ≤ c * n * V := by
          rw [mul_assoc]; gcongr
      _ < sigma 1 n := hσ

/-- A prime dividing a `7`-smooth number is at most `7`. -/
lemma le_seven_of_dvd_smooth {p : ℕ} (hp : p.Prime) (a b c d : ℕ)
    (h : p ∣ 2 ^ a * 3 ^ b * 5 ^ c * 7 ^ d) : p ≤ 7 := by
  have hpp := hp.prime
  rcases hpp.dvd_or_dvd h with h | h
  · rcases hpp.dvd_or_dvd h with h | h
    · rcases hpp.dvd_or_dvd h with h | h
      · exact (Nat.le_of_dvd (by norm_num) (hp.dvd_of_dvd_pow h)).trans (by norm_num)
      · exact (Nat.le_of_dvd (by norm_num) (hp.dvd_of_dvd_pow h)).trans (by norm_num)
    · exact (Nat.le_of_dvd (by norm_num) (hp.dvd_of_dvd_pow h)).trans (by norm_num)
  · exact Nat.le_of_dvd (by norm_num) (hp.dvd_of_dvd_pow h)

lemma sigma_prime {p : ℕ} (hp : p.Prime) : sigma 1 p = p + 1 := by
  have h := sigma_one_apply_prime_pow (i := 1) hp
  rw [pow_one] at h
  rw [h]
  simp [Finset.sum_range_succ]
  ring

/-- **The monotonicity step of Lemma 3**: for a prime `p ≥ 11` not dividing `r`, a lower bound
`V ≤ log log (11 r)` with `12 σ(r) < 1.78095 · 11 r V` gives `G(p r) < e^γ`. -/
theorem G_mul_prime_lt {r p : ℕ} (hr : 0 < r) (hp : p.Prime) (h11 : 11 ≤ p) (hpr : ¬ p ∣ r)
    {L V : ℝ} (hL0 : 0 < L) (hL : L ≤ log ((11 * r : ℕ) : ℝ)) (hV0 : 0 < V) (hV : V ≤ log L)
    (hσ : 12 * (sigma 1 r : ℝ) < 1.78095 * 11 * r * V) :
    G (p * r) < exp eulerMascheroniConstant := by
  have hcop : Nat.Coprime p r := (Nat.Prime.coprime_iff_not_dvd hp).mpr hpr
  have hs : sigma 1 (p * r) = (p + 1) * sigma 1 r := by
    rw [isMultiplicative_sigma.map_mul_of_coprime hcop, sigma_prime hp]
  have hpr0 : (0 : ℝ) < r := by exact_mod_cast hr
  have hp11 : (11 : ℝ) ≤ p := by exact_mod_cast h11
  have h11r : ((11 * r : ℕ) : ℝ) ≤ ((p * r : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_le_mul_right r h11
  have hlog : L ≤ log ((p * r : ℕ) : ℝ) :=
    hL.trans (log_le_log (by positivity) h11r)
  have hll : V ≤ log (log ((p * r : ℕ) : ℝ)) := hV.trans (log_le_log hL0 hlog)
  have hE := exp_eulerMascheroniConstant_gt
  have hσr : (0 : ℝ) ≤ sigma 1 r := Nat.cast_nonneg _
  have hden : 0 < ((p * r : ℕ) : ℝ) * log (log ((p * r : ℕ) : ℝ)) := by
    have : (0 : ℝ) < ((p * r : ℕ) : ℝ) := by push_cast; positivity
    exact mul_pos this (hV0.trans_le hll)
  unfold G
  rw [div_lt_iff₀ hden, hs]
  push_cast
  -- `(p + 1) σ(r) · 11 ≤ 12 p σ(r) < 1.78095 · 11 p r V ≤ 11 e^γ p r log log (p r)`
  have h1 : ((p : ℝ) + 1) * sigma 1 r * 11 ≤ 12 * p * sigma 1 r := by nlinarith
  have h2 : 12 * (p : ℝ) * sigma 1 r < 1.78095 * 11 * p * r * V := by
    have hp0 : (0 : ℝ) < p := by linarith
    nlinarith
  have h3 : 1.78095 * 11 * (p : ℝ) * r * V ≤
      exp eulerMascheroniConstant * 11 * (p * r * log (log ((p : ℝ) * r))) := by
    have hll' : V ≤ log (log ((p : ℝ) * r)) := by exact_mod_cast hll
    have hpr : (0 : ℝ) ≤ p * r := by positivity
    have : 1.78095 * V ≤ exp eulerMascheroniConstant * log (log ((p : ℝ) * r)) :=
      mul_le_mul hE.le hll' hV0.le (exp_pos _).le
    nlinarith
  nlinarith

lemma log_smooth_eleven (a b c d : ℕ) :
    log ((11 * (2 ^ a * 3 ^ b * 5 ^ c * 7 ^ d) : ℕ) : ℝ) =
      log 11 + (a * log 2 + b * log 3 + c * log 5 + d * log 7) := by
  rw [← log_smooth a b c d]
  push_cast
  rw [log_mul (by norm_num) (by positivity)]

theorem log_eleven_gt : (2.3978952 : ℝ) < log 11 := by
  have h := log_add_series_le_log (c := 10) (L := 11) (by norm_num) (by norm_num) 6
  have h10 : log (10 : ℝ) = log 2 + log 5 := by
    rw [show (10 : ℝ) = 2 * 5 by norm_num, log_mul (by norm_num) (by norm_num)]
  rw [h10] at h
  norm_num [Finset.sum_range_succ] at h
  linarith [log_two_gt_d9, log_five_gt_d9]

end LeanClassics.Extraordinary
