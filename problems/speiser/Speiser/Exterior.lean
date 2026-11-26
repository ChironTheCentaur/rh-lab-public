/-
`Re L` at points to the right of the strip, from the Dirichlet series of `-ζ'/ζ`.

For `s = k + i τ` with `k ≥ 3` a natural number, `L = ζ'/ζ + G` (`SpeiserLean.logDeriv_riemannZeta_eq`)
and `ζ'/ζ(s) = -Σ Λ(n) n^{-s}` (Mathlib), so

  Re L(s) ≤ -Σ_{n ≤ N} Λ(n) n^{-k} cos(τ log n) + Σ_{m > N} log m / m^k + Aval k τ + ε(k),

and the tail is at most `T(a)/a^{k-3}`, `a = N + 1 ≥ 3`, with
`T(a) = (log a - 1)/(2 (a-1)²) + 1/(a (a-1))` (from `log m ≤ log a - 1 + m/a` and telescoping).
-/
import Mathlib
import Speiser.Sums
import Speiser.GBounds

open Complex ComplexConjugate ArithmeticFunction

namespace Speiser

/-- `L = ζ'/ζ + G` to the right of `1`. -/
theorem L_eq_of_one_lt_re {s : ℂ} (hs : 1 < s.re) :
    L s = deriv riemannZeta s / riemannZeta s + Gf s := by
  have h1 : s ≠ 1 := by rintro rfl; simp at hs
  have := SpeiserLean.logDeriv_riemannZeta_eq (by linarith) h1 (riemannZeta_ne_zero_of_one_lt_re hs)
  rw [L, Gf, this]; ring

/-- Real part of an L-series term of `Λ`. -/
theorem re_term_vonMangoldt (k : ℕ) (τ : ℝ) (n : ℕ) :
    (LSeries.term (fun n => (Λ n : ℂ)) ((k : ℂ) + τ * I) n).re =
      Λ n * (1 / (n : ℝ) ^ k) * Real.cos (τ * Real.log n) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  rw [LSeries.term_of_ne_zero hn]
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  rw [Complex.cpow_def_of_ne_zero hn0, div_eq_mul_inv, ← Complex.exp_neg,
    ← Complex.ofReal_natCast n, ← Complex.ofReal_log hnpos.le]
  have hexp : Complex.exp (-(((Real.log n : ℝ) : ℂ) * ((k : ℂ) + τ * I))) =
      (Real.exp (-(k * Real.log n)) : ℂ) *
        (Real.cos (τ * Real.log n) - Real.sin (τ * Real.log n) * I) := by
    rw [show -(((Real.log n : ℝ) : ℂ) * ((k : ℂ) + τ * I)) =
        ((-(k * Real.log n) : ℝ) : ℂ) + ((-(τ * Real.log n) : ℝ) : ℂ) * I by push_cast; ring,
      Complex.exp_add, Complex.exp_mul_I, ← Complex.ofReal_exp, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin]
    simp [Real.cos_neg, Real.sin_neg]
    ring
  rw [hexp]
  have hpow : Real.exp (-(k * Real.log n)) = 1 / (n : ℝ) ^ k := by
    rw [Real.exp_neg, ← Real.log_pow, Real.exp_log (by positivity), one_div]
  rw [hpow]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re, Complex.sub_im,
    Complex.I_re, Complex.I_im, Complex.mul_im]
  ring

/-- Norm of an L-series term of `Λ`, bounded by `log n / n^k`. -/
theorem norm_term_vonMangoldt_le (k : ℕ) (τ : ℝ) (n : ℕ) :
    ‖LSeries.term (fun n => (Λ n : ℂ)) ((k : ℂ) + τ * I) n‖ ≤ Real.log n / (n : ℝ) ^ k := by
  rw [LSeries.norm_term_eq]
  split_ifs with hn
  · subst hn; simp
  · have hre : ((k : ℂ) + τ * I).re = k := by simp
    rw [hre, Complex.norm_real, Real.norm_of_nonneg vonMangoldt_nonneg, Real.rpow_natCast]
    gcongr
    exact vonMangoldt_le_log

/-- `Re (ζ'/ζ)(k + iτ) ≤ -Σ_{n ≤ N} Λ(n) n^{-k} cos(τ log n) + Σ_{m > N} log m/m^k`. -/
theorem re_logDeriv_zeta_le (k : ℕ) (hk : 3 ≤ k) (τ : ℝ) (N : ℕ) :
    (deriv riemannZeta ((k : ℂ) + τ * I) / riemannZeta ((k : ℂ) + τ * I)).re ≤
      -(∑ n ∈ Finset.range (N + 1), Λ n * (1 / (n : ℝ) ^ k) * Real.cos (τ * Real.log n)) +
        ∑' m : ℕ, Real.log (m + (N + 1) : ℕ) / ((m + (N + 1) : ℕ) : ℝ) ^ k := by
  set s : ℂ := (k : ℂ) + τ * I with hs
  have hre : 1 < s.re := by
    simp [hs]; exact_mod_cast (by omega : 1 < k)
  have hL := ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hre
  have hsum : Summable (LSeries.term (fun n => (Λ n : ℂ)) s) :=
    ArithmeticFunction.LSeriesSummable_vonMangoldt hre
  have heq : deriv riemannZeta s / riemannZeta s = -LSeries (fun n => (Λ n : ℂ)) s := by
    rw [neg_div] at hL; rw [hL]; ring
  rw [heq, Complex.neg_re, LSeries, Complex.re_tsum hsum]
  have hsumre : Summable (fun n => (LSeries.term (fun n => (Λ n : ℂ)) s n).re) :=
    (Complex.reCLM.summable hsum)
  rw [← hsumre.sum_add_tsum_nat_add (N + 1)]
  have e1 : ∑ i ∈ Finset.range (N + 1), (LSeries.term (fun n => (Λ n : ℂ)) s i).re =
      ∑ n ∈ Finset.range (N + 1), Λ n * (1 / (n : ℝ) ^ k) * Real.cos (τ * Real.log n) :=
    Finset.sum_congr rfl (fun n _ => re_term_vonMangoldt k τ n)
  have e2 : ∑' m : ℕ, (LSeries.term (fun n => (Λ n : ℂ)) s (m + (N + 1))).re =
      ∑' m : ℕ, Λ (m + (N + 1)) * (1 / ((m + (N + 1) : ℕ) : ℝ) ^ k) *
        Real.cos (τ * Real.log ((m + (N + 1) : ℕ) : ℝ)) :=
    tsum_congr (fun m => re_term_vonMangoldt k τ (m + (N + 1)))
  rw [e1, e2]
  -- the tail
  have hb : ∀ m : ℕ, -(Λ (m + (N + 1)) * (1 / ((m + (N + 1) : ℕ) : ℝ) ^ k) *
      Real.cos (τ * Real.log ((m + (N + 1) : ℕ) : ℝ))) ≤
      Real.log (m + (N + 1) : ℕ) / ((m + (N + 1) : ℕ) : ℝ) ^ k := by
    intro m
    have h1 := norm_term_vonMangoldt_le k τ (m + (N + 1))
    have h2 := Complex.abs_re_le_norm (LSeries.term (fun n => (Λ n : ℂ)) ((k : ℂ) + τ * I)
      (m + (N + 1)))
    rw [re_term_vonMangoldt] at h2
    have := neg_le_of_abs_le (le_trans h2 h1)
    linarith
  have hsum_tail : Summable (fun m : ℕ =>
      Λ (m + (N + 1)) * (1 / ((m + (N + 1) : ℕ) : ℝ) ^ k) *
        Real.cos (τ * Real.log ((m + (N + 1) : ℕ) : ℝ))) := by
    exact ((summable_nat_add_iff (N + 1)).mpr hsumre).congr
      (fun m => re_term_vonMangoldt k τ (m + (N + 1)))
  have hsum_dom : Summable (fun m : ℕ =>
      Real.log (m + (N + 1) : ℕ) / ((m + (N + 1) : ℕ) : ℝ) ^ k) := by
    refine Summable.of_nonneg_of_le (fun m => ?_) (fun m => le_refl _) ?_
    · positivity
    · -- `log m / m^k ≤ 1/m^(k-1) ≤ 1/m^2`
      refine Summable.of_nonneg_of_le (fun m => by positivity) (fun m => ?_)
        ((summable_nat_add_iff (N + 1)).mpr (Real.summable_one_div_nat_pow.mpr
          (show 1 < 2 by norm_num)))
      have hm : (1 : ℝ) ≤ ((m + (N + 1) : ℕ) : ℝ) := by
        exact_mod_cast (by omega : 1 ≤ m + (N + 1))
      have hlog : Real.log ((m + (N + 1) : ℕ) : ℝ) ≤ ((m + (N + 1) : ℕ) : ℝ) := by
        have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < ((m + (N + 1) : ℕ) : ℝ))
        linarith
      have hpow : ((m + (N + 1) : ℕ) : ℝ) ^ 3 ≤ ((m + (N + 1) : ℕ) : ℝ) ^ k :=
        pow_le_pow_right₀ hm (by omega)
      have hpos : (0 : ℝ) < ((m + (N + 1) : ℕ) : ℝ) := by linarith
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      push_cast at hlog hpow hpos ⊢
      nlinarith [Real.log_nonneg hm]
  have htail := hsum_tail.neg.tsum_le_tsum hb hsum_dom
  rw [tsum_neg] at htail
  have : -(∑ n ∈ Finset.range (N + 1), Λ n * (1 / (n : ℝ) ^ k) * Real.cos (τ * Real.log n) +
      ∑' m : ℕ, Λ (m + (N + 1)) * (1 / ((m + (N + 1) : ℕ) : ℝ) ^ k) *
        Real.cos (τ * Real.log ((m + (N + 1) : ℕ) : ℝ))) =
      -(∑ n ∈ Finset.range (N + 1), Λ n * (1 / (n : ℝ) ^ k) * Real.cos (τ * Real.log n)) +
      -(∑' m : ℕ, Λ (m + (N + 1)) * (1 / ((m + (N + 1) : ℕ) : ℝ) ^ k) *
        Real.cos (τ * Real.log ((m + (N + 1) : ℕ) : ℝ))) := by ring
  push_cast at this htail ⊢
  linarith

/-! ### The tail `Σ_{m ≥ a} log m / m^k` -/

/-- `T(a) = (log a - 1)/(2 (a-1)²) + 1/(a (a-1))`. -/
noncomputable def tailT (a : ℝ) : ℝ := (Real.log a - 1) / (2 * (a - 1) ^ 2) + 1 / (a * (a - 1))

theorem one_lt_log_three : 1 < Real.log 3 := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  have := Real.exp_one_lt_d9
  linarith

theorem tail_le (k : ℕ) (hk : 3 ≤ k) (a : ℕ) (ha : 3 ≤ a) :
    ∑' m : ℕ, Real.log (m + a : ℕ) / ((m + a : ℕ) : ℝ) ^ k ≤ tailT a / (a : ℝ) ^ (k - 3) := by
  have ha' : (3 : ℝ) ≤ a := by exact_mod_cast ha
  have hla : 1 ≤ Real.log a :=
    le_trans one_lt_log_three.le (Real.log_le_log (by norm_num) ha')
  set c := Real.log a - 1 with hc
  have hc0 : 0 ≤ c := by linarith
  have hak : (0 : ℝ) < (a : ℝ) ^ (k - 3) := by positivity
  -- termwise bound by a telescoping majorant
  have hterm : ∀ j : ℕ, Real.log (j + a : ℕ) / ((j + a : ℕ) : ℝ) ^ k ≤
      (c / 2 * (1 / ((j : ℝ) + a - 1) ^ 2 - 1 / ((j : ℝ) + 1 + a - 1) ^ 2) +
        1 / a * (1 / ((j : ℝ) + a - 1) - 1 / ((j : ℝ) + 1 + a - 1))) / (a : ℝ) ^ (k - 3) := by
    intro j
    push_cast
    set m : ℝ := (j : ℝ) + a with hm
    have hm3 : 3 ≤ m := by
      have : (0 : ℝ) ≤ j := by positivity
      rw [hm]; linarith
    have hma : (a : ℝ) ≤ m := by
      rw [hm]; linarith [show (0 : ℝ) ≤ j by positivity]
    -- log m ≤ c + m/a
    have hlog : Real.log m ≤ c + m / a := by
      have h1 := Real.log_le_sub_one_of_pos (show 0 < m / a by positivity)
      rw [Real.log_div (by positivity) (by positivity)] at h1
      rw [hc]; linarith
    -- m^k ≥ m^3 a^(k-3)
    have hpow : m ^ 3 * (a : ℝ) ^ (k - 3) ≤ m ^ k := by
      have : m ^ k = m ^ 3 * m ^ (k - 3) := by rw [← pow_add]; congr 1; omega
      rw [this]
      gcongr
    have hm0 : 0 < m := by linarith
    have e1 : (j : ℝ) + 1 + a - 1 = m := by rw [hm]; ring
    have e2 : (j : ℝ) + a - 1 = m - 1 := by rw [hm]
    rw [e1, e2]
    have hlogm0 : 0 ≤ Real.log m := Real.log_nonneg (by linarith)
    calc Real.log m / m ^ k ≤ Real.log m / (m ^ 3 * (a : ℝ) ^ (k - 3)) :=
          div_le_div_of_nonneg_left hlogm0 (by positivity) hpow
      _ ≤ (c / m ^ 3 + 1 / (a * m ^ 2)) / (a : ℝ) ^ (k - 3) := by
          rw [div_le_div_iff₀ (by positivity) hak]
          have : Real.log m ≤ (c / m ^ 3 + 1 / (a * m ^ 2)) * m ^ 3 := by
            have e : (c / m ^ 3 + 1 / (a * m ^ 2)) * m ^ 3 = c + m / a := by
              field_simp
            rw [e]; exact hlog
          nlinarith
      _ ≤ _ := by
          apply div_le_div_of_nonneg_right _ hak.le
          have h1 : c / m ^ 3 ≤ c / 2 * (1 / (m - 1) ^ 2 - 1 / m ^ 2) := by
            have : 1 / m ^ 3 ≤ 1 / 2 * (1 / (m - 1) ^ 2 - 1 / m ^ 2) := by
              have hm1 : 0 < m - 1 := by linarith
              rw [show 1 / 2 * (1 / (m - 1) ^ 2 - 1 / m ^ 2) = (2 * m - 1) / (2 * (m - 1) ^ 2 * m ^ 2)
                by field_simp; ring]
              rw [div_le_div_iff₀ (by positivity) (by positivity)]
              nlinarith
            calc c / m ^ 3 = c * (1 / m ^ 3) := by ring
              _ ≤ c * (1 / 2 * (1 / (m - 1) ^ 2 - 1 / m ^ 2)) := mul_le_mul_of_nonneg_left this hc0
              _ = _ := by ring
          have h2 : 1 / (a * m ^ 2) ≤ 1 / a * (1 / (m - 1) - 1 / m) := by
            have hm1 : 0 < m - 1 := by linarith
            rw [show 1 / a * (1 / (m - 1) - 1 / m) = 1 / (a * ((m - 1) * m)) by field_simp; ring]
            apply one_div_le_one_div_of_le (by positivity)
            have : (m - 1) * m ≤ m ^ 2 := by nlinarith
            exact mul_le_mul_of_nonneg_left this (by positivity)
          linarith
  -- partial sums telescope
  apply Real.tsum_le_of_sum_range_le (fun j => by positivity)
  intro n
  refine le_trans (Finset.sum_le_sum (fun j _ => hterm j)) ?_
  rw [← Finset.sum_div]
  apply div_le_div_of_nonneg_right _ hak.le
  have ht2 := Finset.sum_range_sub' (fun j : ℕ => 1 / ((j : ℝ) + a - 1) ^ 2) n
  have ht1 := Finset.sum_range_sub' (fun j : ℕ => 1 / ((j : ℝ) + a - 1)) n
  simp only [Nat.cast_add, Nat.cast_one] at ht1 ht2
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ht1, ht2, tailT]
  have hn0 : (0 : ℝ) ≤ n := by positivity
  have hp1 : 0 ≤ 1 / ((n : ℝ) + a - 1) := by apply div_nonneg zero_le_one; linarith
  have hp2 : 0 ≤ 1 / ((n : ℝ) + a - 1) ^ 2 := by positivity
  have e0 : ((0 : ℕ) : ℝ) + a - 1 = (a : ℝ) - 1 := by simp
  simp only [Nat.cast_zero, zero_add] at *
  have hA : 0 ≤ c / 2 := by linarith
  have : c / 2 * (1 / ((a : ℝ) - 1) ^ 2 - 1 / ((n : ℝ) + a - 1) ^ 2) +
      1 / a * (1 / ((a : ℝ) - 1) - 1 / ((n : ℝ) + a - 1)) ≤
      c / (2 * ((a : ℝ) - 1) ^ 2) + 1 / (a * ((a : ℝ) - 1)) := by
    have h1 : c / 2 * (1 / ((a : ℝ) - 1) ^ 2 - 1 / ((n : ℝ) + a - 1) ^ 2) ≤
        c / 2 * (1 / ((a : ℝ) - 1) ^ 2) := by
      apply mul_le_mul_of_nonneg_left _ hA; linarith
    have h2 : 1 / (a : ℝ) * (1 / ((a : ℝ) - 1) - 1 / ((n : ℝ) + a - 1)) ≤
        1 / (a : ℝ) * (1 / ((a : ℝ) - 1)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity); linarith
    have ha1 : (a : ℝ) - 1 ≠ 0 := by linarith
    have e3 : c / 2 * (1 / ((a : ℝ) - 1) ^ 2) = c / (2 * ((a : ℝ) - 1) ^ 2) := by
      field_simp
    have e4 : 1 / (a : ℝ) * (1 / ((a : ℝ) - 1)) = 1 / (a * ((a : ℝ) - 1)) := by
      field_simp
    linarith
  convert this using 2

/-! ### `Λ` on `n ≤ 30` -/

theorem sum_range_31_vonMangoldt (f : ℕ → ℝ) :
    ∑ n ∈ Finset.range 31, Λ n * f n =
      Real.log 2 * (f 2 + f 4 + f 8 + f 16) + Real.log 3 * (f 3 + f 9 + f 27) +
        Real.log 5 * (f 5 + f 25) + Real.log 7 * f 7 + Real.log 11 * f 11 + Real.log 13 * f 13 +
        Real.log 17 * f 17 + Real.log 19 * f 19 + Real.log 23 * f 23 + Real.log 29 * f 29 := by
  have hp : ∀ p : ℕ, p.Prime → Λ p = Real.log p := fun p hp => vonMangoldt_apply_prime hp
  have hpp : ∀ p j : ℕ, p.Prime → j ≠ 0 → Λ (p ^ j) = Real.log p := fun p j hp hj => by
    rw [vonMangoldt_apply_pow hj, vonMangoldt_apply_prime hp]
  have z : ∀ n : ℕ, ¬IsPrimePow n → Λ n = 0 := fun n h => vonMangoldt_eq_zero_iff.mpr h
  have hq : ∀ n p j : ℕ, n = p ^ j → (hp : p.Prime := by norm_num) → (hj : j ≠ 0 := by norm_num) →
      Λ n = Real.log p := fun n p j hn hp hj => by rw [hn]; exact hpp p j hp hj
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  rw [vonMangoldt_apply_one, z 0 (by decide), z 6 (by decide), z 10 (by decide), z 12 (by decide),
    z 14 (by decide), z 15 (by decide +kernel), z 18 (by decide), z 20 (by decide), z 21 (by decide +kernel),
    z 22 (by decide), z 24 (by decide), z 26 (by decide), z 28 (by decide), z 30 (by decide),
    hp 2 (by norm_num), hp 3 (by norm_num), hp 5 (by norm_num), hp 7 (by norm_num),
    hp 11 (by norm_num), hp 13 (by norm_num), hp 17 (by norm_num), hp 19 (by norm_num),
    hp 23 (by norm_num), hp 29 (by norm_num),
    hq 4 2 2 rfl, hq 8 2 3 rfl, hq 16 2 4 rfl, hq 9 3 2 rfl, hq 27 3 3 rfl, hq 25 5 2 rfl]
  push_cast
  ring

end Speiser
