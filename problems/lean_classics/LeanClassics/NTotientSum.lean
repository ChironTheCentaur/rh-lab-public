import LeanClassics.RatioSums
import LeanClassics.TotientLower

/-!
# `∑_{n ≤ N} n/φ(n) = c N + O(√N)` with `c = ∑_{d ≥ 1} μ(d)²/(d φ(d))`

`div_totient_eq_sum`: for every natural `n`, `n/φ(n) = ∑_{d ∣ n} μ(d)²/φ(d)`.

`abs_sum_div_totient_sub_le`: for every natural `N ≥ 1`,
`|∑_{1 ≤ n ≤ N} n/φ(n) − c N| ≤ 6 √N`, where `c = ∑_{d ≥ 1} μ(d)²/(d φ(d))` (the series
converges, `summable_f`). The closed form of `c` is not proved here.

Proof. Both sides of `div_totient_eq_sum` are multiplicative and equal `p/(p − 1)` at `p^k`,
`k ≥ 1` (Mathlib's `IsMultiplicative.eq_iff_eq_on_prime_powers`). Then
`∑_{n ≤ N} n/φ(n) = ∑_{d ≤ N} (μ(d)²/φ(d)) ⌊N/d⌋` (`RatioSums.sum_sum_divisors`), and
`φ(d) ≥ √(d/2)` (`TotientLower.sqrt_half_le_totient`) bounds both the floor error,
`∑_{d ≤ N} √2/√d ≤ 2√2 √N`, and the tail, `N ∑_{d > N} √2 d^{−3/2} ≤ 2√2 √N`, by telescoping.
-/

open Real Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

noncomputable section

namespace LeanClassics.NTotientSum

/-- `G(d) = μ(d)²/φ(d)`. -/
def G : ArithmeticFunction ℝ := ⟨fun d => ((μ d : ℤ) : ℝ) ^ 2 / d.totient, by simp⟩

/-- `H(n) = n/φ(n)`. -/
def H : ArithmeticFunction ℝ := ⟨fun n => (n : ℝ) / n.totient, by simp⟩

lemma G_apply (d : ℕ) : G d = ((μ d : ℤ) : ℝ) ^ 2 / d.totient := rfl

lemma H_apply (n : ℕ) : H n = (n : ℝ) / n.totient := rfl

lemma isMultiplicative_G : IsMultiplicative G := by
  refine ⟨by simp [G_apply], fun {m n} h => ?_⟩
  rw [G_apply, G_apply, G_apply, isMultiplicative_moebius.map_mul_of_coprime h,
    Nat.totient_mul h]
  push_cast
  rw [mul_pow, mul_div_mul_comm]

lemma isMultiplicative_H : IsMultiplicative H := by
  refine ⟨by simp [H_apply], fun {m n} h => ?_⟩
  rw [H_apply, H_apply, H_apply, Nat.totient_mul h]
  push_cast
  rw [mul_div_mul_comm]

lemma G_prime_pow {p : ℕ} (hp : p.Prime) {i : ℕ} (hi : 2 ≤ i) : G (p ^ i) = 0 := by
  rw [G_apply, moebius_apply_prime_pow hp (by omega), if_neg (by omega)]
  simp

lemma sum_G_prime_pow {p : ℕ} (hp : p.Prime) (j : ℕ) :
    ∑ i ∈ range (j + 2), G (p ^ i) = 1 + 1 / ((p : ℝ) - 1) := by
  induction j with
  | zero =>
    rw [sum_range_succ, sum_range_one, pow_zero, pow_one, isMultiplicative_G.map_one, G_apply,
      moebius_apply_prime hp, Nat.totient_prime hp]
    rw [Nat.cast_sub hp.one_le]
    push_cast
    ring
  | succ j ih => rw [sum_range_succ, ih, G_prime_pow hp (by omega), add_zero]

lemma H_eq : H = (ζ : ArithmeticFunction ℝ) * G := by
  rw [IsMultiplicative.eq_iff_eq_on_prime_powers _ isMultiplicative_H _
    (isMultiplicative_zeta.natCast.mul isMultiplicative_G)]
  intro p i hp
  rw [coe_zeta_mul_apply, Nat.sum_divisors_prime_pow hp]
  rcases Nat.lt_or_ge i 1 with hi | hi
  · obtain rfl : i = 0 := by omega
    simp [H_apply, isMultiplicative_G.map_one]
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  rw [sum_G_prime_pow hp, H_apply, Nat.totient_prime_pow_succ hp]
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hpj : (0 : ℝ) < (p : ℝ) ^ j := by positivity
  have hne : (p : ℝ) - 1 ≠ 0 := by linarith
  push_cast
  rw [Nat.cast_sub hp.one_le]
  push_cast
  field_simp
  ring

/-- `n/φ(n) = ∑_{d ∣ n} μ(d)²/φ(d)`. -/
theorem div_totient_eq_sum (n : ℕ) :
    (n : ℝ) / n.totient = ∑ d ∈ n.divisors, ((μ d : ℤ) : ℝ) ^ 2 / d.totient := by
  have h := congrArg (fun f : ArithmeticFunction ℝ => f n) H_eq
  simp only [coe_zeta_mul_apply] at h
  exact h

/-- `f(d) = μ(d)²/(d φ(d))`. -/
def f (d : ℕ) : ℝ := ((μ d : ℤ) : ℝ) ^ 2 / ((d : ℝ) * d.totient)

lemma f_eq (d : ℕ) : f d = G d / d := by rw [f, G_apply, div_div, mul_comm]

lemma G_nonneg (d : ℕ) : 0 ≤ G d := by rw [G_apply]; positivity

lemma f_nonneg (d : ℕ) : 0 ≤ f d := by rw [f]; positivity

lemma G_le {d : ℕ} (hd : 1 ≤ d) : G d ≤ √2 / √d := by
  have hdr : (0 : ℝ) < d := by exact_mod_cast hd
  have hφ := LeanClassics.TotientLower.sqrt_half_le_totient d
  have hs : 0 < √((d : ℝ) / 2) := Real.sqrt_pos.mpr (by positivity)
  have hμ : ((μ d : ℤ) : ℝ) ^ 2 ≤ 1 := by
    have h := abs_moebius_le_one (n := d)
    have h' : |((μ d : ℤ) : ℝ)| ≤ 1 := by exact_mod_cast h
    nlinarith [abs_nonneg ((μ d : ℤ) : ℝ), sq_abs ((μ d : ℤ) : ℝ)]
  have e : √2 / √d = 1 / √((d : ℝ) / 2) := by
    rw [Real.sqrt_div' _ (by norm_num : (0 : ℝ) ≤ 2)]
    have h2 : 0 < √(2 : ℝ) := by positivity
    have h3 : 0 < √(d : ℝ) := Real.sqrt_pos.mpr hdr
    field_simp
  rw [G_apply, e]
  calc ((μ d : ℤ) : ℝ) ^ 2 / d.totient ≤ 1 / d.totient :=
        div_le_div_of_nonneg_right hμ (Nat.cast_nonneg _)
    _ ≤ 1 / √((d : ℝ) / 2) := one_div_le_one_div_of_le hs hφ

lemma inv_sqrt_succ_le (N : ℕ) :
    1 / √((N + 1 : ℕ) : ℝ) ≤ 2 * (√((N + 1 : ℕ) : ℝ) - √(N : ℝ)) := by
  set a := √(N : ℝ)
  set b := √((N + 1 : ℕ) : ℝ)
  have ha : 0 ≤ a := Real.sqrt_nonneg _
  have hb : 0 < b := Real.sqrt_pos.mpr (by positivity)
  have ha2 : a ^ 2 = N := Real.sq_sqrt (Nat.cast_nonneg _)
  have hb2 : b ^ 2 = (N : ℝ) + 1 := by rw [Real.sq_sqrt (Nat.cast_nonneg _)]; push_cast; ring
  rw [div_le_iff₀ hb]
  nlinarith [sq_nonneg (b - a)]

lemma sum_inv_sqrt_le (N : ℕ) : ∑ d ∈ Ioc 0 N, 1 / √(d : ℝ) ≤ 2 * √(N : ℝ) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_Ioc_succ_top (Nat.zero_le N)]
    linarith [inv_sqrt_succ_le N]

lemma tele {d : ℕ} (hd : 1 ≤ d) :
    1 / (((d + 1 : ℕ) : ℝ) * √((d + 1 : ℕ) : ℝ)) ≤
      2 * (1 / √(d : ℝ) - 1 / √((d + 1 : ℕ) : ℝ)) := by
  set a := √(d : ℝ)
  set b := √((d + 1 : ℕ) : ℝ)
  have ha : 0 < a := Real.sqrt_pos.mpr (by exact_mod_cast hd)
  have hb : 0 < b := Real.sqrt_pos.mpr (by positivity)
  have ha2 : a ^ 2 = d := Real.sq_sqrt (Nat.cast_nonneg _)
  have hb2 : b ^ 2 = ((d + 1 : ℕ) : ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
  have hab : a ≤ b := Real.sqrt_le_sqrt (by push_cast; linarith)
  have h1 : (b - a) * (a + b) = 1 := by
    have : ((d + 1 : ℕ) : ℝ) = d + 1 := by push_cast; ring
    nlinarith
  have key : a * b * (a + b) ≤ 2 * b ^ 3 := by
    nlinarith [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha.le hab 2) hb.le,
      mul_le_mul_of_nonneg_right hab (sq_nonneg b)]
  have key2 : a * b ≤ 2 * (b - a) * b ^ 3 := by
    calc a * b = (b - a) * (a * b * (a + b)) := by linear_combination (-(a * b)) * h1
      _ ≤ (b - a) * (2 * b ^ 3) := mul_le_mul_of_nonneg_left key (sub_nonneg.mpr hab)
      _ = 2 * (b - a) * b ^ 3 := by ring
  rw [← hb2, show b ^ 2 * b = b ^ 3 by ring,
    show 2 * (1 / a - 1 / b) = 2 * (b - a) / (a * b) by field_simp]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

lemma f_le_tele {d : ℕ} (hd : 1 ≤ d) :
    f (d + 1) ≤ 2 * √2 * (1 / √(d : ℝ) - 1 / √((d + 1 : ℕ) : ℝ)) := by
  have hd1 : (0 : ℝ) < ((d + 1 : ℕ) : ℝ) := by positivity
  rw [f_eq]
  calc G (d + 1) / ((d + 1 : ℕ) : ℝ) ≤ √2 / √((d + 1 : ℕ) : ℝ) / ((d + 1 : ℕ) : ℝ) :=
        div_le_div_of_nonneg_right (G_le (by omega)) hd1.le
    _ = √2 * (1 / (((d + 1 : ℕ) : ℝ) * √((d + 1 : ℕ) : ℝ))) := by field_simp
    _ ≤ √2 * (2 * (1 / √(d : ℝ) - 1 / √((d + 1 : ℕ) : ℝ))) :=
        mul_le_mul_of_nonneg_left (tele hd) (Real.sqrt_nonneg _)
    _ = _ := by ring

lemma tail_partial_le {N : ℕ} (hN : 1 ≤ N) (J : ℕ) :
    ∑ j ∈ range J, f (j + (N + 1)) ≤ 2 * √2 / √(N : ℝ) := by
  have h : ∀ j ∈ range J, f (j + (N + 1)) ≤
      2 * √2 * ((fun i : ℕ => 1 / √((N + i : ℕ) : ℝ)) j -
        (fun i : ℕ => 1 / √((N + i : ℕ) : ℝ)) (j + 1)) := fun j _ => by
    have := f_le_tele (d := N + j) (by omega)
    simp only [show N + j + 1 = j + (N + 1) by ring, show N + (j + 1) = N + j + 1 by ring] at this ⊢
    exact this
  refine (sum_le_sum h).trans ?_
  rw [← mul_sum, sum_range_sub']
  have h0 : 0 ≤ 1 / √((N + J : ℕ) : ℝ) := by positivity
  simp only [add_zero]
  calc 2 * √2 * (1 / √(N : ℝ) - 1 / √((N + J : ℕ) : ℝ)) ≤ 2 * √2 * (1 / √(N : ℝ)) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = 2 * √2 / √(N : ℝ) := by ring

lemma summable_f : Summable f := by
  refine summable_of_sum_range_le f_nonneg (c := 1 + 2 * √2) fun n => ?_
  have h1 : ∑ i ∈ range n, f i ≤ ∑ i ∈ range (n + 2), f i :=
    sum_le_sum_of_subset_of_nonneg (range_subset_range.mpr (by omega)) fun i _ _ => f_nonneg i
  refine h1.trans ?_
  rw [sum_range_succ', sum_range_succ']
  have hf0 : f 0 = 0 := by simp [f]
  have hf1 : f (0 + 1) = 1 := by simp [f]
  have ht := tail_partial_le (N := 1) le_rfl n
  simp only [Nat.cast_one, Real.sqrt_one, div_one] at ht
  have e : ∑ i ∈ range n, f (i + 1 + 1) = ∑ j ∈ range n, f (j + (1 + 1)) := rfl
  rw [hf0, hf1, e]
  linarith

/-- `|∑_{n ≤ N} n/φ(n) − c N| ≤ 6 √N` for `N ≥ 1`, `c = ∑_{d ≥ 1} μ(d)²/(d φ(d))`. -/
theorem abs_sum_div_totient_sub_le {N : ℕ} (hN : 1 ≤ N) :
    |∑ n ∈ Ioc 0 N, (n : ℝ) / n.totient -
        (∑' d : ℕ, ((μ d : ℤ) : ℝ) ^ 2 / ((d : ℝ) * d.totient)) * N| ≤ 6 * √(N : ℝ) := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hsN : 0 < √(N : ℝ) := Real.sqrt_pos.mpr hNr
  change |_ - (∑' d : ℕ, f d) * N| ≤ _
  have hS : ∑ n ∈ Ioc 0 N, (n : ℝ) / n.totient =
      ∑ d ∈ Ioc 0 N, G d * ((N / d : ℕ) : ℝ) := by
    rw [← LeanClassics.RatioSums.sum_sum_divisors (fun d => G d) N]
    refine sum_congr rfl fun n _ => ?_
    rw [div_totient_eq_sum]
    rfl
  rw [hS]
  set A := ∑ d ∈ Ioc 0 N, G d * ((N / d : ℕ) : ℝ)
  set B := (N : ℝ) * ∑ d ∈ Ioc 0 N, f d
  have hAB : |A - B| ≤ 2 * √2 * √(N : ℝ) := by
    have e : A - B = ∑ d ∈ Ioc 0 N, G d * (((N / d : ℕ) : ℝ) - (N : ℝ) / d) := by
      simp only [A, B, mul_sum, ← sum_sub_distrib, f_eq]
      refine sum_congr rfl fun d _ => by ring
    rw [e]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have hb : ∀ d ∈ Ioc 0 N, |G d * (((N / d : ℕ) : ℝ) - (N : ℝ) / d)| ≤ √2 * (1 / √(d : ℝ)) :=
      fun d hd => by
        have hd1 : 1 ≤ d := (mem_Ioc.mp hd).1
        rw [abs_mul, abs_of_nonneg (G_nonneg d)]
        have hfl : |((N / d : ℕ) : ℝ) - (N : ℝ) / d| ≤ 1 := by
          rw [← Nat.floor_div_eq_div (K := ℝ)]
          have h1 := Nat.floor_le (a := (N : ℝ) / d) (by positivity)
          have h2 := Nat.sub_one_lt_floor ((N : ℝ) / d)
          rw [abs_le]; constructor <;> linarith
        calc G d * |((N / d : ℕ) : ℝ) - (N : ℝ) / d| ≤ G d * 1 :=
              mul_le_mul_of_nonneg_left hfl (G_nonneg d)
          _ ≤ √2 / √(d : ℝ) := by rw [mul_one]; exact G_le hd1
          _ = √2 * (1 / √(d : ℝ)) := by ring
    refine (sum_le_sum hb).trans ?_
    rw [← mul_sum]
    have := sum_inv_sqrt_le N
    nlinarith [Real.sqrt_nonneg 2]
  have hT : |B - (∑' d : ℕ, f d) * N| ≤ 2 * √2 * √(N : ℝ) := by
    have e := summable_f.sum_add_tsum_nat_add (N + 1)
    have hr : ∑ i ∈ range (N + 1), f i = ∑ d ∈ Ioc 0 N, f d := by
      rw [sum_range_succ', show f 0 = 0 by simp [f], add_zero, range_eq_Ico,
        show Ioc 0 N = Ico 1 (N + 1) by ext; simp; omega, sum_Ico_add' f 0 N 1]
    have htail : ∑' i, f (i + (N + 1)) ≤ 2 * √2 / √(N : ℝ) :=
      Real.tsum_le_of_sum_range_le (fun i => f_nonneg _) (tail_partial_le hN)
    have htail0 : 0 ≤ ∑' i, f (i + (N + 1)) := tsum_nonneg fun i => f_nonneg _
    have e2 : B - (∑' d : ℕ, f d) * N = -((N : ℝ) * ∑' i, f (i + (N + 1))) := by
      rw [← e, hr]; ring
    rw [e2, abs_neg, abs_of_nonneg (by positivity)]
    calc (N : ℝ) * ∑' i, f (i + (N + 1)) ≤ N * (2 * √2 / √(N : ℝ)) :=
          mul_le_mul_of_nonneg_left htail hNr.le
      _ = 2 * √2 * √(N : ℝ) := by
          rw [← Real.sq_sqrt hNr.le]
          field_simp
          rw [Real.sqrt_sq hsN.le]
  have h2 : √2 < 3 / 2 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  calc |A - (∑' d : ℕ, f d) * N| ≤ |A - B| + |B - (∑' d : ℕ, f d) * N| := abs_sub_le _ _ _
    _ ≤ 2 * √2 * √(N : ℝ) + 2 * √2 * √(N : ℝ) := add_le_add hAB hT
    _ ≤ 6 * √(N : ℝ) := by nlinarith

end LeanClassics.NTotientSum
