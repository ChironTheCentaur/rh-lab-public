/- rh-lab attribution notice: this file contains text from another repository.
* the statement of `asymptotic_bateman_grosswald`, verbatim: from google-deepmind/formal-conjectures (https://github.com/google-deepmind/formal-conjectures), commit ea8e3e198ded6fc73efb7f5653b74b28ac4ae1a8,
  file `FormalConjectures/Wikipedia/PowerfulNumbersDensity.lean`.
  Copyright 2025-2026 The Formal Conjectures Authors (Google DeepMind). Licensed under the Apache License, Version 2.0; see NOTICE at the repository root.
Everything else in this file is rh-lab's own (Apache-2.0). -/
import PowerfulFC.Dyadic

/-!
# Bateman–Grosswald: `Q(x) = A x^{1/2} + B x^{1/3} + O(x^{1/6})`, in formal-conjectures' wording (rung BG4)

The statement `asymptotic_bateman_grosswald` is copied token for token from google-deepmind/formal-conjectures
`FormalConjectures/Wikipedia/PowerfulNumbersDensity.lean` (commit `ea8e3e19`), under the same `open` line, with
`Q`, `A`, `B` the abbreviations of `PowerfulFC.Main` (also FC's, token for token).

Proof (assembly of BG1-BG3).

1. `abs_E_le`: with `E(y) = S⌊y⌋ − ζ(3/2)√y − ζ(2/3)y^{1/3}`, BG1 (`abs_S_sub_main_le_two`) and BG3
   (`abs_Psi1_le`, `abs_Psi2_le`) give `|E(y)| ≤ C y^{1/7}` for `y ≥ 1` (`2/15 < 1/7`).
2. `Q x = ∑_{d ≤ x} μ(d) S⌊x/d⁶⌋` (`BG1.Q_eq_sum_moebius_S`); the terms with `d > D = ⌊x^{1/6}⌋` vanish, and for
   `d ≤ D`, `S⌊x/d⁶⌋ = ζ(3/2)√x d^{-3} + ζ(2/3)x^{1/3} d^{-2} + E(x/d⁶)` with `x/d⁶ ≥ 1`.
3. `∑_{d ≤ D} |E(x/d⁶)| ≤ C x^{1/7} ∑_{d ≤ D} d^{-6/7} ≤ 7C x^{1/7} D^{1/7} ≤ 7C x^{1/6}` (`sum_rpow_le`, by
   telescoping `t^{-6/7} ≤ 7(t^{1/7} − (t−1)^{1/7})`, Bernoulli).
4. `1/ζ(k) = ∑ μ(n) n^{-k}` for `k = 2, 3` (`inv_zeta_eq`, from `LeanClassics.SquarefreeLSeries.LSeries_moebius`),
   and the tails past `D` are `≤ 1/(2D²)` and `≤ 1/D` (`tail_bound`), so the main-term defects are
   `≤ |ζ(3/2)| √x/(2D²) ≤ 2|ζ(3/2)| x^{1/6}` and `≤ |ζ(2/3)| x^{1/3}/D ≤ 2|ζ(2/3)| x^{1/6}`.
-/

open Finset Real

noncomputable section

namespace PowerfulFC.BG4

open PowerfulFC.BG1 (S ψ)
open ArithmeticFunction
open scoped ArithmeticFunction.Moebius

/-- The error after the two main terms, `E(y) = S⌊y⌋ − ζ(3/2)√y − ζ(2/3) y^{1/3}`. -/
def E (y : ℝ) : ℝ :=
  (S ⌊y⌋₊ : ℝ) - ((riemannZeta (3 / 2)).re * √y + (riemannZeta (2 / 3)).re * y ^ ((1 : ℝ) / 3))

/-- **Step 1.** `|E(y)| ≤ C y^{1/7}` for `y ≥ 1`. -/
theorem abs_E_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ y : ℝ, 1 ≤ y → |E y| ≤ C * y ^ ((1 : ℝ) / 7) := by
  obtain ⟨C1, h1⟩ := BG3.abs_Psi1_le
  obtain ⟨C2, h2⟩ := BG3.abs_Psi2_le
  refine ⟨2 + |C1| + |C2|, by positivity, fun y hy => ?_⟩
  have hB := BG1.abs_S_sub_main_le_two hy
  have e1 := h1 y hy
  have e2 := h2 y hy
  have p7 : 1 ≤ y ^ ((1 : ℝ) / 7) := Real.one_le_rpow hy (by norm_num)
  have p215 : y ^ ((2 : ℝ) / 15) ≤ y ^ ((1 : ℝ) / 7) :=
    Real.rpow_le_rpow_of_exponent_le hy (by norm_num)
  have q1 : C1 * y ^ ((1 : ℝ) / 7) ≤ |C1| * y ^ ((1 : ℝ) / 7) :=
    mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
  have q2 : C2 * y ^ ((2 : ℝ) / 15) ≤ |C2| * y ^ ((1 : ℝ) / 7) :=
    (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)).trans
      (mul_le_mul_of_nonneg_left p215 (abs_nonneg _))
  unfold E
  rw [abs_le] at hB e1 e2 ⊢
  constructor <;> nlinarith

/-- `t^{-6/7} ≤ 7 (t^{1/7} − (t − 1)^{1/7})` for `t ≥ 1` (Bernoulli). -/
lemma rpow_step {t : ℝ} (ht : 1 ≤ t) :
    t ^ (-(6 / 7 : ℝ)) ≤ 7 * (t ^ ((1 : ℝ) / 7) - (t - 1) ^ ((1 : ℝ) / 7)) := by
  have ht0 : 0 < t := by linarith
  have hti : t⁻¹ ≤ 1 := inv_le_one_of_one_le₀ ht
  have hB := rpow_one_add_le_one_add_mul_self (s := -t⁻¹) (p := 1 / 7) (by linarith)
    (by norm_num) (by norm_num)
  have e : t - 1 = t * (1 + -t⁻¹) := by field_simp; ring
  have hnn : 0 ≤ 1 + -t⁻¹ := by linarith
  rw [e, Real.mul_rpow ht0.le hnn]
  have e2 : t ^ (-(6 / 7 : ℝ)) = t ^ ((1 : ℝ) / 7) * t⁻¹ := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add ht0]; norm_num
  have hp : 0 ≤ t ^ ((1 : ℝ) / 7) := by positivity
  rw [e2]
  nlinarith [mul_le_mul_of_nonneg_left hB hp]

/-- **Step 3, the sum.** `∑_{i < D} (i+1)^{-6/7} ≤ 7 D^{1/7}`. -/
lemma sum_rpow_le (D : ℕ) :
    ∑ i ∈ range D, ((i + 1 : ℕ) : ℝ) ^ (-(6 / 7 : ℝ)) ≤ 7 * (D : ℝ) ^ ((1 : ℝ) / 7) := by
  induction D with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ]
    have h := rpow_step (t := ((n + 1 : ℕ) : ℝ)) (by exact_mod_cast Nat.succ_pos n)
    push_cast at h ih ⊢
    rw [show (n : ℝ) + 1 - 1 = n by ring] at h
    linarith

/-- Telescoping tail bound: if `|f (i + D + 1)| ≤ u i − u (i+1)` and `u ≥ 0`, then
`|∑' f − ∑_{n < D+1} f| ≤ u 0`. -/
lemma tail_bound {f : ℕ → ℝ} (u : ℕ → ℝ) (D : ℕ) (hf : Summable f)
    (hstep : ∀ i, |f (i + (D + 1))| ≤ u i - u (i + 1)) (hu : ∀ i, 0 ≤ u i) :
    |∑' n, f n - ∑ n ∈ range (D + 1), f n| ≤ u 0 := by
  rw [← hf.sum_add_tsum_nat_add (D + 1), add_sub_cancel_left]
  have hs : Summable fun i => f (i + (D + 1)) := (summable_nat_add_iff (D + 1)).2 hf
  have hsa : Summable fun i => ‖f (i + (D + 1))‖ := by
    simpa [Real.norm_eq_abs] using (summable_abs_iff.2 hs)
  rw [← Real.norm_eq_abs]
  refine (norm_tsum_le_tsum_norm hsa).trans ?_
  refine Real.tsum_le_of_sum_range_le (fun i => norm_nonneg _) fun n => ?_
  calc ∑ i ∈ range n, ‖f (i + (D + 1))‖ ≤ ∑ i ∈ range n, (u i - u (i + 1)) :=
        sum_le_sum fun i _ => by rw [Real.norm_eq_abs]; exact hstep i
    _ = u 0 - u n := sum_range_sub' _ _
    _ ≤ u 0 := by linarith [hu n]

/-- `μ(n) / n^k`. -/
def f (k : ℕ) (n : ℕ) : ℝ := (μ n : ℝ) / (n : ℝ) ^ k

lemma abs_f_le (k n : ℕ) : |f k n| ≤ 1 / (n : ℝ) ^ k := by
  unfold f
  rw [abs_div, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ k)]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  exact_mod_cast abs_moebius_le_one

lemma summable_f {k : ℕ} (hk : 1 < k) : Summable (f k) := by
  refine Summable.of_norm_bounded (Real.summable_one_div_nat_pow.2 hk) fun n => ?_
  rw [Real.norm_eq_abs]; exact abs_f_le k n

lemma f_zero (k : ℕ) : f k 0 = 0 := by simp [f]

/-- **Step 4, constants.** `1/ζ(k) = ∑ μ(n) n^{-k}` for `k ≥ 2`. -/
theorem inv_zeta_eq {k : ℕ} (hk : 1 < k) : ((riemannZeta k).re)⁻¹ = ∑' n : ℕ, f k n := by
  have hre : 1 < ((k : ℂ)).re := by simp; exact_mod_cast hk
  have hL := LeanClassics.SquarefreeLSeries.LSeries_moebius hre
  have hterm : ∀ n : ℕ, LSeries.term (fun n => (μ n : ℂ)) k n = ((f k n : ℝ) : ℂ) := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [LSeries.term, f]
    · rw [LSeries.term_of_ne_zero hn.ne', Complex.cpow_natCast]
      simp [f]
  have hLS : LSeries (fun n => (μ n : ℂ)) k = ((∑' n : ℕ, f k n : ℝ) : ℂ) := by
    rw [LSeries, Complex.ofReal_tsum]
    exact tsum_congr hterm
  have hz : riemannZeta (k : ℂ) = (((riemannZeta k).re : ℝ) : ℂ) := by
    have := PowerfulFC.ZetaPartial.riemannZeta_ofReal_eq (k : ℝ)
    simpa using this
  rw [hLS, hz, ← Complex.ofReal_inv] at hL
  exact (Complex.ofReal_injective hL).symm

/-- Tail of `μ(n)/n²` past `D`: at most `1/D`. -/
lemma tail_two {D : ℕ} (hD : 1 ≤ D) :
    |∑' n, f 2 n - ∑ n ∈ range (D + 1), f 2 n| ≤ 1 / (D : ℝ) := by
  have h := tail_bound (f := f 2) (fun i => 1 / ((i : ℝ) + D)) D (summable_f (by norm_num)) ?_ ?_
  · simpa using h
  · intro i
    refine (abs_f_le 2 _).trans ?_
    have hD' : (1 : ℝ) ≤ D := by exact_mod_cast hD
    have hm : (1 : ℝ) ≤ (i : ℝ) + D := by have := i.cast_nonneg (α := ℝ); linarith
    push_cast
    rw [show (i : ℝ) + (D + 1) = (i : ℝ) + D + 1 by ring,
      show (i : ℝ) + 1 + D = (i : ℝ) + D + 1 by ring]
    set m := (i : ℝ) + D
    rw [div_sub_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  · intro i; positivity

/-- Tail of `μ(n)/n³` past `D`: at most `1/(2D²)`. -/
lemma tail_three {D : ℕ} (hD : 1 ≤ D) :
    |∑' n, f 3 n - ∑ n ∈ range (D + 1), f 3 n| ≤ 1 / (2 * (D : ℝ) ^ 2) := by
  have h := tail_bound (f := f 3) (fun i => 1 / (2 * ((i : ℝ) + D) ^ 2)) D (summable_f (by norm_num)) ?_ ?_
  · simpa using h
  · intro i
    refine (abs_f_le 3 _).trans ?_
    have hD' : (1 : ℝ) ≤ D := by exact_mod_cast hD
    have hm : (1 : ℝ) ≤ (i : ℝ) + D := by have := i.cast_nonneg (α := ℝ); linarith
    push_cast
    rw [show (i : ℝ) + (D + 1) = (i : ℝ) + D + 1 by ring,
      show (i : ℝ) + 1 + D = (i : ℝ) + D + 1 by ring]
    set m := (i : ℝ) + D
    rw [div_sub_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_pos (by linarith : (0 : ℝ) < m) (by linarith : (0 : ℝ) < m)]
  · intro i; positivity

lemma S_zero : S 0 = 0 := by simp [S]

/-- `√(x/d⁶) = √x / d³`. -/
lemma sqrt_div_six (x : ℝ) (d : ℝ) (hd : 0 ≤ d) : √(x / d ^ 6) = √x / d ^ 3 := by
  rw [Real.sqrt_div' x (by positivity), show d ^ 6 = (d ^ 3) ^ 2 by ring, Real.sqrt_sq (by positivity)]

/-- `(x/d⁶)^{1/3} = x^{1/3} / d²`. -/
lemma cbrt_div_six {x : ℝ} (hx : 0 ≤ x) (d : ℝ) (hd : 0 ≤ d) :
    (x / d ^ 6) ^ ((1 : ℝ) / 3) = x ^ ((1 : ℝ) / 3) / d ^ 2 := by
  rw [Real.div_rpow hx (by positivity), ← Real.rpow_natCast d 6, ← Real.rpow_mul hd,
    ← Real.rpow_natCast d 2]
  norm_num

/-- `(x/d⁶)^{1/7} = x^{1/7} d^{-6/7}`. -/
lemma rpow_seven_div_six {x : ℝ} (hx : 0 ≤ x) {d : ℝ} (hd : 0 < d) :
    (x / d ^ 6) ^ ((1 : ℝ) / 7) = x ^ ((1 : ℝ) / 7) * d ^ (-(6 / 7 : ℝ)) := by
  rw [Real.div_rpow hx (by positivity), ← Real.rpow_natCast d 6, ← Real.rpow_mul hd.le,
    Real.rpow_neg hd.le, div_eq_mul_inv]
  norm_num

/-- **The assembly.** There is `K` with `|Q(x) − A x^{1/2} − B x^{1/3}| ≤ K x^{1/6}` for `x ≥ 1`. -/
theorem abs_Q_sub_le : ∃ K : ℝ, ∀ x : ℝ, 1 ≤ x →
    |(PowerfulNumbersDensity.Q x : ℝ) - PowerfulNumbersDensity.A * x ^ ((1 : ℝ) / 2)
      - PowerfulNumbersDensity.B * x ^ ((1 : ℝ) / 3)| ≤ K * x ^ ((1 : ℝ) / 6) := by
  obtain ⟨C, hC0, hC⟩ := abs_E_le
  set a := (riemannZeta (3 / 2)).re
  set b := (riemannZeta (2 / 3)).re
  refine ⟨7 * C + 2 * |a| + 2 * |b|, fun x hx => ?_⟩
  have hx0 : 0 ≤ x := by linarith
  set r := x ^ ((1 : ℝ) / 6) with hr
  have hr1 : 1 ≤ r := Real.one_le_rpow hx (by norm_num)
  have hr0 : 0 < r := by linarith
  have hr6 : r ^ 6 = x := by rw [hr, ← Real.rpow_natCast, ← Real.rpow_mul hx0]; norm_num
  have hsq : √x = r ^ 3 := by
    rw [← hr6, show r ^ 6 = (r ^ 3) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  have hcb : x ^ ((1 : ℝ) / 3) = r ^ 2 := by
    rw [← hr6, ← Real.rpow_natCast r 6, ← Real.rpow_mul hr0.le, ← Real.rpow_natCast r 2]; norm_num
  have hs7 : x ^ ((1 : ℝ) / 7) = r ^ ((6 : ℝ) / 7) := by
    rw [← hr6, ← Real.rpow_natCast r 6, ← Real.rpow_mul hr0.le]; norm_num
  set D := ⌊r⌋₊ with hD
  have hD1 : 1 ≤ D := Nat.le_floor (by exact_mod_cast hr1)
  have hDr : (D : ℝ) ≤ r := Nat.floor_le hr0.le
  have hrD : r < D + 1 := Nat.lt_floor_add_one r
  have hD1R : (1 : ℝ) ≤ D := by exact_mod_cast hD1
  have hD0 : (0 : ℝ) < D := by linarith
  -- the Möbius sum, restricted to `d ≤ D`
  have hQ := BG1.Q_eq_sum_moebius_S hx0
  have hQR := congrArg (Int.cast : ℤ → ℝ) hQ
  push_cast at hQR
  set F : ℕ → ℝ := fun d => (μ d : ℝ) * (S ⌊x / (d : ℝ) ^ 6⌋₊ : ℝ) with hF
  have hF0 : F 0 = 0 := by simp [hF]
  have hrx : r ≤ x := by
    rw [hr]; exact Real.rpow_le_self_of_one_le hx (by norm_num)
  have hDx : D ≤ ⌊x⌋₊ := Nat.floor_le_floor hrx
  have hvan : ∀ d : ℕ, D < d → F d = 0 := by
    intro d hd
    have hdR : r < d := by
      have : ((D + 1 : ℕ) : ℝ) ≤ d := by exact_mod_cast hd
      push_cast at this; linarith
    have hlt : x / (d : ℝ) ^ 6 < 1 := by
      have hd0 : (0 : ℝ) < d := by linarith
      rw [div_lt_one (by positivity), ← hr6]
      exact pow_lt_pow_left₀ hdR hr0.le (by norm_num)
    simp only [hF]
    rw [Nat.floor_eq_zero.2 hlt, S_zero]; simp
  have hQsum : (PowerfulNumbersDensity.Q x : ℝ) = ∑ d ∈ range (D + 1), F d := by
    rw [hQR]
    have h1 : ∑ d ∈ Icc 1 ⌊x⌋₊, F d = ∑ d ∈ Icc 1 D, F d := by
      refine (sum_subset (Icc_subset_Icc_right hDx) fun d hd hd' => ?_).symm
      simp only [mem_Icc, not_and, not_le] at hd hd'
      exact hvan d (hd' hd.1)
    have h2 : ∑ d ∈ range (D + 1), F d = ∑ d ∈ Icc 1 D, F d := by
      refine (sum_subset (fun d hd => ?_) fun d hd hd' => ?_).symm
      · simp only [mem_Icc] at hd; simp only [mem_range]; omega
      · simp only [mem_range] at hd; simp only [mem_Icc, not_and, not_le] at hd'
        have : d = 0 := by by_contra h; exact absurd (hd' (by omega)) (by omega)
        rw [this, hF0]
    rw [h2, ← h1]
  -- each term: main parts plus `E`
  have hterm : ∀ d ∈ range (D + 1), F d =
      a * √x * f 3 d + b * x ^ ((1 : ℝ) / 3) * f 2 d + (μ d : ℝ) * E (x / (d : ℝ) ^ 6) := by
    intro d _
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · rw [hF0]; simp [f]
    have hdR : (0 : ℝ) ≤ d := d.cast_nonneg
    simp only [hF, E, f]
    rw [sqrt_div_six x d hdR, cbrt_div_six hx0 d hdR]
    ring
  have hA : PowerfulNumbersDensity.A = a * ∑' n, f 3 n := by
    have h := inv_zeta_eq (k := 3) (by norm_num)
    simp only [Nat.cast_ofNat] at h
    rw [PowerfulNumbersDensity.A, div_eq_mul_inv, h]
  have hB : PowerfulNumbersDensity.B = b * ∑' n, f 2 n := by
    have h := inv_zeta_eq (k := 2) (by norm_num)
    simp only [Nat.cast_ofNat] at h
    rw [PowerfulNumbersDensity.B, div_eq_mul_inv, h]
  set P3 := ∑ n ∈ range (D + 1), f 3 n
  set P2 := ∑ n ∈ range (D + 1), f 2 n
  set T3 := ∑' n, f 3 n
  set T2 := ∑' n, f 2 n
  set ER := ∑ d ∈ range (D + 1), (μ d : ℝ) * E (x / (d : ℝ) ^ 6)
  have hdec : (PowerfulNumbersDensity.Q x : ℝ) - PowerfulNumbersDensity.A * x ^ ((1 : ℝ) / 2)
      - PowerfulNumbersDensity.B * x ^ ((1 : ℝ) / 3)
      = ER - a * √x * (T3 - P3) - b * x ^ ((1 : ℝ) / 3) * (T2 - P2) := by
    rw [hQsum, sum_congr rfl hterm, sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, hA, hB,
      ← Real.sqrt_eq_rpow]
    ring
  -- the error sum
  have hER : |ER| ≤ 7 * C * r := by
    have hER' : ER = ∑ i ∈ range D, (μ (i + 1) : ℝ) * E (x / ((i + 1 : ℕ) : ℝ) ^ 6) := by
      simp only [ER]; rw [sum_range_succ']; simp
    rw [hER']
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have hb : ∀ i ∈ range D, |(μ (i + 1) : ℝ) * E (x / ((i + 1 : ℕ) : ℝ) ^ 6)|
        ≤ C * x ^ ((1 : ℝ) / 7) * ((i + 1 : ℕ) : ℝ) ^ (-(6 / 7 : ℝ)) := by
      intro i hi
      have hdD : i + 1 ≤ D := by simp only [mem_range] at hi; omega
      have hdR : (0 : ℝ) < ((i + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos i
      have hy : 1 ≤ x / ((i + 1 : ℕ) : ℝ) ^ 6 := by
        rw [le_div_iff₀ (by positivity), one_mul, ← hr6]
        have : ((i + 1 : ℕ) : ℝ) ≤ r := le_trans (by exact_mod_cast hdD) hDr
        exact pow_le_pow_left₀ hdR.le this 6
      rw [abs_mul]
      have hmu : |(μ (i + 1) : ℝ)| ≤ 1 := by exact_mod_cast abs_moebius_le_one
      have hE := hC _ hy
      rw [rpow_seven_div_six hx0 hdR] at hE
      calc |(μ (i + 1) : ℝ)| * |E (x / ((i + 1 : ℕ) : ℝ) ^ 6)|
          ≤ 1 * |E (x / ((i + 1 : ℕ) : ℝ) ^ 6)| := mul_le_mul_of_nonneg_right hmu (abs_nonneg _)
        _ ≤ C * (x ^ ((1 : ℝ) / 7) * ((i + 1 : ℕ) : ℝ) ^ (-(6 / 7 : ℝ))) := by rw [one_mul]; exact hE
        _ = _ := by ring
    refine (sum_le_sum hb).trans ?_
    rw [← mul_sum]
    have hS := sum_rpow_le D
    have hDr7 : (D : ℝ) ^ ((1 : ℝ) / 7) ≤ r ^ ((1 : ℝ) / 7) :=
      Real.rpow_le_rpow hD0.le hDr (by norm_num)
    have hrr : r ^ ((6 : ℝ) / 7) * r ^ ((1 : ℝ) / 7) = r := by
      rw [← Real.rpow_add hr0]; norm_num
    have hx7 : 0 ≤ x ^ ((1 : ℝ) / 7) := by positivity
    calc C * x ^ ((1 : ℝ) / 7) * ∑ i ∈ range D, ((i + 1 : ℕ) : ℝ) ^ (-(6 / 7 : ℝ))
        ≤ C * x ^ ((1 : ℝ) / 7) * (7 * r ^ ((1 : ℝ) / 7)) :=
          mul_le_mul_of_nonneg_left (hS.trans (by linarith)) (by positivity)
      _ = 7 * C * (r ^ ((6 : ℝ) / 7) * r ^ ((1 : ℝ) / 7)) := by rw [hs7]; ring
      _ = 7 * C * r := by rw [hrr]
  -- the two tails
  have h3 := tail_three hD1
  have h2 := tail_two hD1
  have hD2 : r / 2 ≤ D := by linarith
  have hT3 : |a * √x * (T3 - P3)| ≤ 2 * |a| * r := by
    rw [abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg x), hsq]
    have : r ^ 3 * |T3 - P3| ≤ 2 * r := by
      calc r ^ 3 * |T3 - P3| ≤ r ^ 3 * (1 / (2 * (D : ℝ) ^ 2)) :=
            mul_le_mul_of_nonneg_left h3 (by positivity)
        _ ≤ 2 * r := by
          rw [mul_one_div, div_le_iff₀ (by positivity)]
          have : r ^ 2 ≤ 4 * (D : ℝ) ^ 2 := by nlinarith
          nlinarith
    calc |a| * r ^ 3 * |T3 - P3| = |a| * (r ^ 3 * |T3 - P3|) := by ring
      _ ≤ |a| * (2 * r) := mul_le_mul_of_nonneg_left this (abs_nonneg _)
      _ = 2 * |a| * r := by ring
  have hT2 : |b * x ^ ((1 : ℝ) / 3) * (T2 - P2)| ≤ 2 * |b| * r := by
    rw [abs_mul, abs_mul, hcb, abs_of_nonneg (by positivity : (0 : ℝ) ≤ r ^ 2)]
    have : r ^ 2 * |T2 - P2| ≤ 2 * r := by
      calc r ^ 2 * |T2 - P2| ≤ r ^ 2 * (1 / (D : ℝ)) :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
        _ ≤ 2 * r := by
          rw [mul_one_div, div_le_iff₀ hD0]
          nlinarith
    calc |b| * r ^ 2 * |T2 - P2| = |b| * (r ^ 2 * |T2 - P2|) := by ring
      _ ≤ |b| * (2 * r) := mul_le_mul_of_nonneg_left this (abs_nonneg _)
      _ = 2 * |b| * r := by ring
  rw [hdec]
  calc |ER - a * √x * (T3 - P3) - b * x ^ ((1 : ℝ) / 3) * (T2 - P2)|
      ≤ |ER - a * √x * (T3 - P3)| + |b * x ^ ((1 : ℝ) / 3) * (T2 - P2)| := abs_sub _ _
    _ ≤ |ER| + |a * √x * (T3 - P3)| + |b * x ^ ((1 : ℝ) / 3) * (T2 - P2)| := by
        linarith [abs_sub ER (a * √x * (T3 - P3))]
    _ ≤ 7 * C * r + 2 * |a| * r + 2 * |b| * r := by linarith
    _ = (7 * C + 2 * |a| + 2 * |b|) * r := by ring

end PowerfulFC.BG4

namespace PowerfulNumbersDensity

open Filter Asymptotics Real

/--
Bateman and Grosswald [BG58] proved the sharper asymptotic
$$Q(x) = \frac{\zeta(3/2)}{\zeta(3)} x^{1/2} + \frac{\zeta(2/3)}{\zeta(2)} x^{1/3} + O(x^{1/6}).$$
-/
theorem asymptotic_bateman_grosswald :
    (fun x : ℝ => (Q x : ℝ) - A * x ^ ((1 : ℝ) / 2) - B * x ^ ((1 : ℝ) / 3)) =O[atTop]
      fun x => x ^ ((1 : ℝ) / 6) := by
  obtain ⟨K, hK⟩ := PowerfulFC.BG4.abs_Q_sub_le
  refine IsBigO.of_bound K (eventually_atTop.2 ⟨1, fun x hx => ?_⟩)
  have hx0 : 0 ≤ x := by linarith
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hx0 _)]
  exact hK x hx

end PowerfulNumbersDensity
