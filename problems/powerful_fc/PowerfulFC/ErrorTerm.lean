import PowerfulFC.BatemanGrosswald
import PowerfulFC.LargeD
import PowerfulFC.MoebiusTail

/-!
# Error-term improvement, rung R3: `Q(x) = A x^{1/2} + B x^{1/3} + O(x^{8/49})` under RH

**RESTS_ON_GRH.** The final theorem `PowerfulNumbersDensity.error_term_improvement_of_RH` takes
`RiemannHypothesis` as a hypothesis; in this lab that hypothesis is supplied only by the grh-lean
(Alpöge) development, so the result is never "unconditional".

The statement after the hypothesis is formal-conjectures' `error_term_improvement`
(`FormalConjectures/Wikipedia/PowerfulNumbersDensity.lean`, commit `ea8e3e19`) token for token, with
`Q`, `A`, `B` the abbreviations of `PowerfulFC.Main` (also FC's, token for token). We take `δ = 1/294`,
so `1/6 − δ = 8/49`.

Proof (assembly of BG4, R1, R2). Let `s = x^{1/7}`, `E = ⌊s⌋₊`, `N = ⌊x⌋₊`, and suppose
`|M(n)| ≤ C n^a` with `0 ≤ a ≤ 9/14` (under RH, `a = 3/5`, `SquarefreeRH.exists_mert_le` at `ε = 1/10`).

1. `Q(x) = ∑_{d ≤ N} μ(d) S(N/d⁶)` (`BG1.card_powerful_eq_sum_moebius`); R1 (`abs_sum_sub_small_le`) cuts the
   sum to `d ≤ E` at cost `6C/(1−a/3) N^{1/2} (E+1)^{a−3} ≤ K x^{1/2+(a−3)/7}`.
2. For `d ≤ E`, `x/d⁶ ≥ 1`, so `S⌊x/d⁶⌋ = ζ(3/2)√x d^{-3} + ζ(2/3) x^{1/3} d^{-2} + E(x/d⁶)`, and
   `∑_{d ≤ E} |E(x/d⁶)| ≤ C' x^{1/7} · 7 E^{1/7} ≤ 7C' x^{8/49}` (BG4 `abs_E_le`, `sum_rpow_le`).
3. R2 (`abs_tail_three_le`, `abs_tail_two_le`): the main-term defects are
   `≤ |ζ(3/2)| C (3/(3−a)+2) √x E^{a−3}` and `≤ |ζ(2/3)| C (2/(2−a)+2) x^{1/3} E^{a−2}`, and `E ≥ s/2`
   turns them into `K x^{1/2+(a−3)/7}` and `K x^{1/3+(a−2)/7}`.
4. `a ≤ 9/14` makes both exponents `≤ 8/49` (`1/2 + (9/14−3)/7 = 8/49`, `1/3 + (9/14−2)/7 = 41/294 < 8/49`; at `a = 3/5` they are `11/70` and `2/15`).
-/

open Finset Real ArithmeticFunction
open scoped ArithmeticFunction.Moebius

noncomputable section

namespace PowerfulFC.ETI

open PowerfulFC.BG1 (S)
open PowerfulFC.BG4 (E f f_zero)
open LeanClassics.SquarefreeRH (mert)

/-- `x^e ≤ x^{8/49}` for `x ≥ 1`, `e ≤ 8/49`. -/
lemma rpow_le_849 {x e : ℝ} (hx : 1 ≤ x) (he : e ≤ 8 / 49) : x ^ e ≤ x ^ ((8 : ℝ) / 49) :=
  Real.rpow_le_rpow_of_exponent_le hx he

/-- `E^{z} ≤ 2^{-z} s^{z}` for `z ≤ 0`, `s/2 ≤ E`, `0 < s`. -/
lemma floor_rpow_le {s z : ℝ} (hs : 0 < s) {D : ℕ} (hD : s / 2 ≤ D) (hz : z ≤ 0) :
    (D : ℝ) ^ z ≤ s ^ z / (2 : ℝ) ^ z := by
  have h := Real.rpow_le_rpow_of_nonpos (by positivity : 0 < s / 2) hD hz
  rwa [Real.div_rpow hs.le (by norm_num)] at h

/-- **R3, the assembly under a Mertens bound.** If `|M(n)| ≤ C n^a` for all `n` with `0 ≤ a ≤ 9/14`, there is
`K` with `|Q(x) − A x^{1/2} − B x^{1/3}| ≤ K x^{8/49}` for `x ≥ 1`. -/
theorem abs_Q_sub_le_of_mert {C a : ℝ} (hC : 0 ≤ C) (ha0 : 0 ≤ a) (ha : a ≤ 9 / 14)
    (hM : ∀ n : ℕ, |mert n| ≤ C * (n : ℝ) ^ a) : ∃ K : ℝ, ∀ x : ℝ, 1 ≤ x →
    |(PowerfulNumbersDensity.Q x : ℝ) - PowerfulNumbersDensity.A * x ^ ((1 : ℝ) / 2)
      - PowerfulNumbersDensity.B * x ^ ((1 : ℝ) / 3)| ≤ K * x ^ ((8 : ℝ) / 49) := by
  obtain ⟨C', hC'0, hC'⟩ := PowerfulFC.BG4.abs_E_le
  set a3 := (riemannZeta (3 / 2)).re
  set b2 := (riemannZeta (2 / 3)).re
  set K1 := 6 * C / (1 - a / 3)
  set K3 := |a3| * (C * (3 / (3 - a) + 2)) / (2 : ℝ) ^ (a - 3)
  set K2 := |b2| * (C * (2 / (2 - a) + 2)) / (2 : ℝ) ^ (a - 2)
  have hK1 : 0 ≤ K1 := div_nonneg (by positivity) (by linarith)
  have hK3 : 0 ≤ K3 := div_nonneg (mul_nonneg (abs_nonneg _)
    (mul_nonneg hC (by have : 0 < 3 - a := (by linarith); positivity))) (by positivity)
  have hK2 : 0 ≤ K2 := div_nonneg (mul_nonneg (abs_nonneg _)
    (mul_nonneg hC (by have : 0 < 2 - a := (by linarith); positivity))) (by positivity)
  refine ⟨K1 + 7 * C' + K3 + K2, fun x hx => ?_⟩
  have hx0 : 0 ≤ x := by linarith
  set s := x ^ ((1 : ℝ) / 7) with hs
  have hs1 : 1 ≤ s := Real.one_le_rpow hx (by norm_num)
  have hs0 : 0 < s := by linarith
  have hsx : s ≤ x := Real.rpow_le_self_of_one_le hx (by norm_num)
  have hs6 : s ^ 6 ≤ x := by
    have : s ^ 6 = x ^ ((6 : ℝ) / 7) := by
      rw [hs, ← Real.rpow_natCast, ← Real.rpow_mul hx0]; norm_num
    rw [this]; exact Real.rpow_le_self_of_one_le hx (by norm_num)
  have hspow : ∀ z : ℝ, s ^ z = x ^ (z / 7) := by
    intro z; rw [hs, ← Real.rpow_mul hx0]; congr 1; ring
  set D := ⌊s⌋₊ with hD
  have hD1 : 1 ≤ D := Nat.le_floor (by exact_mod_cast hs1)
  have hDs : (D : ℝ) ≤ s := Nat.floor_le hs0.le
  have hsD : s < D + 1 := Nat.lt_floor_add_one s
  have hD1R : (1 : ℝ) ≤ D := by exact_mod_cast hD1
  have hD0 : (0 : ℝ) < D := by linarith
  have hD2 : s / 2 ≤ D := by linarith
  set N := ⌊x⌋₊ with hN
  have hNx : (N : ℝ) ≤ x := Nat.floor_le hx0
  have hDN : D ≤ N := Nat.floor_le_floor hsx
  -- Step 1: Q as a Möbius sum over `d ≤ N`, then R1 cuts to `d ≤ D`
  have hQ : (PowerfulNumbersDensity.Q x : ℝ) = ∑ d ∈ Icc 1 N, (μ d : ℝ) * S (N / d ^ 6) := by
    have h := congrArg (Int.cast : ℤ → ℝ) (PowerfulFC.BG1.card_powerful_eq_sum_moebius N)
    push_cast at h
    rw [PowerfulFC.Q_eq_card hx0, ← hN]
    exact_mod_cast h
  have hR1 := abs_sum_sub_small_le hC ha0 (by linarith) hM N D hDN
  set L := ∑ d ∈ Icc 1 D, (μ d : ℝ) * S (N / d ^ 6)
  have hR1' : |(PowerfulNumbersDensity.Q x : ℝ) - L| ≤ K1 * x ^ ((1 : ℝ) / 2 + (a - 3) / 7) := by
    rw [hQ]
    refine hR1.trans ?_
    have hN12 : (N : ℝ) ^ ((1 : ℝ) / 2) ≤ x ^ ((1 : ℝ) / 2) :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) hNx (by norm_num)
    have hE3 : ((D : ℝ) + 1) ^ (a - 3) ≤ s ^ (a - 3) :=
      Real.rpow_le_rpow_of_nonpos hs0 hsD.le (by linarith)
    rw [Real.rpow_add' hx0 (by linarith), ← hspow]
    calc K1 * (N : ℝ) ^ ((1 : ℝ) / 2) * ((D : ℝ) + 1) ^ (a - 3)
        ≤ K1 * x ^ ((1 : ℝ) / 2) * s ^ (a - 3) := by gcongr
      _ = _ := by ring
  -- Step 2: the small-`d` sum, termwise
  set F : ℕ → ℝ := fun d => (μ d : ℝ) * (S ⌊x / (d : ℝ) ^ 6⌋₊ : ℝ) with hF
  have hF0 : F 0 = 0 := by simp [hF]
  have hLF : L = ∑ d ∈ range (D + 1), F d := by
    have h1 : L = ∑ d ∈ Icc 1 D, F d := by
      refine sum_congr rfl fun d _ => ?_
      simp only [hF, hN]
      congr 3
      rw [← Nat.floor_div_natCast]; push_cast; rfl
    have h2 : ∑ d ∈ range (D + 1), F d = ∑ d ∈ Icc 1 D, F d := by
      refine (sum_subset (fun d hd => ?_) fun d hd hd' => ?_).symm
      · simp only [mem_Icc] at hd; simp only [mem_range]; omega
      · simp only [mem_range] at hd; simp only [mem_Icc, not_and, not_le] at hd'
        have : d = 0 := by by_contra h; exact absurd (hd' (by omega)) (by omega)
        rw [this, hF0]
    rw [h1, h2]
  have hterm : ∀ d ∈ range (D + 1), F d =
      a3 * √x * f 3 d + b2 * x ^ ((1 : ℝ) / 3) * f 2 d + (μ d : ℝ) * E (x / (d : ℝ) ^ 6) := by
    intro d _
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · rw [hF0]; simp [f]
    have hdR : (0 : ℝ) ≤ d := d.cast_nonneg
    simp only [hF, E, f]
    rw [PowerfulFC.BG4.sqrt_div_six x d hdR, PowerfulFC.BG4.cbrt_div_six hx0 d hdR]
    ring
  set P3 := ∑ n ∈ range (D + 1), f 3 n
  set P2 := ∑ n ∈ range (D + 1), f 2 n
  set I3 := ((riemannZeta 3).re)⁻¹
  set I2 := ((riemannZeta 2).re)⁻¹
  set ER := ∑ d ∈ range (D + 1), (μ d : ℝ) * E (x / (d : ℝ) ^ 6)
  have hA : PowerfulNumbersDensity.A = a3 * I3 := by rw [PowerfulNumbersDensity.A, div_eq_mul_inv]
  have hB : PowerfulNumbersDensity.B = b2 * I2 := by rw [PowerfulNumbersDensity.B, div_eq_mul_inv]
  have hdec : (PowerfulNumbersDensity.Q x : ℝ) - PowerfulNumbersDensity.A * x ^ ((1 : ℝ) / 2)
      - PowerfulNumbersDensity.B * x ^ ((1 : ℝ) / 3)
      = ((PowerfulNumbersDensity.Q x : ℝ) - L) + ER - a3 * √x * (I3 - P3)
        - b2 * x ^ ((1 : ℝ) / 3) * (I2 - P2) := by
    have hL' : L = a3 * √x * P3 + b2 * x ^ ((1 : ℝ) / 3) * P2 + ER := by
      rw [hLF, sum_congr rfl hterm, sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum]
    rw [hL', hA, hB, ← Real.sqrt_eq_rpow]
    ring
  -- the error sum, `≤ 7 C' x^{8/49}`
  have hER : |ER| ≤ 7 * C' * x ^ ((8 : ℝ) / 49) := by
    have hER' : ER = ∑ i ∈ range D, (μ (i + 1) : ℝ) * E (x / ((i + 1 : ℕ) : ℝ) ^ 6) := by
      simp only [ER]; rw [sum_range_succ']; simp
    rw [hER']
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have hb : ∀ i ∈ range D, |(μ (i + 1) : ℝ) * E (x / ((i + 1 : ℕ) : ℝ) ^ 6)|
        ≤ C' * x ^ ((1 : ℝ) / 7) * ((i + 1 : ℕ) : ℝ) ^ (-(6 / 7 : ℝ)) := by
      intro i hi
      have hdD : i + 1 ≤ D := by simp only [mem_range] at hi; omega
      have hdR : (0 : ℝ) < ((i + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos i
      have hy : 1 ≤ x / ((i + 1 : ℕ) : ℝ) ^ 6 := by
        rw [le_div_iff₀ (by positivity), one_mul]
        have : ((i + 1 : ℕ) : ℝ) ≤ s := le_trans (by exact_mod_cast hdD) hDs
        exact (pow_le_pow_left₀ hdR.le this 6).trans hs6
      rw [abs_mul]
      have hmu : |(μ (i + 1) : ℝ)| ≤ 1 := by exact_mod_cast abs_moebius_le_one
      have hE := hC' _ hy
      rw [PowerfulFC.BG4.rpow_seven_div_six hx0 hdR] at hE
      calc |(μ (i + 1) : ℝ)| * |E (x / ((i + 1 : ℕ) : ℝ) ^ 6)|
          ≤ 1 * |E (x / ((i + 1 : ℕ) : ℝ) ^ 6)| := mul_le_mul_of_nonneg_right hmu (abs_nonneg _)
        _ ≤ C' * (x ^ ((1 : ℝ) / 7) * ((i + 1 : ℕ) : ℝ) ^ (-(6 / 7 : ℝ))) := by rw [one_mul]; exact hE
        _ = _ := by ring
    refine (sum_le_sum hb).trans ?_
    rw [← mul_sum]
    have hS := PowerfulFC.BG4.sum_rpow_le D
    have hDs7 : (D : ℝ) ^ ((1 : ℝ) / 7) ≤ s ^ ((1 : ℝ) / 7) :=
      Real.rpow_le_rpow hD0.le hDs (by norm_num)
    have hss : x ^ ((1 : ℝ) / 7) * s ^ ((1 : ℝ) / 7) = x ^ ((8 : ℝ) / 49) := by
      rw [hspow, ← Real.rpow_add' hx0 (by norm_num)]; norm_num
    have hx7 : 0 ≤ x ^ ((1 : ℝ) / 7) := by positivity
    calc C' * x ^ ((1 : ℝ) / 7) * ∑ i ∈ range D, ((i + 1 : ℕ) : ℝ) ^ (-(6 / 7 : ℝ))
        ≤ C' * x ^ ((1 : ℝ) / 7) * (7 * s ^ ((1 : ℝ) / 7)) :=
          mul_le_mul_of_nonneg_left (hS.trans (by linarith)) (by positivity)
      _ = 7 * C' * (x ^ ((1 : ℝ) / 7) * s ^ ((1 : ℝ) / 7)) := by ring
      _ = 7 * C' * x ^ ((8 : ℝ) / 49) := by rw [hss]
  -- Step 3: the two tails (R2)
  have h3 := abs_tail_three_le hC (by linarith) hM hD1
  have h2 := abs_tail_two_le hC (by linarith) hM hD1
  have hT3 : |a3 * √x * (I3 - P3)| ≤ K3 * x ^ ((1 : ℝ) / 2 + (a - 3) / 7) := by
    have hE3 := floor_rpow_le hs0 hD2 (by linarith : a - 3 ≤ 0)
    rw [abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg x), Real.rpow_add' hx0 (by linarith),
      ← hspow, ← Real.sqrt_eq_rpow]
    calc |a3| * √x * |I3 - P3| ≤ |a3| * √x * (C * (3 / (3 - a) + 2) * (D : ℝ) ^ (a - 3)) := by gcongr
      _ ≤ |a3| * √x * (C * (3 / (3 - a) + 2) * (s ^ (a - 3) / (2 : ℝ) ^ (a - 3))) := by
          gcongr
          exact mul_nonneg hC (by have : 0 < 3 - a := (by linarith); positivity)
      _ = K3 * (√x * s ^ (a - 3)) := by simp only [K3]; ring
  have hT2 : |b2 * x ^ ((1 : ℝ) / 3) * (I2 - P2)| ≤ K2 * x ^ ((1 : ℝ) / 3 + (a - 2) / 7) := by
    have hE2 := floor_rpow_le hs0 hD2 (by linarith : a - 2 ≤ 0)
    rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ x ^ ((1 : ℝ) / 3)),
      Real.rpow_add' hx0 (by linarith), ← hspow]
    calc |b2| * x ^ ((1 : ℝ) / 3) * |I2 - P2|
        ≤ |b2| * x ^ ((1 : ℝ) / 3) * (C * (2 / (2 - a) + 2) * (D : ℝ) ^ (a - 2)) := by gcongr
      _ ≤ |b2| * x ^ ((1 : ℝ) / 3) * (C * (2 / (2 - a) + 2) * (s ^ (a - 2) / (2 : ℝ) ^ (a - 2))) := by
          gcongr
          exact mul_nonneg hC (by have : 0 < 2 - a := (by linarith); positivity)
      _ = K2 * (x ^ ((1 : ℝ) / 3) * s ^ (a - 2)) := by simp only [K2]; ring
  -- Step 4: all exponents `≤ 8/49`
  have e1 := rpow_le_849 hx (e := (1 : ℝ) / 2 + (a - 3) / 7) (by linarith)
  have e2 := rpow_le_849 hx (e := (1 : ℝ) / 3 + (a - 2) / 7) (by linarith)
  have q1 := mul_le_mul_of_nonneg_left e1 hK1
  have q3 := mul_le_mul_of_nonneg_left e1 hK3
  have q2 := mul_le_mul_of_nonneg_left e2 hK2
  rw [hdec]
  calc |((PowerfulNumbersDensity.Q x : ℝ) - L) + ER - a3 * √x * (I3 - P3)
        - b2 * x ^ ((1 : ℝ) / 3) * (I2 - P2)|
      ≤ |(PowerfulNumbersDensity.Q x : ℝ) - L| + |ER| + |a3 * √x * (I3 - P3)|
        + |b2 * x ^ ((1 : ℝ) / 3) * (I2 - P2)| := by
        have t1 := abs_sub (((PowerfulNumbersDensity.Q x : ℝ) - L) + ER - a3 * √x * (I3 - P3))
          (b2 * x ^ ((1 : ℝ) / 3) * (I2 - P2))
        have t2 := abs_sub (((PowerfulNumbersDensity.Q x : ℝ) - L) + ER) (a3 * √x * (I3 - P3))
        have t3 := abs_add_le ((PowerfulNumbersDensity.Q x : ℝ) - L) ER
        linarith
    _ ≤ (K1 + 7 * C' + K3 + K2) * x ^ ((8 : ℝ) / 49) := by nlinarith

end PowerfulFC.ETI

namespace PowerfulNumbersDensity

open Filter Asymptotics Real

/--
**RESTS_ON_GRH.** Formal-conjectures' `error_term_improvement`, word for word after the hypothesis
`RiemannHypothesis` (supplied in this lab only by grh-lean): there is `δ > 0` (here `δ = 1/294`) with
$$Q(x) = \frac{\zeta(3/2)}{\zeta(3)} x^{1/2} + \frac{\zeta(2/3)}{\zeta(2)} x^{1/3} + O(x^{1/6 - \delta}).$$
-/
theorem error_term_improvement_of_RH (hRH : RiemannHypothesis) :
    ∃ δ > (0 : ℝ),
      (fun x : ℝ => (Q x : ℝ) - A * x ^ ((1 : ℝ) / 2) - B * x ^ ((1 : ℝ) / 3)) =O[atTop]
        fun x => x ^ ((1 : ℝ) / 6 - δ) := by
  obtain ⟨C, hC, hM⟩ := LeanClassics.SquarefreeRH.exists_mert_le hRH (ε := 1 / 10) (by norm_num)
  obtain ⟨K, hK⟩ := PowerfulFC.ETI.abs_Q_sub_le_of_mert hC (by norm_num) (by norm_num) hM
  refine ⟨1 / 294, by norm_num, IsBigO.of_bound K (eventually_atTop.2 ⟨1, fun x hx => ?_⟩)⟩
  have hx0 : 0 ≤ x := by linarith
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hx0 _),
    show (1 : ℝ) / 6 - 1 / 294 = 8 / 49 by norm_num]
  exact hK x hx

end PowerfulNumbersDensity
