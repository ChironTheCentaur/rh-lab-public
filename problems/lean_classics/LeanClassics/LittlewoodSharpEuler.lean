/-
# Littlewood's sharp constants on the 1-line, part 3: truncated Euler factors

`R_bounds`: with `R = Re ∑_{n ≤ Y} Λ(n)/(log n · n^{1+it})` and `Y ≥ 1`,
`R ≤ ∑_{p ≤ Y} −log(1 − 1/p) + 2(1 + log Y)/√Y` and `−R ≤ ∑_{p ≤ Y} log(1 + 1/p) + 2(1 + log Y)/√Y`.
Unconditional and elementary.

Proof. Regroup by prime powers (`sum_vonMangoldt_div_log`: `Λ(p^k)/log p^k = 1/k`), so
`R = Re ∑_{p ≤ Y} ∑_{k ≤ log_p Y} z_p^k/k`, `z_p = p^{−1−it}`. Each inner sum is `−log(1 − z_p)` up to
`2 p^{−(K+1)} ≤ 2/(p √Y)` (Mathlib's `Complex.norm_log_sub_logTaylor_le`), and
`Re(−log(1 − z_p)) = −log |1 − z_p| ∈ [−log(1 + 1/p), −log(1 − 1/p)]`; finally `∑_{p ≤ Y} 1/p ≤ 1 + log Y`.
-/
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Data.Nat.Prime.Int

open Complex Real Finset
open scoped ArithmeticFunction.vonMangoldt

noncomputable section

namespace LeanClassics.LittlewoodSharp

/-- `((p^k : ℕ) : ℂ)^s = ((p : ℂ)^s)^k`. -/
lemma natCast_pow_cpow (p k : ℕ) (s : ℂ) : (((p ^ k : ℕ) : ℂ)) ^ s = ((p : ℂ) ^ s) ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, Nat.cast_mul, natCast_mul_natCast_cpow, ih, pow_succ]

/-- Regrouping a sum against `Λ(n)/log n` by prime powers. -/
lemma sum_vonMangoldt_div_log (f : ℕ → ℂ) (Y : ℕ) :
    ∑ n ∈ range (Y + 1), ((Λ n / Real.log n : ℝ) : ℂ) * f n =
      ∑ p ∈ (range (Y + 1)).filter Nat.Prime,
        ∑ k ∈ Icc 1 (Nat.log p Y), (1 / (k : ℂ)) * f (p ^ k) := by
  rw [Finset.sum_sigma']
  symm
  refine Finset.sum_bij_ne_zero (fun x _ _ => x.1 ^ x.2) ?_ ?_ ?_ ?_
  · intro x hx _
    simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_range, Finset.mem_Icc] at hx
    rw [Finset.mem_range, Nat.lt_succ_iff]
    refine Nat.pow_le_of_le_log ?_ hx.2.2
    rintro rfl
    simp at hx; omega
  · intro x hx _ y hy _ h
    simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_range, Finset.mem_Icc] at hx hy
    obtain ⟨h1, h2⟩ := Nat.Prime.pow_inj' hx.1.2 hy.1.2 (by omega) (by omega) h
    exact Sigma.ext h1 (heq_of_eq h2)
  · intro n hn hne
    have hΛ : Λ n ≠ 0 := by
      intro h; apply hne; simp [h]
    have hpp : IsPrimePow n := ArithmeticFunction.vonMangoldt_ne_zero_iff.mp hΛ
    obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff _).mp hpp
    rw [Finset.mem_range, Nat.lt_succ_iff] at hn
    refine ⟨⟨p, k⟩, ?_, ?_, rfl⟩
    · simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
      have hp1 : 1 < p := hp.one_lt
      have hpY : p ≤ Y := le_trans (Nat.le_self_pow (by omega) p) hn
      exact ⟨⟨by omega, hp⟩, hk, Nat.le_log_of_pow_le hp1 hn⟩
    · have hk0 : k ≠ 0 := by omega
      have hlp : Real.log p ≠ 0 := (Real.log_pos (by exact_mod_cast hp.one_lt)).ne'
      have e : ((Λ (p ^ k) / Real.log ((p ^ k : ℕ) : ℝ) : ℝ) : ℂ) = 1 / (k : ℂ) := by
        rw [ArithmeticFunction.vonMangoldt_apply_pow hk0, ArithmeticFunction.vonMangoldt_apply_prime hp,
          Nat.cast_pow, Real.log_pow]
        have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk0
        rw [show Real.log p / (k * Real.log p) = 1 / k by field_simp]
        push_cast; ring
      rw [e] at hne
      simpa using hne
  · intro x hx _
    simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_range, Finset.mem_Icc] at hx
    have hp := hx.1.2
    have hk0 : x.2 ≠ 0 := by omega
    have hlp : Real.log x.1 ≠ 0 := (Real.log_pos (by exact_mod_cast hp.one_lt)).ne'
    have e : ((Λ (x.1 ^ x.2) / Real.log ((x.1 ^ x.2 : ℕ) : ℝ) : ℝ) : ℂ) = 1 / (x.2 : ℂ) := by
      rw [ArithmeticFunction.vonMangoldt_apply_pow hk0, ArithmeticFunction.vonMangoldt_apply_prime hp,
        Nat.cast_pow, Real.log_pow]
      have hk' : (x.2 : ℝ) ≠ 0 := by exact_mod_cast hk0
      rw [show Real.log x.1 / (x.2 * Real.log x.1) = 1 / x.2 by field_simp]
      push_cast; ring
    rw [e]

/-- Truncated `−log(1 − z)`: `‖∑_{k=1}^K z^k/k + log(1 − z)‖ ≤ 2‖z‖^{K+1}` for `‖z‖ ≤ 1/2`. -/
lemma norm_sum_add_log_le {z : ℂ} (hz : ‖z‖ ≤ 1 / 2) (K : ℕ) :
    ‖(∑ k ∈ Icc 1 K, (1 / (k : ℂ)) * z ^ k) + Complex.log (1 - z)‖ ≤ 2 * ‖z‖ ^ (K + 1) := by
  have hz' : ‖-z‖ < 1 := by rw [norm_neg]; linarith
  have h := Complex.norm_log_sub_logTaylor_le K hz'
  have e1 : Complex.logTaylor (K + 1) (-z) = -∑ k ∈ Icc 1 K, (1 / (k : ℂ)) * z ^ k := by
    unfold Complex.logTaylor
    rw [Finset.range_eq_Ico, ← Finset.sum_neg_distrib]
    rw [show Finset.Ico 0 (K + 1) = insert 0 (Finset.Icc 1 K) by
      ext j; simp; omega, Finset.sum_insert (by simp)]
    simp only [CharP.cast_eq_zero, div_zero, zero_add]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [neg_pow z j, ← mul_assoc, ← pow_add, Odd.neg_one_pow ⟨j, by ring⟩]
    ring
  rw [show (1 : ℂ) + -z = 1 - z by ring, e1, sub_neg_eq_add, add_comm, norm_neg] at h
  refine h.trans ?_
  have h0 : 0 ≤ ‖z‖ ^ (K + 1) := by positivity
  have h1 : (1 - ‖z‖)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
  have hK : (1 : ℝ) ≤ K + 1 := by linarith [(Nat.cast_nonneg K : (0 : ℝ) ≤ K)]
  calc ‖z‖ ^ (K + 1) * (1 - ‖z‖)⁻¹ / (K + 1) ≤ ‖z‖ ^ (K + 1) * (1 - ‖z‖)⁻¹ := by
        apply div_le_self (mul_nonneg h0 (inv_nonneg.mpr (by linarith))) hK
    _ ≤ ‖z‖ ^ (K + 1) * 2 := mul_le_mul_of_nonneg_left h1 h0
    _ = _ := by ring

/-- Per prime: the truncated `−log(1 − p^{−s})` on `Re s = 1`, bounded both ways. -/
lemma re_sum_bounds {p : ℕ} (hp : p.Prime) (t : ℝ) (K : ℕ) :
    (∑ k ∈ Icc 1 K, (1 / (k : ℂ)) * ((p : ℂ) ^ (-(1 + t * I))) ^ k).re ≤
        -Real.log (1 - 1 / p) + 2 * (1 / (p : ℝ)) ^ (K + 1) ∧
      -(∑ k ∈ Icc 1 K, (1 / (k : ℂ)) * ((p : ℂ) ^ (-(1 + t * I))) ^ k).re ≤
        Real.log (1 + 1 / p) + 2 * (1 / (p : ℝ)) ^ (K + 1) := by
  set z : ℂ := (p : ℂ) ^ (-(1 + t * I)) with hz
  have hp0 : 0 < p := hp.pos
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hzn : ‖z‖ = 1 / p := by
    rw [hz, Complex.norm_natCast_cpow_of_pos hp0]
    simp [Real.rpow_neg_one]
  have hz2 : ‖z‖ ≤ 1 / 2 := by rw [hzn]; exact one_div_le_one_div_of_le (by norm_num) hp2
  have h := norm_sum_add_log_le hz2 K
  set S := ∑ k ∈ Icc 1 K, (1 / (k : ℂ)) * z ^ k
  have hre : |S.re + Real.log ‖1 - z‖| ≤ 2 * (1 / (p : ℝ)) ^ (K + 1) := by
    rw [← hzn, ← Complex.log_re, ← Complex.add_re]
    exact (Complex.abs_re_le_norm _).trans h
  have hpinv : 1 / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
  have hlo : 1 - 1 / (p : ℝ) ≤ ‖1 - z‖ := by
    have := norm_sub_norm_le (1 : ℂ) z; rw [norm_one, hzn] at this; linarith
  have hhi : ‖1 - z‖ ≤ 1 + 1 / (p : ℝ) := by
    have := norm_sub_le (1 : ℂ) z; rw [norm_one, hzn] at this; linarith
  have l1 : Real.log (1 - 1 / p) ≤ Real.log ‖1 - z‖ := Real.log_le_log (by linarith) hlo
  have l2 : Real.log ‖1 - z‖ ≤ Real.log (1 + 1 / p) := Real.log_le_log (by linarith) hhi
  constructor <;> linarith [(abs_le.mp hre).1, (abs_le.mp hre).2]

/-- `p^{−(K+1)} ≤ 1/(p √Y)` for `K = log_p Y`, `p ≤ Y` prime. -/
lemma tail_le {p Y : ℕ} (hp : p.Prime) (hpY : p ≤ Y) :
    (1 / (p : ℝ)) ^ (Nat.log p Y + 1) ≤ 1 / (p * Real.sqrt Y) := by
  set K := Nat.log p Y
  have hp1 : 1 < p := hp.one_lt
  have hK : 1 ≤ K := Nat.le_log_of_pow_le hp1 (by simpa using hpY)
  have hY : Y < p ^ (K + 1) := Nat.lt_pow_succ_log_self hp1 Y
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp.pos
  set q : ℝ := (p : ℝ) ^ (K + 1) with hq
  have hq0 : 0 < q := by positivity
  have hqY : (Y : ℝ) ≤ q := by rw [hq]; exact_mod_cast hY.le
  have hqp : (p : ℝ) ^ 2 ≤ q := by
    rw [hq]; exact pow_le_pow_right₀ (by exact_mod_cast hp1.le) (by omega)
  have hsq : (p : ℝ) * Real.sqrt Y ≤ q := by
    have h1 : ((p : ℝ) * Real.sqrt Y) ^ 2 ≤ q ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg Y)]
      nlinarith [Nat.cast_nonneg (α := ℝ) Y]
    exact (pow_le_pow_iff_left₀ (by positivity) hq0.le two_ne_zero).mp h1
  have hpos : 0 < (p : ℝ) * Real.sqrt Y := by
    have : 0 < Real.sqrt Y := Real.sqrt_pos.mpr (by exact_mod_cast (lt_of_lt_of_le hp.pos hpY))
    positivity
  rw [div_pow, one_pow, ← hq]
  exact one_div_le_one_div_of_le hpos hsq

/-- `∑_{p ≤ Y} 1/p ≤ 1 + log Y`. -/
lemma sum_inv_primes_le (Y : ℕ) :
    ∑ p ∈ Nat.primesBelow (Y + 1), (1 / (p : ℝ)) ≤ 1 + Real.log Y := by
  have h1 : ∑ p ∈ Nat.primesBelow (Y + 1), (1 / (p : ℝ)) ≤ ∑ n ∈ Icc 1 Y, (1 / (n : ℝ)) := by
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun p hp => ?_) (fun _ _ _ => by positivity)
    simp only [Nat.primesBelow, Finset.mem_filter, Finset.mem_range] at hp
    simp only [Finset.mem_Icc]
    exact ⟨hp.2.one_lt.le, by omega⟩
  have h2 : ∑ n ∈ Icc 1 Y, (1 / (n : ℝ)) = (harmonic Y : ℝ) := by
    rw [harmonic_eq_sum_Icc]; push_cast; simp [one_div]
  rw [h2] at h1
  exact h1.trans (harmonic_le_one_add_log Y)

/-- The prime-power sum `R = Re ∑_{n ≤ Y} Λ(n)/(log n · n^{1+it})`, bounded both ways by Euler
factors. -/
lemma R_bounds (t : ℝ) {Y : ℕ} (hY : 1 ≤ Y) :
    (∑ n ∈ range (Y + 1), ((Λ n / Real.log n : ℝ) : ℂ) * (n : ℂ) ^ (-(1 + t * I))).re ≤
        ∑ p ∈ Nat.primesBelow (Y + 1), -Real.log (1 - 1 / p) +
          2 * (1 + Real.log Y) / Real.sqrt Y ∧
      -(∑ n ∈ range (Y + 1), ((Λ n / Real.log n : ℝ) : ℂ) * (n : ℂ) ^ (-(1 + t * I))).re ≤
        ∑ p ∈ Nat.primesBelow (Y + 1), Real.log (1 + 1 / p) +
          2 * (1 + Real.log Y) / Real.sqrt Y := by
  rw [sum_vonMangoldt_div_log (fun n => (n : ℂ) ^ (-(1 + t * I))) Y]
  simp_rw [natCast_pow_cpow]
  have hsY : 0 < Real.sqrt Y := Real.sqrt_pos.mpr (by exact_mod_cast hY)
  have htail : ∑ p ∈ Nat.primesBelow (Y + 1), 2 * (1 / (p : ℝ)) ^ (Nat.log p Y + 1) ≤
      2 * (1 + Real.log Y) / Real.sqrt Y := by
    calc ∑ p ∈ Nat.primesBelow (Y + 1), 2 * (1 / (p : ℝ)) ^ (Nat.log p Y + 1)
        ≤ ∑ p ∈ Nat.primesBelow (Y + 1), 2 / Real.sqrt Y * (1 / (p : ℝ)) := by
          refine Finset.sum_le_sum fun p hp => ?_
          simp only [Nat.primesBelow, Finset.mem_filter, Finset.mem_range] at hp
          have := tail_le (Y := Y) hp.2 (by omega)
          calc 2 * (1 / (p : ℝ)) ^ (Nat.log p Y + 1) ≤ 2 * (1 / (p * Real.sqrt Y)) := by
                linarith
            _ = _ := by field_simp
      _ = 2 / Real.sqrt Y * ∑ p ∈ Nat.primesBelow (Y + 1), (1 / (p : ℝ)) := by
          rw [Finset.mul_sum]
      _ ≤ 2 / Real.sqrt Y * (1 + Real.log Y) :=
          mul_le_mul_of_nonneg_left (sum_inv_primes_le Y) (by positivity)
      _ = _ := by ring
  have hfilt : (range (Y + 1)).filter Nat.Prime = Nat.primesBelow (Y + 1) := rfl
  rw [hfilt, Complex.re_sum]
  constructor
  · calc ∑ p ∈ Nat.primesBelow (Y + 1),
          (∑ k ∈ Icc 1 (Nat.log p Y), (1 / (k : ℂ)) * ((p : ℂ) ^ (-(1 + t * I))) ^ k).re
        ≤ ∑ p ∈ Nat.primesBelow (Y + 1),
            (-Real.log (1 - 1 / p) + 2 * (1 / (p : ℝ)) ^ (Nat.log p Y + 1)) :=
          Finset.sum_le_sum fun p hp =>
            (re_sum_bounds (Finset.mem_filter.mp hp).2 t _).1
      _ = _ := Finset.sum_add_distrib
      _ ≤ _ := by linarith
  · rw [← Finset.sum_neg_distrib]
    calc ∑ p ∈ Nat.primesBelow (Y + 1),
          -(∑ k ∈ Icc 1 (Nat.log p Y), (1 / (k : ℂ)) * ((p : ℂ) ^ (-(1 + t * I))) ^ k).re
        ≤ ∑ p ∈ Nat.primesBelow (Y + 1),
            (Real.log (1 + 1 / p) + 2 * (1 / (p : ℝ)) ^ (Nat.log p Y + 1)) :=
          Finset.sum_le_sum fun p hp =>
            (re_sum_bounds (Finset.mem_filter.mp hp).2 t _).2
      _ = _ := Finset.sum_add_distrib
      _ ≤ _ := by linarith

end LeanClassics.LittlewoodSharp
