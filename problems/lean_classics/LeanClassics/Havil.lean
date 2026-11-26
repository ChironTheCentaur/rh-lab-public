import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Complex.RealDeriv

/-!
# Sondow's counterexample to Havil's conjecture

Map node `rh:thm:sondow-havil-counterexample` (Sondow, arXiv:0706.2840, Elem. Math. 2012). Havil's conjecture: if
`∑ (-1)^n n^{-a} cos(b ln n) = 0` and `∑ (-1)^n n^{-a} sin(b ln n) = 0` for real `a`, `b`, then `a = 1/2`.
Sondow: `a = 1`, `b = 2π/ln 2` is a counterexample.

Here both series are read as limits of their partial sums `∑_{n=1}^{N}`. The proof is Sondow's, elementary, with no
`ζ`: with `s = 1 + b i` and `2^{1-s} = 1`, the alternating sum up to `2N` equals `-∑_{N<n≤2N} n^{-s}`, and that block
is `O(1/N)` because it is a Riemann sum of `x^{-s}` whose integral `(N^{-ib} - (2N)^{-ib})/(ib)` vanishes. The
integral is replaced by the telescoping sum of `n^{-ib}`, with a second-derivative bound per step.

* `tendsto_alternating_cpow`: for every integer `k ≠ 0` and `s = 1 + (2πk/ln 2) i`, `∑_{n=1}^{N} (-1)^n n^{-s} → 0`;
* `havil_sums`: the cosine and sine sums with `a = 1`, `b = 2πk/ln 2` both tend to `0`;
* `not_havilConjecture`: Havil's conjecture, as stated, is false.

Not covered: Sondow's last claim (the conjecture with conclusion "`a = 1/2` or `a = 1`" is equivalent to RH).
-/

open Complex Filter Topology Finset

namespace LeanClassics.Havil

/-- **Havil's conjecture** (as quoted by Sondow), with each series read as the limit of its partial sums. -/
def HavilConjecture : Prop :=
  ∀ a b : ℝ,
    Tendsto (fun N : ℕ => ∑ n ∈ Icc 1 N, (-1 : ℝ) ^ n / (n : ℝ) ^ a * Real.cos (b * Real.log n)) atTop (𝓝 0) →
    Tendsto (fun N : ℕ => ∑ n ∈ Icc 1 N, (-1 : ℝ) ^ n / (n : ℝ) ^ a * Real.sin (b * Real.log n)) atTop (𝓝 0) →
    a = 1 / 2

/-- Derivative of `x ↦ x^c` along the positive reals. -/
lemma hasDerivAt_ofReal_cpow' (c : ℂ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun y : ℝ => (y : ℂ) ^ c) (c * (x : ℂ) ^ (c - 1)) x := by
  have h : (x : ℂ) ∈ slitPlane := ofReal_mem_slitPlane.2 hx
  exact (hasStrictDerivAt_cpow_const h).hasDerivAt.comp_ofReal

/-- `‖x^c‖ = x^{Re c}` for `x > 0`. -/
lemma norm_ofReal_cpow {x : ℝ} (hx : 0 < x) (c : ℂ) : ‖(x : ℂ) ^ c‖ = x ^ c.re :=
  norm_cpow_eq_rpow_re_of_pos hx c

/-- First-order step: for `Re w = 0` and `n ≥ 1`,
`‖x^{w-1} - n^{w-1}‖ ≤ ‖w-1‖ (x - n) / n^2` on `[n, n+1]`. -/
lemma norm_cpow_sub_le {w : ℂ} (hw : w.re = 0) {n : ℝ} (hn : 1 ≤ n) {x : ℝ} (hx : x ∈ Set.Icc n (n + 1)) :
    ‖(x : ℂ) ^ (w - 1) - (n : ℂ) ^ (w - 1)‖ ≤ ‖w - 1‖ / n ^ 2 * (x - n) := by
  refine norm_image_sub_le_of_norm_deriv_le_segment' (f := fun y : ℝ => (y : ℂ) ^ (w - 1))
    (f' := fun y => (w - 1) * (y : ℂ) ^ (w - 1 - 1)) (fun y hy => ?_) (fun y hy => ?_) x hx
  · exact (hasDerivAt_ofReal_cpow' _ (by linarith [hy.1])).hasDerivWithinAt
  · have hy0 : 0 < y := by linarith [hy.1]
    rw [norm_mul, norm_ofReal_cpow hy0]
    have hre : (w - 1 - 1).re = -2 := by simp [hw]; norm_num
    rw [hre, div_eq_mul_inv, Real.rpow_neg hy0.le, Real.rpow_two]
    gcongr
    all_goals linarith [hy.1]

/-- Second-order step: for `Re w = 0` and `n ≥ 1`,
`‖(n+1)^w - n^w - w n^{w-1}‖ ≤ ‖w‖ ‖w-1‖ / n^2`. -/
lemma norm_step_le {w : ℂ} (hw : w.re = 0) {n : ℝ} (hn : 1 ≤ n) :
    ‖((n + 1 : ℝ) : ℂ) ^ w - (n : ℂ) ^ w - w * (n : ℂ) ^ (w - 1)‖ ≤ ‖w‖ * ‖w - 1‖ / n ^ 2 := by
  have key := norm_image_sub_le_of_norm_deriv_le_segment' (a := n) (b := n + 1)
    (f := fun y : ℝ => (y : ℂ) ^ w - (y : ℂ) * (w * (n : ℂ) ^ (w - 1)))
    (f' := fun y => w * (y : ℂ) ^ (w - 1) - w * (n : ℂ) ^ (w - 1)) (C := ‖w‖ * ‖w - 1‖ / n ^ 2)
    (fun y hy => ?_) (fun y hy => ?_) (n + 1) ⟨by linarith, le_rfl⟩
  · have e : ((n + 1 : ℝ) : ℂ) ^ w - ((n + 1 : ℝ) : ℂ) * (w * (n : ℂ) ^ (w - 1)) -
        ((n : ℂ) ^ w - (n : ℂ) * (w * (n : ℂ) ^ (w - 1))) =
        ((n + 1 : ℝ) : ℂ) ^ w - (n : ℂ) ^ w - w * (n : ℂ) ^ (w - 1) := by push_cast; ring
    rw [← e]; exact key.trans (le_of_eq (by ring))
  · have hy0 : 0 < y := by linarith [hy.1]
    have h1 := hasDerivAt_ofReal_cpow' w hy0
    have h2 : HasDerivAt (fun y : ℝ => (y : ℂ) * (w * (n : ℂ) ^ (w - 1))) (1 * (w * (n : ℂ) ^ (w - 1))) y :=
      ((hasDerivAt_id y).ofReal_comp).mul_const _
    exact ((h1.sub h2).hasDerivWithinAt).congr_deriv (by ring)
  · have hy' : y ∈ Set.Icc n (n + 1) := Set.Ico_subset_Icc_self hy
    rw [← mul_sub, norm_mul, mul_div_assoc]
    gcongr
    calc ‖(y : ℂ) ^ (w - 1) - (n : ℂ) ^ (w - 1)‖ ≤ ‖w - 1‖ / n ^ 2 * (y - n) := norm_cpow_sub_le hw hn hy'
      _ ≤ ‖w - 1‖ / n ^ 2 * 1 := by gcongr; linarith [hy.2]
      _ = ‖w - 1‖ / n ^ 2 := mul_one _

/-- The block `∑_{N ≤ n < 2N} n^{w-1}` is `O(1/N)` when `2^w = 1`, `Re w = 0`, `w ≠ 0`. -/
lemma norm_block_le {w : ℂ} (hw : w.re = 0) (hw0 : w ≠ 0) (h2 : (2 : ℂ) ^ w = 1) {N : ℕ} (hN : 1 ≤ N) :
    ‖∑ n ∈ Ico N (2 * N), ((n : ℝ) : ℂ) ^ (w - 1)‖ ≤ ‖w - 1‖ / N := by
  set f : ℕ → ℂ := fun n => ((n : ℝ) : ℂ) ^ w
  have htel : ∑ n ∈ Ico N (2 * N), (f (n + 1) - f n) = 0 := by
    have ht := Finset.sum_range_sub (fun i => f (N + i)) (2 * N - N)
    simp only [← add_assoc] at ht
    rw [Finset.sum_Ico_eq_sum_range, ht]
    simp only [f]
    have : (N + (2 * N - N) : ℕ) = 2 * N := by omega
    have h2N : (((2 * N : ℕ) : ℝ) : ℂ) ^ w = (2 : ℂ) ^ w * (((N : ℕ) : ℝ) : ℂ) ^ w := by
      rw [show (((2 * N : ℕ) : ℝ) : ℂ) = ((2 : ℝ) : ℂ) * ((N : ℝ) : ℂ) by push_cast; ring,
        mul_cpow_ofReal_nonneg (by norm_num) (Nat.cast_nonneg N)]
      push_cast; rfl
    rw [this, Nat.add_zero, h2N, h2, one_mul, sub_self]
  have hsplit : ∑ n ∈ Ico N (2 * N), ((n : ℝ) : ℂ) ^ (w - 1) =
      -(1 / w) * ∑ n ∈ Ico N (2 * N), (f (n + 1) - f n - w * ((n : ℝ) : ℂ) ^ (w - 1)) := by
    rw [Finset.sum_sub_distrib, htel, zero_sub, ← Finset.mul_sum]
    field_simp
  rw [hsplit, norm_mul, norm_neg, norm_div, norm_one]
  have hw' : 0 < ‖w‖ := norm_pos_iff.2 hw0
  have hb : ∀ n ∈ Ico N (2 * N), ‖f (n + 1) - f n - w * ((n : ℝ) : ℂ) ^ (w - 1)‖ ≤ ‖w‖ * ‖w - 1‖ / N ^ 2 := by
    intro n hn
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast le_trans hN (Finset.mem_Ico.1 hn).1
    have hNn : (N : ℝ) ≤ n := by exact_mod_cast (Finset.mem_Ico.1 hn).1
    have := norm_step_le hw hn1
    simp only [f]
    push_cast at this ⊢
    refine this.trans ?_
    gcongr
  calc 1 / ‖w‖ * ‖∑ n ∈ Ico N (2 * N), (f (n + 1) - f n - w * ((n : ℝ) : ℂ) ^ (w - 1))‖
      ≤ 1 / ‖w‖ * ∑ n ∈ Ico N (2 * N), ‖w‖ * ‖w - 1‖ / N ^ 2 := by
        gcongr; exact (norm_sum_le _ _).trans (Finset.sum_le_sum hb)
    _ = ‖w - 1‖ / N := by
        rw [Finset.sum_const, Nat.card_Ico, show 2 * N - N = N by omega, nsmul_eq_mul]
        have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
        field_simp

/-- `‖n^{w-1}‖ = 1/n` for `Re w = 0`, `n ≥ 1`. -/
lemma norm_term {w : ℂ} (hw : w.re = 0) {n : ℕ} (hn : 1 ≤ n) : ‖((n : ℝ) : ℂ) ^ (w - 1)‖ = 1 / n := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  rw [norm_ofReal_cpow hn0, show (w - 1).re = -1 by simp [hw], Real.rpow_neg_one, one_div]

/-- If `2^w = 1` then `2^{w-1} = 1/2`, so `(2m)^{w-1} = m^{w-1}/2`. -/
lemma cpow_two_mul {w : ℂ} (h2 : (2 : ℂ) ^ w = 1) (m : ℕ) :
    (((2 * m : ℕ) : ℝ) : ℂ) ^ (w - 1) = (((m : ℕ) : ℝ) : ℂ) ^ (w - 1) / 2 := by
  rw [show (((2 * m : ℕ) : ℝ) : ℂ) = ((2 : ℝ) : ℂ) * ((m : ℝ) : ℂ) by push_cast; ring,
    mul_cpow_ofReal_nonneg (by norm_num) (Nat.cast_nonneg m)]
  have : ((2 : ℝ) : ℂ) ^ (w - 1) = 1 / 2 := by
    rw [cpow_sub _ _ (by norm_num), cpow_one]; push_cast; rw [h2]
  rw [this]; ring

/-- The alternating partial sum `Z(N) = ∑_{n=1}^{N} (-1)^n n^{w-1}`. -/
noncomputable def Z (w : ℂ) (N : ℕ) : ℂ := ∑ n ∈ Ioc 0 N, (-1 : ℂ) ^ n * ((n : ℝ) : ℂ) ^ (w - 1)

/-- Sondow's identity: if `2^w = 1`, `Z(2N) = ∑_{n ≤ N} n^{w-1} - ∑_{n ≤ 2N} n^{w-1}`. -/
lemma Z_two_mul {w : ℂ} (h2 : (2 : ℂ) ^ w = 1) (N : ℕ) :
    Z w (2 * N) = ∑ n ∈ Ioc 0 N, ((n : ℝ) : ℂ) ^ (w - 1) - ∑ n ∈ Ioc 0 (2 * N), ((n : ℝ) : ℂ) ^ (w - 1) := by
  induction N with
  | zero => simp [Z]
  | succ N ih =>
    have e : 2 * (N + 1) = 2 * N + 1 + 1 := by ring
    rw [Z, e, Finset.sum_Ioc_succ_top (by omega), Finset.sum_Ioc_succ_top (by omega), ← Z, ih,
      Finset.sum_Ioc_succ_top (by omega), Finset.sum_Ioc_succ_top (by omega),
      Finset.sum_Ioc_succ_top (by omega)]
    have h := cpow_two_mul h2 (N + 1)
    rw [show 2 * (N + 1) = 2 * N + 1 + 1 by ring] at h
    have hodd : (-1 : ℂ) ^ (2 * N + 1) = -1 := by rw [pow_succ, pow_mul]; norm_num
    have heven : (-1 : ℂ) ^ (2 * N + 1 + 1) = 1 := by rw [show 2 * N + 1 + 1 = 2 * (N + 1) by ring, pow_mul]; norm_num
    rw [hodd, heven, h]
    ring

/-- `‖Z(2N)‖ ≤ (‖w-1‖ + 2)/N`. -/
lemma norm_Z_two_mul_le {w : ℂ} (hw : w.re = 0) (hw0 : w ≠ 0) (h2 : (2 : ℂ) ^ w = 1) {N : ℕ} (hN : 1 ≤ N) :
    ‖Z w (2 * N)‖ ≤ (‖w - 1‖ + 2) / N := by
  set a : ℕ → ℂ := fun n => ((n : ℝ) : ℂ) ^ (w - 1)
  have hcons := Finset.sum_Ioc_consecutive a (Nat.zero_le N) (show N ≤ 2 * N by omega)
  have hIoc : ∑ n ∈ Ioc N (2 * N), a n = ∑ n ∈ Ico N (2 * N), a n - a N + a (2 * N) := by
    rw [← Finset.Ico_add_one_add_one_eq_Ioc, Finset.sum_Ico_succ_top (by omega), Finset.sum_eq_sum_Ico_succ_bot (show N < 2 * N by omega)]
    ring
  have hZ : Z w (2 * N) = -(∑ n ∈ Ico N (2 * N), a n - a N + a (2 * N)) := by
    rw [Z_two_mul h2, ← hIoc, ← hcons]; ring
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have h1 : ‖a N‖ = 1 / N := norm_term hw hN
  have h3 : ‖a (2 * N)‖ ≤ 1 / N := by
    rw [norm_term hw (by omega)]; push_cast
    exact one_div_le_one_div_of_le hN0 (by linarith)
  rw [hZ, norm_neg]
  calc ‖∑ n ∈ Ico N (2 * N), a n - a N + a (2 * N)‖
      ≤ ‖∑ n ∈ Ico N (2 * N), a n‖ + ‖a N‖ + ‖a (2 * N)‖ := by
        refine (norm_add_le _ _).trans ?_; gcongr; exact norm_sub_le _ _
    _ ≤ ‖w - 1‖ / N + 1 / N + 1 / N := by
        gcongr
        · exact norm_block_le hw hw0 h2 hN
        · exact h1.le
    _ = (‖w - 1‖ + 2) / N := by ring

/-- `Z(N) → 0` when `Re w = 0`, `w ≠ 0`, `2^w = 1`. -/
theorem tendsto_Z {w : ℂ} (hw : w.re = 0) (hw0 : w ≠ 0) (h2 : (2 : ℂ) ^ w = 1) :
    Tendsto (Z w) atTop (𝓝 0) := by
  set C := ‖w - 1‖ + 3
  have hbound : ∀ M : ℕ, 2 ≤ M → ‖Z w M‖ ≤ C / ((M / 2 : ℕ) : ℝ) := by
    intro M hM
    set N := M / 2
    have hN : 1 ≤ N := by omega
    have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
    have hev := norm_Z_two_mul_le hw hw0 h2 hN
    rcases Nat.even_or_odd' M with ⟨K, hK | hK⟩
    · have : K = N := by omega
      rw [hK, this]
      exact hev.trans (by gcongr; linarith)
    · have : K = N := by omega
      rw [hK, this, Z, Finset.sum_Ioc_succ_top (by omega), ← Z]
      have ht : ‖(-1 : ℂ) ^ (2 * N + 1) * ((((2 * N + 1 : ℕ)) : ℝ) : ℂ) ^ (w - 1)‖ ≤ 1 / N := by
        rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_term hw (by omega)]
        push_cast
        exact one_div_le_one_div_of_le hN0 (by linarith)
      calc ‖Z w (2 * N) + (-1 : ℂ) ^ (2 * N + 1) * ((((2 * N + 1 : ℕ)) : ℝ) : ℂ) ^ (w - 1)‖
          ≤ (‖w - 1‖ + 2) / N + 1 / N := (norm_add_le _ _).trans (add_le_add hev ht)
        _ = C / N := by simp only [C]; ring
  have hlim : Tendsto (fun M : ℕ => C / ((M / 2 : ℕ) : ℝ)) atTop (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat C).comp (Nat.tendsto_div_const_atTop (by norm_num))
  exact squeeze_zero_norm' (Filter.eventually_atTop.2 ⟨2, hbound⟩) hlim

/-- `2^{-(2πk/ln 2) i} = 1`. -/
lemma two_cpow_eq_one (k : ℤ) : (2 : ℂ) ^ (-((2 * Real.pi * k / Real.log 2 : ℝ) * I)) = 1 := by
  have hl : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  rw [cpow_def_of_ne_zero (by norm_num), ← ofReal_ofNat, ← ofReal_log (by norm_num)]
  have : ((Real.log 2 : ℝ) : ℂ) * -((2 * Real.pi * k / Real.log 2 : ℝ) * I) = ((-k : ℤ) : ℂ) * (2 * Real.pi * I) := by
    have hl' : ((Real.log 2 : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 hl
    push_cast
    field_simp
  rw [this, exp_int_mul_two_pi_mul_I]

/-- **Sondow's counterexample, complex form.** For every integer `k ≠ 0` and `s = 1 + (2πk/ln 2) i`,
`∑_{n=1}^{N} (-1)^n n^{-s} → 0`. -/
theorem tendsto_alternating_cpow (k : ℤ) (hk : k ≠ 0) :
    Tendsto (fun N : ℕ => ∑ n ∈ Ioc 0 N,
      (-1 : ℂ) ^ n * ((n : ℝ) : ℂ) ^ (-(1 + (2 * Real.pi * k / Real.log 2 : ℝ) * I))) atTop (𝓝 0) := by
  set b : ℝ := 2 * Real.pi * k / Real.log 2
  have hb : b ≠ 0 := by
    have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
    simp only [b]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) (by exact_mod_cast hk)) hl.ne'
  have hw : (-((b : ℂ) * I)).re = 0 := by simp
  have hw0 : -((b : ℂ) * I) ≠ 0 := by
    simpa using hb
  have h := tendsto_Z hw hw0 (two_cpow_eq_one k)
  refine h.congr (fun N => ?_)
  simp only [Z]
  refine Finset.sum_congr rfl (fun n _ => ?_)
  congr 2
  ring

/-- `(-1)^n n^{-(1 + b i)}` has real part `(-1)^n/n · cos(b ln n)` and imaginary part `-(-1)^n/n · sin(b ln n)`. -/
lemma term_re_im (b : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    ((-1 : ℂ) ^ n * ((n : ℝ) : ℂ) ^ (-(1 + (b : ℂ) * I))).re = (-1 : ℝ) ^ n / (n : ℝ) ^ (1 : ℝ) * Real.cos (b * Real.log n) ∧
    ((-1 : ℂ) ^ n * ((n : ℝ) : ℂ) ^ (-(1 + (b : ℂ) * I))).im = -((-1 : ℝ) ^ n / (n : ℝ) ^ (1 : ℝ) * Real.sin (b * Real.log n)) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hc : ((n : ℝ) : ℂ) ^ (-(1 + (b : ℂ) * I)) =
      ((Real.exp (-Real.log n) : ℝ) : ℂ) * exp (((-(b * Real.log n)) : ℝ) * I) := by
    rw [cpow_def_of_ne_zero (by exact_mod_cast hn0.ne'), ← ofReal_log hn0.le, ofReal_exp, ← Complex.exp_add]
    congr 1
    push_cast; ring
  have hm : (-1 : ℂ) ^ n = (((-1 : ℝ) ^ n : ℝ) : ℂ) := by push_cast; rfl
  rw [hc, hm, Real.exp_neg, Real.exp_log hn0, Real.rpow_one, exp_mul_I]
  constructor
  · simp only [mul_re, ofReal_re, ofReal_im, add_re, add_im, cos_ofReal_re, sin_ofReal_re, mul_im,
      I_re, I_im, cos_ofReal_im, sin_ofReal_im]
    rw [Real.cos_neg]; ring
  · simp only [mul_re, mul_im, ofReal_re, ofReal_im, add_re, add_im, cos_ofReal_re, sin_ofReal_re,
      I_re, I_im, cos_ofReal_im, sin_ofReal_im]
    rw [Real.sin_neg]; ring

/-- **Sondow's counterexample, Havil's form.** With `a = 1` and `b = 2πk/ln 2` (`k ≠ 0` an integer), both Havil
sums tend to `0`. -/
theorem havil_sums (k : ℤ) (hk : k ≠ 0) :
    Tendsto (fun N : ℕ => ∑ n ∈ Icc 1 N, (-1 : ℝ) ^ n / (n : ℝ) ^ (1 : ℝ) *
      Real.cos (2 * Real.pi * k / Real.log 2 * Real.log n)) atTop (𝓝 0) ∧
    Tendsto (fun N : ℕ => ∑ n ∈ Icc 1 N, (-1 : ℝ) ^ n / (n : ℝ) ^ (1 : ℝ) *
      Real.sin (2 * Real.pi * k / Real.log 2 * Real.log n)) atTop (𝓝 0) := by
  have h := tendsto_alternating_cpow k hk
  have hIcc : ∀ N : ℕ, Icc 1 N = Ioc 0 N := fun N => by ext n; simp; omega
  constructor
  · have hre := (continuous_re.tendsto 0).comp h
    rw [zero_re] at hre
    refine hre.congr (fun N => ?_)
    simp only [Function.comp, re_sum, hIcc]
    refine Finset.sum_congr rfl (fun n hn => ?_)
    exact (term_re_im _ (Finset.mem_Ioc.1 hn).1).1
  · have him := ((continuous_im.tendsto 0).comp h).neg
    rw [zero_im, neg_zero] at him
    refine him.congr (fun N => ?_)
    simp only [Function.comp, im_sum, hIcc, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun n hn => ?_)
    rw [(term_re_im _ (Finset.mem_Ioc.1 hn).1).2, neg_neg]

/-- **Havil's conjecture is false** (Sondow): `a = 1`, `b = 2π/ln 2`. -/
theorem not_havilConjecture : ¬ HavilConjecture := by
  intro h
  obtain ⟨h1, h2⟩ := havil_sums 1 one_ne_zero
  have := h 1 _ (by simpa using h1) (by simpa using h2)
  norm_num at this

end LeanClassics.Havil
