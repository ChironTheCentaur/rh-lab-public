import HardyOmegaFC.Plancherel
import HardyOmegaFC.Chi
import HardyOmegaFC.FourthMoment

/-!
# Rung D4: dyadic glue, `LowerBoundD` proved

For `0 < ε ≤ 1/8` write `f ε t = ‖ζ(1/4+ε+it)² / (1/4+ε+it)‖²`.

* Item 1 (`pointwise_ge`): for `t ≥ 2`, `t^{−4(1/4+ε)} / (2K⁴) · ‖ζ((3/4−ε) − it)‖⁴ ≤ f ε t` (D2 at
  `s = 1/4+ε+it`, `1 − s = (3/4−ε) − it`).
* Item 2 (`block_ge`): for `T ≥ 80⁴`, `∫_T^{2T} f ε ≥ (2T)^{−4(1/4+ε)} · T / (32 K⁴)` (item 1, the monotone
  bound `t^{−a} ≥ (2T)^{−a}` on `[T, 2T]`, and D3 at `σ = 3/4 − ε ∈ [5/8, 3/4]`).
* Item 3 (`eps_mul_integral_ge`, `lowerBoundD`): blocks `[T₀2^j, T₀2^{j+1}]`, `T₀ = 80⁴`, `j < M = ⌈1/ε⌉₊`.
  Every block is `≥ B^{−4ε} / (64 K⁴)` with `B = T₀ 2^M`, and `B^{4ε} ≤ T₀^{1/2} · 2^5 = 6400 · 32`, so the
  `M ≥ 1/ε` blocks give `ε ∫_ℝ f ε ≥ c := 1 / (6400 · 32 · 64 · K⁴)`. No geometric series.
-/

open Filter Asymptotics Real Complex MeasureTheory Set Topology
open scoped Interval

noncomputable section

namespace DirichletDivisorProblem.HardyD4

open DirichletDivisorProblem.HardyD2 (K K_pos norm_zeta_sq_div_sq_ge)
open DirichletDivisorProblem.HardyD3 (fourth_moment_ge_neg)

/-- The integrand of `LowerBoundD`. -/
def f (ε t : ℝ) : ℝ := ‖riemannZeta (1 / 4 + (ε : ℂ) + t * I) ^ 2 / (1 / 4 + (ε : ℂ) + t * I)‖ ^ 2

lemma f_nonneg (ε t : ℝ) : 0 ≤ f ε t := by unfold f; positivity

lemma continuous_f {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1 / 4) : Continuous (f ε) := by
  rw [continuous_iff_continuousAt]
  intro t
  obtain ⟨h0, h1⟩ := DirichletDivisorProblem.HardyD1.line_ne (t := t) hε hε'
  have hl : ContinuousAt (fun t : ℝ => (1 / 4 + (ε : ℂ) + t * I)) t := by fun_prop
  have hz : ContinuousAt riemannZeta (1 / 4 + (ε : ℂ) + t * I) :=
    (differentiableAt_riemannZeta h1).continuousAt
  have hzc : ContinuousAt (fun t : ℝ => riemannZeta (1 / 4 + (ε : ℂ) + t * I)) t :=
    ContinuousAt.comp (g := riemannZeta) (f := fun t : ℝ => (1 / 4 + (ε : ℂ) + t * I)) hz hl
  unfold f
  exact (((hzc.pow 2).div hl h0).norm).pow 2

/-- **Item 1.** Pointwise lower bound on `Re s = 1/4 + ε`, `t ≥ 2`. -/
theorem pointwise_ge {ε t : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 8) (ht : 2 ≤ t) :
    t ^ (-4 * (1 / 4 + ε)) / (2 * K ^ 4) * ‖riemannZeta (((3 / 4 - ε : ℝ) : ℂ) - t * I)‖ ^ 4 ≤ f ε t := by
  set s : ℂ := 1 / 4 + (ε : ℂ) + t * I with hs
  have hre : s.re = 1 / 4 + ε := by simp [hs]
  have him : s.im = t := by simp [hs]
  have h1s : 1 - s = (((3 / 4 - ε : ℝ) : ℂ) - t * I) := by rw [hs]; push_cast; ring
  have h := norm_zeta_sq_div_sq_ge (s := s) (by rw [hre]; linarith) (by rw [hre]; linarith)
    (by rw [him, abs_of_nonneg (by linarith)]; exact ht)
  rw [hre, him, abs_of_nonneg (by linarith), h1s] at h
  exact h

/-- **Item 2.** One block `[T, 2T]`, `T ≥ 80⁴`. -/
theorem block_ge {ε T : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 8) (hT : (80 : ℝ) ^ 4 ≤ T) :
    (2 * T) ^ (-4 * (1 / 4 + ε)) * T / (32 * K ^ 4) ≤ ∫ t in T..2 * T, f ε t := by
  have hT0 : 0 < T := lt_of_lt_of_le (by norm_num) hT
  have hTT : T ≤ 2 * T := by linarith
  have hT2 : 2 ≤ T := le_trans (by norm_num) hT
  set σ : ℝ := 3 / 4 - ε with hσ
  set a : ℝ := -4 * (1 / 4 + ε) with ha
  have ha0 : a ≤ 0 := by rw [ha]; linarith
  set g : ℝ → ℝ := fun t => ‖riemannZeta ((σ : ℂ) - t * I)‖ ^ 4 with hg
  have hD3 : T / 16 ≤ ∫ t in T..2 * T, g t :=
    fourth_moment_ge_neg (by rw [hσ]; linarith) (by rw [hσ]; linarith) hT
  have hgc : ContinuousOn g (uIcc T (2 * T)) := by
    have hc := DirichletDivisorProblem.HardyD3.continuousOn_zeta_line σ hT0 hTT
    have e : g = fun t : ℝ => ‖riemannZeta ((σ : ℂ) + t * I)‖ ^ 4 := by
      funext t; rw [hg]; exact congrArg (· ^ 4) (DirichletDivisorProblem.HardyD3.norm_zeta_neg σ t)
    rw [e]; exact (hc.norm).pow 4
  have hgi : IntervalIntegrable g volume T (2 * T) := hgc.intervalIntegrable
  have hfi : IntervalIntegrable (f ε) volume T (2 * T) :=
    (continuous_f hε (by linarith)).intervalIntegrable _ _
  set C : ℝ := (2 * T) ^ a / (2 * K ^ 4) with hC
  have hC0 : 0 ≤ C := by rw [hC]; have := K_pos; positivity
  have hmono : ∫ t in T..2 * T, C * g t ≤ ∫ t in T..2 * T, f ε t := by
    apply intervalIntegral.integral_mono_on hTT (hgi.const_mul C) hfi
    intro t ht
    have ht0 : 0 < t := lt_of_lt_of_le hT0 ht.1
    have hp : (2 * T) ^ a ≤ t ^ a := Real.rpow_le_rpow_of_nonpos ht0 ht.2 ha0
    have h1 := pointwise_ge hε hε' (le_trans hT2 ht.1)
    have hK : 0 < 2 * K ^ 4 := by have := K_pos; positivity
    calc C * g t = (2 * T) ^ a / (2 * K ^ 4) * ‖riemannZeta (((3 / 4 - ε : ℝ) : ℂ) - t * I)‖ ^ 4 := by
            rw [hC, hg]
      _ ≤ t ^ a / (2 * K ^ 4) * ‖riemannZeta (((3 / 4 - ε : ℝ) : ℂ) - t * I)‖ ^ 4 := by
            gcongr
      _ ≤ f ε t := h1
  rw [intervalIntegral.integral_const_mul] at hmono
  have hK4 : 0 < K ^ 4 := pow_pos K_pos 4
  calc (2 * T) ^ a * T / (32 * K ^ 4) = C * (T / 16) := by rw [hC]; field_simp; ring
    _ ≤ C * ∫ t in T..2 * T, g t := mul_le_mul_of_nonneg_left hD3 hC0
    _ ≤ _ := hmono

/-- `T₀ = 80⁴`, the start of the first block. -/
def T₀ : ℝ := (80 : ℝ) ^ 4

lemma T₀_pos : 0 < T₀ := by unfold T₀; norm_num

/-- `T₀^{4ε} ≤ 6400` for `0 ≤ ε ≤ 1/8`. -/
lemma T₀_rpow_le {ε : ℝ} (_hε : 0 ≤ ε) (hε' : ε ≤ 1 / 8) : T₀ ^ (4 * ε) ≤ 6400 := by
  have h1 : T₀ ^ (4 * ε) ≤ T₀ ^ ((1 : ℝ) / 2) :=
    Real.rpow_le_rpow_of_exponent_le (by unfold T₀; norm_num) (by linarith)
  have h2 : T₀ ^ ((1 : ℝ) / 2) = 6400 := by
    unfold T₀
    rw [show ((80 : ℝ) ^ 4) = (6400 : ℝ) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast,
      ← Real.rpow_mul (by norm_num)]
    norm_num
  linarith

/-- `(2^M)^{4ε} ≤ 32` when `M ε ≤ 1 + ε` and `ε ≤ 1/8`. -/
lemma two_pow_rpow_le {ε : ℝ} (_hε : 0 ≤ ε) (hε' : ε ≤ 1 / 8) {M : ℕ} (hM : (M : ℝ) * ε ≤ 1 + ε) :
    ((2 : ℝ) ^ M) ^ (4 * ε) ≤ 32 := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  calc (2 : ℝ) ^ ((M : ℝ) * (4 * ε)) ≤ (2 : ℝ) ^ (5 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith)
    _ = 32 := by norm_num

/-- The constant of `LowerBoundD`. -/
def c : ℝ := 1 / (6400 * 32 * 64 * K ^ 4)

lemma c_pos : 0 < c := by unfold c; have := K_pos; positivity

/-- **Item 3.** `ε ∫_ℝ f ε ≥ c` for `0 < ε ≤ 1/8`, when `f ε` is integrable. -/
theorem eps_mul_integral_ge {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 8) (hint : Integrable (f ε)) :
    c ≤ ε * ∫ t, f ε t := by
  set M : ℕ := ⌈1 / ε⌉₊ with hM
  have hM1 : 1 / ε ≤ M := Nat.le_ceil _
  have hM2 : (M : ℝ) < 1 / ε + 1 := Nat.ceil_lt_add_one (by positivity)
  have hMε : 1 ≤ (M : ℝ) * ε := by
    have := mul_le_mul_of_nonneg_right hM1 hε.le
    rwa [one_div, inv_mul_cancel₀ hε.ne'] at this
  have hMε' : (M : ℝ) * ε ≤ 1 + ε := by
    have := mul_le_mul_of_nonneg_right hM2.le hε.le
    rwa [add_mul, one_div, inv_mul_cancel₀ hε.ne', one_mul] at this
  set a : ℕ → ℝ := fun j => T₀ * 2 ^ j with ha
  set B : ℝ := T₀ * 2 ^ M with hB
  have hB0 : 0 < B := by rw [hB]; have := T₀_pos; positivity
  have hK4 : 0 < K ^ 4 := pow_pos K_pos 4
  -- `B^{−4ε} ≥ 1/(6400·32)`
  have hBpow : B ^ (4 * ε) ≤ 6400 * 32 := by
    rw [hB, Real.mul_rpow T₀_pos.le (by positivity)]
    exact mul_le_mul (T₀_rpow_le hε.le hε') (two_pow_rpow_le hε.le hε' hMε') (by positivity)
      (by norm_num)
  -- every block is `≥ c'`
  set c' : ℝ := 1 / (6400 * 32 * 64 * K ^ 4) with hc'
  have hblock : ∀ j < M, c' ≤ ∫ t in a j..a (j + 1), f ε t := by
    intro j hj
    have haj : (80 : ℝ) ^ 4 ≤ a j := by
      rw [ha]; show T₀ ≤ T₀ * 2 ^ j
      exact le_mul_of_one_le_right T₀_pos.le (one_le_pow₀ (by norm_num))
    have haj0 : 0 < a j := lt_of_lt_of_le (by norm_num) haj
    have hsucc : a (j + 1) = 2 * a j := by rw [ha]; simp only; rw [pow_succ]; ring
    have h := block_ge hε hε' haj
    rw [← hsucc] at h
    -- `(2 a_j)^{−1−4ε} a_j = (2a_j)^{−4ε}/2 ≥ B^{−4ε}/2`
    have hle : a (j + 1) ≤ B := by
      rw [ha, hB]; exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hj) T₀_pos.le
    have hs0 : 0 < a (j + 1) := by rw [hsucc]; linarith
    have hsplit : a (j + 1) ^ (-4 * (1 / 4 + ε)) * a j = (a (j + 1) ^ (4 * ε))⁻¹ / 2 := by
      rw [show -4 * (1 / 4 + ε) = -(4 * ε) + (-1) by ring, Real.rpow_add hs0, Real.rpow_neg hs0.le,
        Real.rpow_neg_one, hsucc]
      field_simp
    have hpow : a (j + 1) ^ (4 * ε) ≤ 6400 * 32 :=
      le_trans (Real.rpow_le_rpow hs0.le hle (by linarith)) hBpow
    have hpos : 0 < a (j + 1) ^ (4 * ε) := Real.rpow_pos_of_pos hs0 _
    rw [hsplit] at h
    refine le_trans ?_ h
    rw [hc', div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    rw [one_mul]
    have : (a (j + 1) ^ (4 * ε))⁻¹ * (6400 * 32) ≥ 1 := by
      rw [ge_iff_le, ← div_eq_inv_mul, le_div_iff₀ hpos, one_mul]; exact hpow
    nlinarith
  -- glue the blocks
  have hcont := continuous_f hε (by linarith)
  have hsum := intervalIntegral.sum_integral_adjacent_intervals (μ := volume) (f := f ε) (a := a) (n := M)
    (fun k _ => hcont.intervalIntegrable _ _)
  have hge : (M : ℝ) * c' ≤ ∫ t in a 0..a M, f ε t := by
    rw [← hsum]
    have := Finset.sum_le_sum (s := Finset.range M) (fun j hj => hblock j (Finset.mem_range.mp hj))
    simpa using this
  have ha0M : a 0 ≤ a M := by
    rw [ha]; exact mul_le_mul_of_nonneg_left (one_le_pow₀ (by norm_num)) T₀_pos.le |>.trans_eq' (by simp)
  have hR : (∫ t in a 0..a M, f ε t) ≤ ∫ t, f ε t := by
    rw [intervalIntegral.integral_of_le ha0M]
    exact setIntegral_le_integral hint (Eventually.of_forall (f_nonneg ε))
  have hc'0 : 0 < c' := by rw [hc']; positivity
  calc c = c' := rfl
    _ ≤ ε * ((M : ℝ) * c') := by nlinarith
    _ ≤ ε * ∫ t, f ε t := mul_le_mul_of_nonneg_left (hge.trans hR) hε.le

/-- **D4.** `LowerBoundD` holds, with `c = 1/(6400·32·64·K⁴)`, no hypothesis. -/
theorem lowerBoundD : DirichletDivisorProblem.HardyD1.LowerBoundD := by
  refine ⟨c, c_pos, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 8 by norm_num)] with ε hε hint
  exact eps_mul_integral_ge hε.1 hε.2.le hint

end DirichletDivisorProblem.HardyD4
