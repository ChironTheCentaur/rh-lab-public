import PrimeNumberTheoremAnd.ZetaBounds
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# `ζ` has no zeros with `1/2 ≤ Re s < 1`, `|Im s| ≤ 8/5`

**`XiJensen3.riemannZeta_ne_zero_of_small`.** Proof from PNT+'s Euler–Maclaurin form with `N = 1`
(`Zeta0EqZeta`): for `0 < Re s`, `s ≠ 1`,
`ζ(s) = 1/2 + 1/(s − 1) + s J(s)`, `J(s) = ∫_1^∞ (⌊x⌋ + 1/2 − x) x^{−s−1} dx`.
On `[n, n+1]` the weight `n + 1/2 − x` has mean zero, so by the mean value theorem
`|∫_n^{n+1}| ≤ (1/12) sup |(x^{−s−1})'| ≤ |s + 1| / (12 n²)` (`Re s ≥ 0`), and
`|J(s)| ≤ |s + 1| π² / 72` (`norm_J_le`). If `ζ(s) = 0` then `(s + 1)/2 = −s(s − 1)J(s)`, so
`36 ≤ |s| |s − 1| π²`; but `|s|² |s − 1|² ≤ (1 + 64/25)(1/4 + 64/25) < 10.01` and `π < 3.15`.
-/

open Complex MeasureTheory Set Filter Topology

namespace XiJensen3

/-- `x ↦ x^{−(s+1)}` on the reals. -/
noncomputable def zf (s : ℂ) (x : ℝ) : ℂ := (x : ℂ) ^ (-(s + 1))

theorem hasDerivAt_zf (s : ℂ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (zf s) (-(s + 1) * (x : ℂ) ^ (-(s + 1) - 1)) x := by
  have h := (hasStrictDerivAt_cpow_const (c := -(s + 1))
    (Complex.ofReal_mem_slitPlane.mpr hx)).hasDerivAt
  exact h.comp_ofReal

theorem norm_deriv_zf_le (s : ℂ) (hσ : 0 ≤ s.re) {n : ℕ} (hn : 1 ≤ n) {y : ℝ} (hy : (n : ℝ) ≤ y) :
    ‖deriv (zf s) y‖ ≤ ‖s + 1‖ / (n : ℝ) ^ 2 := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hy0 : 0 < y := by linarith
  rw [(hasDerivAt_zf s hy0).deriv, norm_mul, norm_neg, norm_cpow_eq_rpow_re_of_pos hy0, div_eq_mul_inv]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  have hre : (-(s + 1) - 1).re = -s.re - 2 := by simp; ring
  rw [hre]
  calc y ^ (-s.re - 2) ≤ y ^ (-2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    _ = (y ^ 2)⁻¹ := by rw [Real.rpow_neg hy0.le]; norm_cast
    _ ≤ ((n : ℝ) ^ 2)⁻¹ := by
        apply inv_anti₀ (by positivity); exact pow_le_pow_left₀ (by positivity) hy 2

theorem continuousOn_zf (s : ℂ) {a b : ℝ} (ha : 0 < a) : ContinuousOn (zf s) (Icc a b) :=
  fun x hx => (hasDerivAt_zf s (by linarith [hx.1])).continuousAt.continuousWithinAt

/-- One piece: `|∫_n^{n+1} (n + 1/2 − x) x^{−s−1} dx| ≤ |s + 1| / (12 n²)`. -/
theorem norm_piece_le {n : ℕ} (hn : 1 ≤ n) {s : ℂ} (hσ : 0 ≤ s.re) :
    ‖∫ x in (n : ℝ)..(n + 1), ((n : ℂ) + 1 / 2 - x) * zf s x‖ ≤ ‖s + 1‖ / (12 * (n : ℝ) ^ 2) := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  set m : ℝ := n + 1 / 2
  set C : ℝ := ‖s + 1‖ / (n : ℝ) ^ 2
  have hle : (n : ℝ) ≤ n + 1 := by linarith
  have hcont : ContinuousOn (zf s) (uIcc (n : ℝ) (n + 1)) := by
    rw [uIcc_of_le hle]; exact continuousOn_zf s hn0
  have hw : Continuous fun x : ℝ => ((n : ℂ) + 1 / 2 - x) := by fun_prop
  have hi1 : IntervalIntegrable (fun x : ℝ => ((n : ℂ) + 1 / 2 - x) * (zf s x - zf s m))
      volume (n : ℝ) (n + 1) :=
    (hw.continuousOn.mul (hcont.sub continuousOn_const)).intervalIntegrable
  have hi2 : IntervalIntegrable (fun x : ℝ => ((n : ℂ) + 1 / 2 - x) * zf s m) volume (n : ℝ) (n + 1) :=
    (hw.continuousOn.mul continuousOn_const).intervalIntegrable
  have hsplit : (∫ x in (n : ℝ)..(n + 1), ((n : ℂ) + 1 / 2 - x) * zf s x) =
      (∫ x in (n : ℝ)..(n + 1), ((n : ℂ) + 1 / 2 - x) * (zf s x - zf s m)) +
        ∫ x in (n : ℝ)..(n + 1), ((n : ℂ) + 1 / 2 - x) * zf s m := by
    rw [← intervalIntegral.integral_add hi1 hi2]
    congr 1; funext x; ring
  have hzero : (∫ x in (n : ℝ)..(n + 1), ((n : ℂ) + 1 / 2 - x) * zf s m) = 0 := by
    rw [intervalIntegral.integral_mul_const]
    have : (∫ x in (n : ℝ)..(n + 1), ((n : ℂ) + 1 / 2 - x)) =
        ((∫ x in (n : ℝ)..(n + 1), (m - x) : ℝ) : ℂ) := by
      rw [← intervalIntegral.integral_ofReal]; congr 1; funext x; push_cast [m]; ring
    rw [this, intervalIntegral.integral_sub intervalIntegrable_const intervalIntegral.intervalIntegrable_id,
      intervalIntegral.integral_const, integral_id]
    simp only [m, smul_eq_mul]
    push_cast
    ring_nf
  rw [hsplit, hzero, add_zero]
  -- the mean value bound
  have hpt : ∀ x ∈ Ioc (n : ℝ) (n + 1),
      ‖((n : ℂ) + 1 / 2 - x) * (zf s x - zf s m)‖ ≤ C * (x - m) ^ 2 := by
    intro x hx
    have hxI : x ∈ Icc (n : ℝ) (n + 1) := Ioc_subset_Icc_self hx
    have hmI : m ∈ Icc (n : ℝ) (n + 1) := ⟨by simp [m], by simp only [m]; linarith⟩
    have hmv := (convex_Icc (n : ℝ) (n + 1)).norm_image_sub_le_of_norm_deriv_le
      (f := zf s) (C := C)
      (fun y hy => (hasDerivAt_zf s (by linarith [hy.1])).differentiableAt)
      (fun y hy => norm_deriv_zf_le s hσ hn hy.1) hmI hxI
    have hw' : ‖((n : ℂ) + 1 / 2 - x)‖ = |m - x| := by
      rw [show ((n : ℂ) + 1 / 2 - x) = ((m - x : ℝ) : ℂ) by push_cast [m]; ring, Complex.norm_real,
        Real.norm_eq_abs]
    rw [norm_mul, hw']
    rw [Real.norm_eq_abs] at hmv
    have hC : 0 ≤ C := by positivity
    calc |m - x| * ‖zf s x - zf s m‖ ≤ |m - x| * (C * |x - m|) :=
          mul_le_mul_of_nonneg_left hmv (abs_nonneg _)
      _ = C * (x - m) ^ 2 := by rw [abs_sub_comm, ← mul_assoc, mul_comm _ C, mul_assoc, ← sq,
          sq_abs]
  calc ‖∫ x in (n : ℝ)..(n + 1), ((n : ℂ) + 1 / 2 - x) * (zf s x - zf s m)‖
      ≤ ∫ x in (n : ℝ)..(n + 1), C * (x - m) ^ 2 :=
        intervalIntegral.norm_integral_le_of_norm_le hle (ae_of_all _ hpt)
          (by apply Continuous.intervalIntegrable; fun_prop)
    _ = ‖s + 1‖ / (12 * (n : ℝ) ^ 2) := by
        rw [intervalIntegral.integral_const_mul,
          intervalIntegral.integral_comp_sub_right (fun x => x ^ 2) m, integral_pow]
        simp only [m, C]
        field_simp
        ring

/-- On `(n, n+1)` the floor is `n`. -/
theorem piece_floor (n : ℕ) (s : ℂ) :
    (∫ x in (n : ℝ)..(n + 1), ((⌊x⌋ : ℂ) + 1 / 2 - x) * (x : ℂ) ^ (-(s + 1))) =
      ∫ x in (n : ℝ)..(n + 1), ((n : ℂ) + 1 / 2 - x) * zf s x := by
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp (measure_singleton ((n : ℝ) + 1))] with x hx hxI
  rw [uIoc_of_le (by linarith)] at hxI
  have hx' : x < (n : ℝ) + 1 := lt_of_le_of_ne hxI.2 (by simpa using hx)
  have hfl : ⌊x⌋ = (n : ℤ) := by
    rw [Int.floor_eq_iff]; exact ⟨by exact_mod_cast hxI.1.le, by exact_mod_cast hx'⟩
  rw [hfl, zf]; push_cast; rfl

/-- `|J(s)| ≤ |s + 1| π² / 72` for `Re s > 0`. -/
theorem norm_J_le {s : ℂ} (hσ : 0 < s.re) :
    ‖∫ x in Ioi (1 : ℝ), ((⌊x⌋ : ℂ) + 1 / 2 - x) * (x : ℂ) ^ (-(s + 1))‖ ≤
      ‖s + 1‖ * (Real.pi ^ 2 / 72) := by
  set g : ℝ → ℂ := fun x => ((⌊x⌋ : ℂ) + 1 / 2 - x) * (x : ℂ) ^ (-(s + 1))
  have hint : IntegrableOn g (Ioi 1) := by
    simpa [g] using integrableOn_of_Zeta0_fun (N := 1) one_pos hσ
  have htend := intervalIntegral_tendsto_integral_Ioi 1 hint
    (b := fun N : ℕ => (N : ℝ) + 1) (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  refine le_of_tendsto' htend.norm fun N => ?_
  have hII : ∀ k < N, IntervalIntegrable g volume ((k : ℝ) + 1) (((k + 1 : ℕ) : ℝ) + 1) := by
    intro k _
    have hle : (k : ℝ) + 1 ≤ ((k + 1 : ℕ) : ℝ) + 1 := by push_cast; linarith
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hle]
    refine hint.mono_set fun x hx => ?_
    simp only [mem_Ioi]; have := hx.1; have : (0 : ℝ) ≤ k := k.cast_nonneg; linarith
  have hsum := intervalIntegral.sum_integral_adjacent_intervals (a := fun k : ℕ => (k : ℝ) + 1) hII
  simp only [Nat.cast_zero, zero_add] at hsum
  rw [← hsum]
  have hpiece : ∀ k ∈ Finset.range N,
      ‖∫ x in ((k : ℝ) + 1)..(((k + 1 : ℕ) : ℝ) + 1), g x‖ ≤
        ‖s + 1‖ / 12 * (1 / ((k + 1 : ℕ) : ℝ) ^ 2) := by
    intro k _
    have h1 : ((k : ℝ) + 1) = ((k + 1 : ℕ) : ℝ) := by push_cast; ring
    rw [h1, piece_floor]
    calc _ ≤ ‖s + 1‖ / (12 * ((k + 1 : ℕ) : ℝ) ^ 2) := norm_piece_le (by omega) hσ.le
      _ = _ := by field_simp
  calc ‖∑ k ∈ Finset.range N, ∫ x in ((k : ℝ) + 1)..(((k + 1 : ℕ) : ℝ) + 1), g x‖
      ≤ ∑ k ∈ Finset.range N, ‖s + 1‖ / 12 * (1 / ((k + 1 : ℕ) : ℝ) ^ 2) :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum hpiece)
    _ = ‖s + 1‖ / 12 * ∑ k ∈ Finset.range N, (1 / ((k + 1 : ℕ) : ℝ) ^ 2) := by
        rw [Finset.mul_sum]
    _ ≤ ‖s + 1‖ / 12 * (Real.pi ^ 2 / 6) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have h := sum_le_hasSum (Finset.range (N + 1)) (fun i _ => by positivity) hasSum_zeta_two
        rw [Finset.sum_range_succ'] at h
        simpa using h
    _ = ‖s + 1‖ * (Real.pi ^ 2 / 72) := by ring

/-- **No zeros of `ζ` with `1/2 ≤ Re s < 1` and `|Im s| ≤ 8/5`.** -/
theorem riemannZeta_ne_zero_of_small {s : ℂ} (h1 : 1 / 2 ≤ s.re) (h2 : s.re < 1)
    (ht : |s.im| ≤ 8 / 5) : riemannZeta s ≠ 0 := by
  have hs1 : s ≠ 1 := by rintro rfl; simp at h2
  have hs0 : s ≠ 0 := by rintro rfl; simp at h1; linarith
  have hσ : 0 < s.re := by linarith
  set J := ∫ x in Ioi (1 : ℝ), ((⌊x⌋ : ℂ) + 1 / 2 - x) * (x : ℂ) ^ (-(s + 1))
  have hζ : riemannZeta s = 1 / 2 + 1 / (s - 1) + s * J := by
    rw [← Zeta0EqZeta one_pos hσ hs1, riemannZeta0_apply]
    have hsm1 : (1 : ℂ) - s ≠ 0 := sub_ne_zero.mpr (Ne.symm hs1)
    have hsm1' : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
    simp only [Finset.sum_range_succ, Finset.sum_range_one, Nat.cast_zero, Nat.cast_one,
      zero_cpow hs0, one_cpow, div_zero, zero_add, J]
    field_simp
    ring
  intro hz
  rw [hζ] at hz
  have hsm1 : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  have key : (s + 1) / 2 = -(s * (s - 1) * J) := by
    field_simp at hz ⊢
    linear_combination hz
  have hJ := norm_J_le hσ
  have hn : ‖s + 1‖ / 2 = ‖s‖ * ‖s - 1‖ * ‖J‖ := by
    rw [← norm_mul, ← norm_mul, ← norm_neg (s * (s - 1) * J), ← key, norm_div]; simp
  have hpos : 0 < ‖s + 1‖ := by
    rw [norm_pos_iff]; intro h; have := congrArg Complex.re h; simp at this; linarith
  have hA : 0 ≤ ‖s‖ * ‖s - 1‖ := by positivity
  have h36 : 36 ≤ ‖s‖ * ‖s - 1‖ * Real.pi ^ 2 := by
    have : ‖s + 1‖ / 2 ≤ ‖s‖ * ‖s - 1‖ * (‖s + 1‖ * (Real.pi ^ 2 / 72)) := by
      rw [hn]; exact mul_le_mul_of_nonneg_left hJ hA
    nlinarith
  have ht2 : s.im ^ 2 ≤ 64 / 25 := by
    have := abs_le.mp ht; nlinarith
  have hs2 : ‖s‖ ^ 2 ≤ 1 + 64 / 25 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; nlinarith
  have hs3 : ‖s - 1‖ ^ 2 ≤ 1 / 4 + 64 / 25 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp; nlinarith
  have hpi := Real.pi_lt_d2
  have hpi0 := Real.pi_pos
  have hprod : (‖s‖ * ‖s - 1‖) ^ 2 ≤ (1 + 64 / 25) * (1 / 4 + 64 / 25) := by
    rw [mul_pow]; exact mul_le_mul hs2 hs3 (by positivity) (by norm_num)
  set A := ‖s‖ * ‖s - 1‖
  set P := Real.pi ^ 2
  have hP0 : 0 ≤ P := by positivity
  have hP : P < 10 := by simp only [P]; nlinarith
  have h1296 : 1296 ≤ (A * P) ^ 2 := by nlinarith
  have hAP : (A * P) ^ 2 ≤ (1 + 64 / 25) * (1 / 4 + 64 / 25) * 100 := by
    rw [mul_pow]
    have : P ^ 2 ≤ 100 := by nlinarith
    exact mul_le_mul hprod this (by positivity) (by norm_num)
  norm_num at hAP
  linarith

end XiJensen3
