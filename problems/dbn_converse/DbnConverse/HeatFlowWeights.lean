import DbnConverse.HeatFlowSubGaussian

/-!
# Heat-flow rungs D4d-5a and D4d-7: `MainWeights` and `FrozenWeights` proved

R. Hakimoglu-Brown, arXiv:2610.12803 (not refereed; main.tex sha256 143b57ba…), proof of Lemma approx,
main.tex:367-375 (main-term weights) and 533-538 (the extra index `N(z)+1` of the frozen cutoff).
D4d-3 (`HeatFlowApprox.lean`) carried both as named statements `Approx.MainWeights` and `Approx.FrozenWeights`.
This file proves both, with no hypotheses, from one estimate:

* `weights` — for `0 ≤ t ≤ 1/5`, `x ≥ 6·10¹⁰`, `3 ≤ y ≤ 5` and every `n ≥ 1` with
  `n ≤ √(x/(4π) + t/16) + 1` (so every `n ≤ N(z)` and also `n = N(z) + 1`):
  `|h_n n^{−s_B}| ≤ n^{−2}` and `|γ h_n n^{−s_A}| ≤ 1.01 |h_n n^{−s_B}|`.

How (all elementary):
* `|h_n n^{−s}| = exp(t log²n/4 − Re s · log n)` (`norm_hw_div`).
* Part 1: `Re s_B ≥ (1+y)/2 + tL/4 ≥ 2 + tL/4` (`point_bounds`) and `log n ≤ L`, so `t log²n/4 ≤ (tL/4) log n`.
* Part 2: the ratio is `|γ| n^{Re s_B − Re s_A}`. `Re s_B − Re s_A = y + (t/2)(Re α(w) − Re α(v)) ≤ y + (t/2)(9/x)`
  (`re_α_le_gen`: an UPPER bound on `Re α`, the mirror of `re_α_ge_gen`; `|w|² − |v|² = y` enters only through
  `|w|/|v| ≤ 1 + 6/x`), `|γ| ≤ e^{−m y}` (`gam_bounds`, needs `y ≤ 5`), and `log n ≤ L/2 + 1/50000`. The exponent is
  below `10⁻³`, so the ratio is below `e^{1/1000} < 1.01`.

`MainWeights` (HB: ratio `≤ 1.01`) and `FrozenWeights` (HB: `≤ 1.02`) are then corollaries. Float values of the ratio
at `n = N` are `0.99993 … 0.9999998`, so HB's `1.01` is the right size; our proof leaves it with about `1 %` to spare.

Scope change made in the same PR: HB's band `3 ≤ y ≤ 6` (`Approx.Band`) is narrowed to `3 ≤ y ≤ 5`, the range where
the existing `γ`/`α` bounds (`gam_bounds`, `alpha_bounds`, `|Re s| ≤ 3`) hold. `ApproxDisk X` needs only
`3 − 1/20 ≤ y ≤ 3 + 1/20`; HB's band reaches 6 only for their height-5 row, which `ApproxDisk` does not use. Every Prop
quantifying over `Band` becomes weaker, so nothing proved is lost.

Consequences: `approxDisk_of_props''` and `deBruijnNewmanConstant_le_heatFlow_of_approxProps''` drop the
`MainWeights` and `FrozenWeights` arguments (six named statements remain: `RSFormula`, `RSResidues`, `AriasRS`,
`RemainderFromArias`, `NormaliseR`, `SummandErr`).
-/

open Complex Set
open scoped Real

noncomputable section

namespace DbnConverse.HeatFlow.Weights

open DbnConverse.HeatFlow.Approx DeBruijnNewman DbnConverse.HeatFlow.Normalizer DbnConverse.HeatFlow.Perturb
  DbnConverse.HeatFlow.Assembly DbnConverse.HeatFlow.PointBounds DbnConverse.HeatFlow

/-! ### Numerics for `x ≥ 6·10¹⁰` -/

lemma log_x0_le : Real.log (6 * 10 ^ 10) ≤ 25 := by
  rw [Real.log_le_iff_le_exp (by norm_num)]
  have h : (2.7182818283 : ℝ) ^ 25 ≤ Real.exp 1 ^ 25 :=
    pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le 25
  have e : Real.exp 1 ^ 25 = Real.exp 25 := by rw [← Real.exp_nat_mul]; norm_num
  calc (6 * 10 ^ 10 : ℝ) ≤ (2.7182818283 : ℝ) ^ 25 := by norm_num
    _ ≤ Real.exp 1 ^ 25 := h
    _ = Real.exp 25 := e

/-- `log x ≤ 24 + x/x₀` for `x ≥ x₀ = 6·10¹⁰` (concavity of `log`). -/
lemma log_le_lin {x : ℝ} (hx : 6 * 10 ^ 10 ≤ x) : Real.log x ≤ 24 + x / (6 * 10 ^ 10) := by
  have hx0 : 0 < x := lt_of_lt_of_le (by norm_num) hx
  have l2 : Real.log x - Real.log (6 * 10 ^ 10) ≤ x / (6 * 10 ^ 10) - 1 := by
    rw [← Real.log_div hx0.ne' (by norm_num)]; exact Real.log_le_sub_one_of_pos (by positivity)
  have := log_x0_le
  norm_num at l2 this ⊢
  linarith

lemma Lq_le_lin {x : ℝ} (hx : 6 * 10 ^ 10 ≤ x) : Lq x ≤ 24 + x / (6 * 10 ^ 10) := by
  have hx0 : 0 < x := lt_of_lt_of_le (by norm_num) hx
  have hpi := Real.pi_gt_three
  refine le_trans ?_ (log_le_lin hx)
  unfold Lq
  apply Real.log_le_log (by positivity)
  rw [div_le_iff₀ (by positivity)]; nlinarith

lemma one_le_Lq {x : ℝ} (hx : 6 * 10 ^ 10 ≤ x) : 1 ≤ Lq x := by
  have hQ := Q_ge_sq hx
  unfold Lq
  rw [Real.le_log_iff_exp_le (by nlinarith)]
  have := Real.exp_one_lt_d9
  nlinarith

/-- The small terms at `x ≥ 6·10¹⁰`: `|α| |α'| ≤ 31/x₀` (bound form of `small_X`, which needs `x ≥ X`). -/
lemma aU_a1U_le {x : ℝ} (hx : 6 * 10 ^ 10 ≤ x) : 0 ≤ aU x * a1U x ∧ aU x * a1U x ≤ 31 / (6 * 10 ^ 10) := by
  have hx0 : 0 < x := lt_of_lt_of_le (by norm_num) hx
  have hpi := Real.pi_pos
  have hpi4 := Real.pi_gt_three
  have hpi6 := Real.pi_lt_d6
  have l0 : 0 ≤ Real.log ((x / 2 + 3) / (2 * Real.pi)) := by
    apply Real.log_nonneg; rw [le_div_iff₀ (by positivity)]; nlinarith
  have l1 : Real.log ((x / 2 + 3) / (2 * Real.pi)) ≤ Real.log x := by
    apply Real.log_le_log (by positivity)
    rw [div_le_iff₀ (by positivity)]; nlinarith
  have l2 := log_le_lin hx
  have l3 : 3 / x ≤ 1 := by rw [div_le_one hx0]; linarith
  have ha : aU x ≤ 15 + x / (2 * (6 * 10 ^ 10)) := by
    have e : x / (2 * (6 * 10 ^ 10)) = (x / (6 * 10 ^ 10)) / 2 := by ring
    unfold aU; linarith
  have ha0 : 0 ≤ aU x := by unfold aU; positivity
  have k1 : 6 / x ^ 2 ≤ 1 / x := by
    rw [div_le_div_iff₀ (by positivity) hx0]; nlinarith
  have h1 : a1U x ≤ 2 / x := by
    have e : 2 / x = 1 / x + 1 / x := by ring
    unfold a1U; linarith
  have n1 : 0 ≤ a1U x := by unfold a1U; positivity
  refine ⟨mul_nonneg ha0 n1, ?_⟩
  calc aU x * a1U x ≤ (15 + x / (2 * (6 * 10 ^ 10))) * (2 / x) := mul_le_mul ha h1 n1 (by positivity)
    _ = 30 / x + 1 / (6 * 10 ^ 10) := by field_simp; ring
    _ ≤ 30 / (6 * 10 ^ 10) + 1 / (6 * 10 ^ 10) := by gcongr
    _ = 31 / (6 * 10 ^ 10) := by ring

/-- **`log n` for `n ≤ √(Q + t/16) + 1`**: `log n ≤ L/2 + 1/50000` and `log n ≤ L` (`x ≥ 6·10¹⁰`, `0 ≤ t ≤ 1/5`). -/
lemma log_n_le {t x : ℝ} (ht : 0 ≤ t) (ht5 : t ≤ 1 / 5) (hx : 6 * 10 ^ 10 ≤ x) {n : ℕ} (hn1 : 1 ≤ n)
    (hn : (n : ℝ) ≤ Real.sqrt (x / (4 * π) + t / 16) + 1) :
    Real.log n ≤ Lq x / 2 + 1 / 50000 ∧ Real.log n ≤ Lq x := by
  have hpi := Real.pi_pos
  have hQ := Q_ge_sq hx
  set Q := x / (4 * π) with hQdef
  have hQ0 : 0 < Q := lt_of_lt_of_le (by norm_num) hQ
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  set S := Real.sqrt (Q + t / 16) with hS
  have hS60 : 60000 ≤ S := by
    rw [hS]; apply Real.le_sqrt_of_sq_le; linarith [show 0 ≤ t / 16 by positivity]
  have hS0 : 0 < S := lt_of_lt_of_le (by norm_num) hS60
  -- `log n ≤ log S + 1/S`
  have l1 : Real.log n ≤ Real.log (S + 1) := Real.log_le_log hn0 hn
  have l2 : Real.log (S + 1) - Real.log S ≤ (S + 1) / S - 1 := by
    rw [← Real.log_div (by positivity) hS0.ne']; exact Real.log_le_sub_one_of_pos (by positivity)
  have l3 : (S + 1) / S - 1 = 1 / S := by field_simp; ring
  have l4 : 1 / S ≤ 1 / 60000 := by gcongr
  -- `log S ≤ L/2 + t/(32 Q)`
  have l5 : Real.log S = Real.log (Q + t / 16) / 2 := by rw [hS, Real.log_sqrt (by positivity)]
  have l6 : Real.log (Q + t / 16) - Real.log Q ≤ (Q + t / 16) / Q - 1 := by
    rw [← Real.log_div (by positivity) hQ0.ne']; exact Real.log_le_sub_one_of_pos (by positivity)
  have l7 : (Q + t / 16) / Q - 1 = t / 16 / Q := by field_simp; ring
  have l8 : t / 16 / Q ≤ 1 / 10 ^ 9 := by rw [div_le_iff₀ hQ0]; nlinarith
  have hL : Lq x = Real.log Q := rfl
  have hL1 := one_le_Lq hx
  constructor <;> linarith

/-! ### The weights -/

lemma norm_hw_div (t : ℝ) {n : ℕ} (hn1 : 1 ≤ n) (s : ℂ) :
    ‖(hw t n : ℂ) / (n : ℂ) ^ s‖ = Real.exp (t * Real.log n ^ 2 / 4 - s.re * Real.log n) := by
  have hn0 : 0 < n := hn1
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn0
  rw [norm_div, Complex.norm_natCast_cpow_of_pos hn0, Complex.norm_real, hw, Real.norm_of_nonneg (Real.exp_pos _).le,
    Real.rpow_def_of_pos hnr, ← Real.exp_sub]
  ring_nf

lemma inv_sq_eq {n : ℕ} (hn1 : 1 ≤ n) : 1 / (n : ℝ) ^ 2 = Real.exp (-(2 * Real.log n)) := by
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn1
  rw [Real.exp_neg, show 2 * Real.log n = Real.log n + Real.log n by ring, Real.exp_add, Real.exp_log hnr]
  ring

/-- `Re α(s) ≤ ½ log(|s|/2π) + 3/(2R)` when `|s|, |s − 1| ≥ R > 0`, for ANY real part (mirror of `re_α_ge_gen`). -/
lemma re_α_le_gen {s : ℂ} {R : ℝ} (hR : 0 < R) (hs : R ≤ ‖s‖) (hs1 : R ≤ ‖s - 1‖) :
    (α s).re ≤ Real.log (‖s‖ / (2 * Real.pi)) / 2 + 3 / (2 * R) := by
  have p0 : 0 < ‖s‖ := hR.trans_le hs
  have p1 : 0 < ‖s - 1‖ := hR.trans_le hs1
  have b1 : ‖1 / (2 * s)‖ ≤ 1 / (2 * R) := by
    rw [norm_div, norm_one, norm_mul, Complex.norm_two]; gcongr
  have b2 : ‖1 / (s - 1)‖ ≤ 1 / R := by rw [norm_div, norm_one]; gcongr
  have a1 := (abs_le.mp (abs_re_le_norm (1 / (2 * s)))).2
  have a2 := (abs_le.mp (abs_re_le_norm (1 / (s - 1)))).2
  have a3 : (1 / 2 * log (s / (2 * Real.pi))).re = Real.log (‖s‖ / (2 * Real.pi)) / 2 := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring, re_ofReal_mul, log_re, norm_div, norm_two_pi]
    ring
  have e : 3 / (2 * R) = 1 / (2 * R) + 1 / R := by field_simp; ring
  unfold α
  simp only [add_re]
  linarith

/-- `Re s_B − Re s_A = y + (t/2)(Re α(w) − Re α(v))`. -/
lemma re_sB_sub_sA (t : ℝ) (z : ℂ) :
    (sB t z).re - (sA t z).re = z.im + t / 2 * ((α (wOf z)).re - (α (vOf z)).re) := by
  unfold sB sA
  rw [add_re, add_re, re_t2_mul, re_t2_mul, re_wOf, re_vOf]
  ring

/-- **`Re α(w) − Re α(v) ≤ 9/x`** for `x ≥ 4π`, `−1 ≤ y ≤ 5`. -/
lemma re_α_diff_le {z : ℂ} (hx : 4 * Real.pi ≤ z.re) (hy0 : -1 ≤ z.im) (hy5 : z.im ≤ 5) :
    (α (wOf z)).re - (α (vOf z)).re ≤ 9 / z.re := by
  have hpi := Real.pi_pos
  have hx0 : 0 < z.re := lt_of_lt_of_le (by positivity) hx
  have hR : 0 < z.re / 2 := by positivity
  obtain ⟨wi, wr⟩ := w_geom hx0.le hy0 hy5
  obtain ⟨vi, -⟩ := v_geom hx0.le hy0 hy5
  obtain ⟨gw, gw1⟩ := geom wi
  obtain ⟨gv, gv1⟩ := geom vi
  have hw := norm_le_geom wi wr
  have u := re_α_le_gen hR gw gw1
  have l := re_α_ge_gen hR gv gv1
  have pw : 0 < ‖wOf z‖ := hR.trans_le gw
  have pv : 0 < ‖vOf z‖ := hR.trans_le gv
  have d : Real.log (‖wOf z‖ / (2 * Real.pi)) - Real.log (‖vOf z‖ / (2 * Real.pi)) ≤
      ‖wOf z‖ / ‖vOf z‖ - 1 := by
    rw [← Real.log_div (by positivity) (by positivity)]
    rw [show ‖wOf z‖ / (2 * Real.pi) / (‖vOf z‖ / (2 * Real.pi)) = ‖wOf z‖ / ‖vOf z‖ by field_simp]
    exact Real.log_le_sub_one_of_pos (by positivity)
  have q : ‖wOf z‖ / ‖vOf z‖ - 1 ≤ 6 / z.re := by
    rw [sub_le_iff_le_add, div_le_iff₀ pv]
    have : (6 / z.re + 1) * (z.re / 2) = z.re / 2 + 3 := by field_simp; ring
    nlinarith [mul_le_mul_of_nonneg_left gv (by positivity : (0 : ℝ) ≤ 6 / z.re + 1)]
  have e : 3 / (2 * (z.re / 2)) = 3 / z.re := by field_simp
  have e2 : 9 / z.re = 6 / z.re / 2 + 3 / z.re + 3 / z.re := by ring
  linarith

lemma exp_le_101 {E : ℝ} (hE : E ≤ 1 / 1000) : Real.exp E ≤ 1.01 := by
  have h := Real.exp_bound_div_one_sub_of_interval' (x := 1 / 1000) (by norm_num) (by norm_num)
  calc Real.exp E ≤ Real.exp (1 / 1000) := Real.exp_le_exp.2 hE
    _ ≤ 1 / (1 - 1 / 1000) := h.le
    _ ≤ 1.01 := by norm_num

/-- **The weights** (HB main.tex:367-375 and 533-538): for `0 ≤ t ≤ 1/5`, `x ≥ 6·10¹⁰`, `3 ≤ y ≤ 5`,
`1 ≤ n ≤ √(x/(4π) + t/16) + 1`: `|h_n n^{−s_B}| ≤ n^{−2}` and `|γ h_n n^{−s_A}| ≤ 1.01 |h_n n^{−s_B}|`. -/
theorem weights {t : ℝ} (ht : 0 ≤ t) (ht5 : t ≤ 1 / 5) {z : ℂ} (hx : 6 * 10 ^ 10 ≤ z.re) (hy3 : 3 ≤ z.im)
    (hy5 : z.im ≤ 5) {n : ℕ} (hn1 : 1 ≤ n) (hn : (n : ℝ) ≤ Real.sqrt (z.re / (4 * π) + t / 16) + 1) :
    ‖(hw t n : ℂ) / (n : ℂ) ^ sB t z‖ ≤ 1 / (n : ℝ) ^ 2 ∧
    ‖gam t z * ((hw t n : ℂ) / (n : ℂ) ^ sA t z)‖ ≤ 1.01 * ‖(hw t n : ℂ) / (n : ℂ) ^ sB t z‖ := by
  have hpi := Real.pi_pos
  have hpi4 := Real.pi_gt_three
  have hpi6 := Real.pi_lt_d6
  set x := z.re with hxdef
  set y := z.im with hydef
  have hx0 : 0 < x := lt_of_lt_of_le (by norm_num) hx
  have h4pi : 4 * Real.pi ≤ x := by linarith
  obtain ⟨ℓL2, ℓL⟩ := log_n_le ht ht5 hx hn1 hn
  have hnr : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have ℓ0 : 0 ≤ Real.log n := Real.log_nonneg hnr
  set ℓ := Real.log (n : ℝ) with hℓ
  set L := Lq x with hLdef
  have pb := point_bounds ht h4pi (by linarith : 1 < z.im) hy5
  have hsB : (1 + y) / 2 + t * L / 4 ≤ (sB t z).re := pb.2.2.2.2.2.2.1
  rw [norm_hw_div t hn1]
  constructor
  · -- part 1
    rw [inv_sq_eq hn1, Real.exp_le_exp]
    have h1 : t * ℓ ^ 2 / 4 ≤ t * L / 4 * ℓ := by
      have : t * ℓ * ℓ ≤ t * ℓ * L := mul_le_mul_of_nonneg_left ℓL (by positivity)
      nlinarith
    have h2 : (2 + t * L / 4) * ℓ ≤ (sB t z).re * ℓ := mul_le_mul_of_nonneg_right (by linarith) ℓ0
    nlinarith
  · -- part 2
    obtain ⟨g0, -, -⟩ := gam_bounds ht h4pi (by linarith : (0 : ℝ) ≤ z.im) hy5
    have hd := re_sB_sub_sA t z
    have hα := re_α_diff_le h4pi (by linarith : (-1 : ℝ) ≤ z.im) hy5
    obtain ⟨aa0, aa⟩ := aU_a1U_le hx
    have hLlin := Lq_le_lin hx
    rw [norm_mul, norm_hw_div t hn1]
    refine (mul_le_mul_of_nonneg_right g0 (Real.exp_pos _).le).trans ?_
    unfold G0 mγ
    rw [← Real.exp_add]
    set E := -((L / 2 - 3 / x - t / 2 * (aU x * a1U x)) * y) + (t * ℓ ^ 2 / 4 - (sA t z).re * ℓ) -
      (t * ℓ ^ 2 / 4 - (sB t z).re * ℓ) with hE
    have hsplit : -((L / 2 - 3 / x - t / 2 * (aU x * a1U x)) * y) + (t * ℓ ^ 2 / 4 - (sA t z).re * ℓ) =
        E + (t * ℓ ^ 2 / 4 - (sB t z).re * ℓ) := by rw [hE]; ring
    rw [hsplit, Real.exp_add]
    refine mul_le_mul_of_nonneg_right (exp_le_101 ?_) (Real.exp_pos _).le
    -- `E = −m y + (Re s_B − Re s_A) ℓ`
    have hE2 : E = y * (ℓ - L / 2) + y * (3 / x + t / 2 * (aU x * a1U x)) +
        t / 2 * ((α (wOf z)).re - (α (vOf z)).re) * ℓ := by
      rw [hE]
      have : (sB t z).re = (sA t z).re + y + t / 2 * ((α (wOf z)).re - (α (vOf z)).re) := by linarith
      rw [this]; ring
    rw [hE2]
    have c1 : y * (ℓ - L / 2) ≤ 5 * (1 / 50000) := by nlinarith
    have c2 : 3 / x ≤ 3 / (6 * 10 ^ 10) := by gcongr
    have c3 : y * (3 / x + t / 2 * (aU x * a1U x)) ≤ 5 * (3 / (6 * 10 ^ 10) + 1 / 10 * (31 / (6 * 10 ^ 10))) := by
      have i1 : t / 2 * (aU x * a1U x) ≤ 1 / 10 * (31 / (6 * 10 ^ 10)) := by
        have : t / 2 ≤ 1 / 10 := by linarith
        exact mul_le_mul this aa aa0 (by norm_num)
      have i0 : 0 ≤ 3 / x + t / 2 * (aU x * a1U x) := by positivity
      calc y * (3 / x + t / 2 * (aU x * a1U x)) ≤ 5 * (3 / x + t / 2 * (aU x * a1U x)) :=
            mul_le_mul_of_nonneg_right hy5 i0
        _ ≤ 5 * (3 / (6 * 10 ^ 10) + 1 / 10 * (31 / (6 * 10 ^ 10))) := by linarith
    have c4 : t / 2 * ((α (wOf z)).re - (α (vOf z)).re) * ℓ ≤ 1 / 10 * (9 / x) * L := by
      have hd0 : (α (wOf z)).re - (α (vOf z)).re ≤ 9 / x := hα
      have p9 : 0 ≤ 9 / x := by positivity
      have hL0 : 0 ≤ L := le_trans (by norm_num) (one_le_Lq hx)
      rcases le_total 0 ((α (wOf z)).re - (α (vOf z)).re) with h | h
      · have : t / 2 * ((α (wOf z)).re - (α (vOf z)).re) ≤ 1 / 10 * (9 / x) :=
          mul_le_mul (by linarith) hd0 h (by norm_num)
        exact mul_le_mul this ℓL ℓ0 (by positivity)
      · have : t / 2 * ((α (wOf z)).re - (α (vOf z)).re) * ℓ ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by positivity) h) ℓ0
        exact this.trans (by positivity)
    have c5 : 1 / 10 * (9 / x) * L ≤ 9 / 10 * (24 / (6 * 10 ^ 10) + 1 / (6 * 10 ^ 10)) := by
      have p9 : 0 ≤ 9 / x := by positivity
      have : 9 / x * L ≤ 9 * (24 / (6 * 10 ^ 10) + 1 / (6 * 10 ^ 10)) :=
        calc 9 / x * L ≤ 9 / x * (24 + x / (6 * 10 ^ 10)) := mul_le_mul_of_nonneg_left hLlin p9
          _ = 216 / x + 9 / (6 * 10 ^ 10) := by field_simp; ring
          _ ≤ 216 / (6 * 10 ^ 10) + 9 / (6 * 10 ^ 10) := by gcongr
          _ = 9 * (24 / (6 * 10 ^ 10) + 1 / (6 * 10 ^ 10)) := by ring
      have e : 1 / 10 * (9 / x) * L = 1 / 10 * (9 / x * L) := by ring
      rw [e]
      linarith
    norm_num at c1 c3 c5 ⊢
    linarith

/-! ### The two named statements -/

lemma le_sqrt_add_one_of_le_Nz {t x : ℝ} {n : ℕ} (hn : n ≤ Nz t x) :
    (n : ℝ) ≤ Real.sqrt (x / (4 * π) + t / 16) + 1 := by
  have : (n : ℝ) ≤ (Nz t x : ℝ) := by exact_mod_cast hn
  refine this.trans ?_
  unfold Nz
  linarith [Nat.floor_le (Real.sqrt_nonneg (x / (4 * π) + t / 16))]

/-- **HB's main-term weights** (main.tex:367-375), on the band `3 ≤ y ≤ 5`. -/
theorem mainWeights : MainWeights := by
  intro t ht z hz n hn
  obtain ⟨hn1, hnN⟩ := Finset.mem_Icc.1 hn
  exact weights ht.1 ht.2 hz.1 hz.2.1 hz.2.2 hn1 (le_sqrt_add_one_of_le_Nz hnN)

/-- **HB's frozen-cutoff weights** (main.tex:533-538): at `n = N(z) + 1` (ratio `≤ 1.01 < 1.02`). -/
theorem frozenWeights : FrozenWeights := by
  intro t ht z hx hy3 hy5
  have hn : ((Nz t z.re + 1 : ℕ) : ℝ) ≤ Real.sqrt (z.re / (4 * π) + t / 16) + 1 := by
    push_cast
    unfold Nz
    linarith [Nat.floor_le (Real.sqrt_nonneg (z.re / (4 * π) + t / 16))]
  obtain ⟨w1, w2⟩ := weights ht.1 ht.2 hx hy3 hy5 (by omega) hn
  refine ⟨w1, w2.trans ?_⟩
  exact mul_le_mul_of_nonneg_right (by norm_num) (norm_nonneg _)

/-! ### Consequences -/

/-- **`ApproxDisk X`** from the six remaining named statements. -/
theorem approxDisk_of_props'' (hRS : RSFormula) (hRes : RSResidues) (hAr : AriasRS)
    (hRA : RemainderFromArias) (hNo : NormaliseR) (hS : SummandErr) : Assembly.ApproxDisk X :=
  SubGaussian.approxDisk_of_props' hRS hRes hAr hRA hNo hS mainWeights frozenWeights

/-- D4c-5c's `Λ ≤ 0.13963` with `ApproxDisk X` replaced by the six remaining named statements. -/
theorem deBruijnNewmanConstant_le_heatFlow_of_approxProps'' {b : ℝ} (hb1 : 1 / 2 ≤ b) (hb2 : b ≤ 7 / 8)
    (hb : DbnConverse.ZetaZeroFreeRight b) (hhead : LogDeriv.HeadLemma X)
    (hRS : RSFormula) (hRes : RSResidues) (hAr : AriasRS) (hRA : RemainderFromArias)
    (hNo : NormaliseR) (hS : SummandErr)
    (hs : Rows.RowScalarsAll) (hk : ∀ i < 24, LogDeriv.TopSimpleAttain i) :
    DeBruijnNewman.deBruijnNewmanConstant ≤ ((13963 / 100000 : ℝ) : EReal) :=
  SubGaussian.deBruijnNewmanConstant_le_heatFlow_of_approxProps' hb1 hb2 hb hhead hRS hRes hAr hRA hNo hS
    mainWeights frozenWeights hs hk

end DbnConverse.HeatFlow.Weights
