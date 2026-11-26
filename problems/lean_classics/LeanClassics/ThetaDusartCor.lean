import LeanClassics.MertensThirdTheta
import LeanClassics.PrimeGaps

/-!
# Corollaries of a Dusart-type bound on `θ` (theta corollary pack, rung C1)

`MertensThirdTheta.ThetaDusart a Y`: `|θ(x) − x| ≤ a x / log² x` for every `x ≥ Y`. `ThetaDusart 3 2000` is a
hypothesis here and is NOT proved in this repo: the explicit-PNT chain reaches `a = 16.2` (`ThetaBudgetQ`) and
`a = 7.2` (`ThetaBudgetS`), both from `e^16.12`. `ThetaCorS` re-proves C2 and C3 from 7.2; C1 below stays on the
hypothesis (`ThetaCorS.prime_gap_S` is the weaker 15.4 form from 7.2).

* `prime_gap_of_thetaDusart`: if `ThetaDusart a Y` with `a ≥ 0`, `Y > 1` and `a (2a + 1) < log² Y`, then every
  `x ≥ Y` has a prime `p` with `x < p ≤ x + (2a + 1) x / log² x`.
* `prime_gap_three`: `ThetaDusart 3 2000` ⇒ every `x ≥ 2000` has a prime in `(x, x + 7x/log² x]`.
* `primeCounting_gt_of_thetaDusart`, `primeCounting_gt_three`: `ThetaDusart 3 2000` ⇒ `π(x) > x / log x` for `x ≥ 4000`
  (Rosser–Schoenfeld 1962 Cor. 1 has `x ≥ 17`; `[17, 4000)` is not covered here).

Proof of the gap. Put `L = log x`, `h = (2a + 1) x / L²`, `y = x + h`. If `(x, y]` has no prime then
`θ(y) = θ(x)` (`PrimeGaps.theta_eq_of_no_prime`), so `h = (θ(x) − x) − (θ(y) − y) ≤ a x/L² + a y/log² y
≤ a (x + y)/L²` (`log y ≥ L > 0`). Multiplying by `L²`: `(2a + 1) x ≤ 2a x + a h`, i.e. `L² ≤ a (2a + 1)`,
against `L² ≥ log² Y > a (2a + 1)`.
-/

open Real

noncomputable section

namespace LeanClassics.ThetaDusartCor

open MertensThirdTheta (ThetaDusart)

/-- **Prime gaps from a Dusart-type `θ` bound.** -/
theorem prime_gap_of_thetaDusart {a Y : ℝ} (ha : 0 ≤ a) (hY : 1 < Y) (hbig : a * (2 * a + 1) < log Y ^ 2)
    (hθ : ThetaDusart a Y) {x : ℝ} (hx : Y ≤ x) :
    ∃ p : ℕ, p.Prime ∧ x < p ∧ (p : ℝ) ≤ x + (2 * a + 1) * x / log x ^ 2 := by
  have hx1 : 1 < x := lt_of_lt_of_le hY hx
  have hx0 : 0 < x := by linarith
  have hLY : 0 < log Y := Real.log_pos hY
  have hLYx : log Y ≤ log x := Real.log_le_log (by linarith) hx
  have hL : 0 < log x := lt_of_lt_of_le hLY hLYx
  have hL2 : 0 < log x ^ 2 := by positivity
  have hL2Y : log Y ^ 2 ≤ log x ^ 2 := by nlinarith
  set L2 := log x ^ 2 with hL2def
  set h := (2 * a + 1) * x / L2 with hh
  have hh0 : 0 < h := by rw [hh]; positivity
  set y := x + h with hy
  have hxy : x ≤ y := by linarith
  by_contra hno
  push Not at hno
  have hθe : Chebyshev.theta y = Chebyshev.theta x := by
    refine PrimeGaps.theta_eq_of_no_prime hxy fun p hp hpx => ?_
    have h1 : x < p := (Nat.floor_lt hx0.le).mp hpx
    exact (Nat.floor_lt (by linarith)).mpr (hno p hp h1)
  have bx := hθ x hx
  have byy := hθ y (by linarith)
  have hly : log x ≤ log y := Real.log_le_log hx0 hxy
  have hLy2 : L2 ≤ log y ^ 2 := by rw [hL2def]; nlinarith
  -- a y / log² y ≤ a y / L²
  have hyb : a * y / log y ^ 2 ≤ a * y / L2 :=
    div_le_div_of_nonneg_left (by positivity) hL2 hLy2
  have e : h = (Chebyshev.theta x - x) - (Chebyshev.theta y - y) := by rw [hθe, hy]; ring
  have h3 : h ≤ a * x / L2 + a * y / L2 := by
    have := abs_sub (Chebyshev.theta x - x) (Chebyshev.theta y - y)
    have := le_abs_self ((Chebyshev.theta x - x) - (Chebyshev.theta y - y))
    linarith
  -- multiply through by L2
  have h4 : h * L2 ≤ a * x + a * y := by
    have := mul_le_mul_of_nonneg_right h3 hL2.le
    calc h * L2 ≤ (a * x / L2 + a * y / L2) * L2 := this
      _ = a * x + a * y := by field_simp
  have h5 : h * L2 = (2 * a + 1) * x := by rw [hh, div_mul_cancel₀ _ hL2.ne']
  -- so x ≤ a h, i.e. x L2 ≤ a (2a+1) x
  have h6 : x ≤ a * h := by rw [hy] at h4; nlinarith
  have h7 : x * L2 ≤ a * (2 * a + 1) * x := by
    have := mul_le_mul_of_nonneg_right h6 hL2.le
    calc x * L2 ≤ a * h * L2 := this
      _ = a * (h * L2) := by ring
      _ = a * (2 * a + 1) * x := by rw [h5]; ring
  have h8 : L2 ≤ a * (2 * a + 1) := by
    by_contra hc
    push Not at hc
    have := mul_lt_mul_of_pos_left hc hx0
    nlinarith
  linarith

/-- `log 2000 > 5`, so `log² 2000 > 25 > 21 = 3 · 7`. -/
lemma five_lt_log_2000 : (5 : ℝ) < log 2000 := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  have h : Real.exp 5 = Real.exp 1 ^ 5 := by rw [← Real.exp_nat_mul]; norm_num
  rw [h]
  calc Real.exp 1 ^ 5 < 2.7182818286 ^ 5 :=
        pow_lt_pow_left₀ Real.exp_one_lt_d9 (Real.exp_pos 1).le (by norm_num)
    _ < 2000 := by norm_num

/-- **Prime gaps from `ThetaDusart 3 2000`**: every `x ≥ 2000` has a prime in `(x, x + 7x/log² x]`. -/
theorem prime_gap_three (hθ : ThetaDusart 3 2000) {x : ℝ} (hx : 2000 ≤ x) :
    ∃ p : ℕ, p.Prime ∧ x < p ∧ (p : ℝ) ≤ x + 7 * x / log x ^ 2 := by
  have h5 := five_lt_log_2000
  have hbig : (3 : ℝ) * (2 * 3 + 1) < log 2000 ^ 2 := by nlinarith
  have := prime_gap_of_thetaDusart (by norm_num) (by norm_num) hbig hθ hx
  norm_num at this ⊢
  exact this

/-! ### `π(x) > x / log x` -/

open MeasureTheory in
/-- **Prime counting from a Dusart-type `θ` bound.** If `ThetaDusart a Y` with `0 ≤ a < log² Y`, `Y ≥ 2` and
`2a log² Y < (log² Y − a) log(2Y)`, then `π(x) > x / log x` for every `x ≥ 2Y`.

Proof: `π(x) = θ(x)/log x + ∫₂ˣ θ(t)/(t log² t) dt` (Mathlib, Abel summation). The integral is at least
`∫_Yˣ κ/log² x dt = κ (x − Y)/log² x` with `κ = 1 − a/log² Y` (`θ(t) ≥ κ t` on `[Y, x]`), and
`θ(x)/log x ≥ x/log x − a x/log³ x`; the conditions make `κ (x − Y) log x > a x`. -/
theorem primeCounting_gt_of_thetaDusart {a Y : ℝ} (ha : 0 ≤ a) (hY : 2 ≤ Y) (hκ : a < log Y ^ 2)
    (hcond : 2 * a * log Y ^ 2 < (log Y ^ 2 - a) * log (2 * Y))
    (hθ : ThetaDusart a Y) {x : ℝ} (hx : 2 * Y ≤ x) :
    x / log x < (Nat.primeCounting ⌊x⌋₊ : ℝ) := by
  have hx2 : 2 ≤ x := by linarith
  have hx0 : 0 < x := by linarith
  have hY0 : 0 < Y := by linarith
  have hYx : Y ≤ x := by linarith
  have hLY : 0 < log Y := Real.log_pos (by linarith)
  have hLY2 : 0 < log Y ^ 2 := by positivity
  have hL2Y : log (2 * Y) ≤ log x := Real.log_le_log (by linarith) hx
  have hLYL : log Y ≤ log x := Real.log_le_log hY0 hYx
  have hL : 0 < log x := lt_of_lt_of_le hLY hLYL
  set L := log x with hLdef
  set K := (log Y ^ 2 - a) / log Y ^ 2 with hK
  have hK0 : 0 ≤ K := div_nonneg (by linarith) hLY2.le
  -- θ(t) ≥ K t on [Y, x]
  have hθt : ∀ t, Y ≤ t → K * t ≤ Chebyshev.theta t := by
    intro t ht
    have ht0 : 0 < t := by linarith
    have hLt : log Y ≤ log t := Real.log_le_log hY0 ht
    have hLt2 : log Y ^ 2 ≤ log t ^ 2 := by nlinarith
    have hb := (abs_le.mp (hθ t ht)).1
    have h1 : a * t / log t ^ 2 ≤ a * t / log Y ^ 2 :=
      div_le_div_of_nonneg_left (by positivity) hLY2 hLt2
    have h2 : K * t = t - a * t / log Y ^ 2 := by rw [hK]; field_simp
    linarith
  -- the integral
  have hint := Chebyshev.integrableOn_theta_div_id_mul_log_sq x
  have hi1 : IntervalIntegrable (fun t ↦ Chebyshev.theta t / (t * log t ^ 2)) volume 2 Y :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hY).mpr (hint.mono_set (Set.Icc_subset_Icc le_rfl hYx))
  have hi2 : IntervalIntegrable (fun t ↦ Chebyshev.theta t / (t * log t ^ 2)) volume Y x :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hYx).mpr
      (hint.mono_set (Set.Icc_subset_Icc hY le_rfl))
  have hsplit := intervalIntegral.integral_add_adjacent_intervals hi1 hi2
  have hnn : 0 ≤ ∫ t in (2 : ℝ)..Y, Chebyshev.theta t / (t * log t ^ 2) :=
    intervalIntegral.integral_nonneg hY fun t ht =>
      div_nonneg (Chebyshev.theta_nonneg t) (mul_nonneg (by linarith [ht.1]) (sq_nonneg _))
  have hmono : ∫ t in Y..x, K / L ^ 2 ≤ ∫ t in Y..x, Chebyshev.theta t / (t * log t ^ 2) := by
    refine intervalIntegral.integral_mono_on hYx intervalIntegrable_const hi2 fun t ht => ?_
    have ht0 : 0 < t := by linarith [ht.1]
    have hLt : log Y ≤ log t := Real.log_le_log hY0 ht.1
    have hLt0 : 0 < log t := lt_of_lt_of_le hLY hLt
    have hLtL : log t ≤ L := Real.log_le_log ht0 ht.2
    have hlt2 : 0 < log t ^ 2 := by positivity
    have hle2 : log t ^ 2 ≤ L ^ 2 := by nlinarith
    calc K / L ^ 2 ≤ K / log t ^ 2 := div_le_div_of_nonneg_left hK0 hlt2 hle2
      _ = K * t / (t * log t ^ 2) := by field_simp
      _ ≤ Chebyshev.theta t / (t * log t ^ 2) :=
          div_le_div_of_nonneg_right (hθt t ht.1) (by positivity)
  rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
  -- θ(x)/L
  have hθx : x - a * x / L ^ 2 ≤ Chebyshev.theta x := by
    have := (abs_le.mp (hθ x hYx)).1; linarith
  have hA : (x - a * x / L ^ 2) / L ≤ Chebyshev.theta x / L := div_le_div_of_nonneg_right hθx hL.le
  -- the key inequality a x < K (x − Y) L
  have hKl : 2 * a < K * log (2 * Y) := by
    rw [hK, div_mul_eq_mul_div, lt_div_iff₀ hLY2]; linarith
  have hkey : a * x < (x - Y) * K * L := by
    have h1 : x / 2 ≤ x - Y := by linarith
    have h2 : K * log (2 * Y) ≤ K * L := mul_le_mul_of_nonneg_left hL2Y hK0
    have h3 : x / 2 * (2 * a) < x / 2 * (K * log (2 * Y)) := mul_lt_mul_of_pos_left hKl (by linarith)
    have h4 : x / 2 * (K * L) ≤ (x - Y) * (K * L) :=
      mul_le_mul_of_nonneg_right h1 (mul_nonneg hK0 hL.le)
    nlinarith
  have hfin : x / L < (x - a * x / L ^ 2) / L + (x - Y) * (K / L ^ 2) := by
    have e : (x - a * x / L ^ 2) / L + (x - Y) * (K / L ^ 2) - x / L = ((x - Y) * K * L - a * x) / L ^ 3 := by
      field_simp; ring
    have : 0 < ((x - Y) * K * L - a * x) / L ^ 3 := div_pos (by linarith) (by positivity)
    linarith
  rw [Chebyshev.primeCounting_eq_theta_div_log_add_integral hx2, ← hsplit]
  linarith

lemma log_4000_bounds : (8 : ℝ) < log 4000 ∧ log 4000 < 9 := by
  constructor
  · rw [Real.lt_log_iff_exp_lt (by norm_num)]
    have h : Real.exp 8 = Real.exp 1 ^ 8 := by rw [← Real.exp_nat_mul]; norm_num
    rw [h]
    calc Real.exp 1 ^ 8 < 2.7182818286 ^ 8 :=
          pow_lt_pow_left₀ Real.exp_one_lt_d9 (Real.exp_pos 1).le (by norm_num)
      _ < 4000 := by norm_num
  · rw [Real.log_lt_iff_lt_exp (by norm_num)]
    have h : Real.exp 9 = Real.exp 1 ^ 9 := by rw [← Real.exp_nat_mul]; norm_num
    rw [h]
    calc (4000 : ℝ) < 2.7182818283 ^ 9 := by norm_num
      _ < Real.exp 1 ^ 9 := pow_lt_pow_left₀ Real.exp_one_gt_d9 (by norm_num) (by norm_num)

/-- **`π(x) > x / log x` for `x ≥ 4000`, from `ThetaDusart 3 2000`.** -/
theorem primeCounting_gt_three (hθ : ThetaDusart 3 2000) {x : ℝ} (hx : 4000 ≤ x) :
    x / log x < (Nat.primeCounting ⌊x⌋₊ : ℝ) := by
  have h5 := five_lt_log_2000
  obtain ⟨h8, h9⟩ := log_4000_bounds
  have hs : (25 : ℝ) < log 2000 ^ 2 := by nlinarith
  have hκ : (3 : ℝ) < log 2000 ^ 2 := by linarith
  have hcond : 2 * 3 * log 2000 ^ 2 < (log 2000 ^ 2 - 3) * log (2 * 2000) := by
    rw [show (2 : ℝ) * 2000 = 4000 by norm_num]; nlinarith
  exact primeCounting_gt_of_thetaDusart (by norm_num) (by norm_num) hκ hcond hθ (by linarith)

end LeanClassics.ThetaDusartCor
