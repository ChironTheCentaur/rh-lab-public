import LeanClassics.Nicolas

/-!
# Nicolas's oscillation theorem: the transfer step of the Ω₊ half

Nicolas (1983, Thm. 3(c)) shows that if RH is false then `log f(x) = Ω±(x^{−b})` for some
`0 < b < 1/2`, where `f(x) = e^γ log θ(x) ∏_{p ≤ x} (1 − 1/p)` is `Nicolas.nicolasFunction`. The `Ω₊`
half (`f(x) > 1` infinitely often) is what makes the criterion fail for infinitely many `k`. Its proof
has two parts: an analytic part (Landau's oscillation theorem applied to the Mertens error) and a
real-variable transfer from the Mertens error to `log f`. This file proves the transfer, unconditionally.
**RH does not appear in this file, and the analytic part is not proved here.**

Write `Q(x) = ∏_{p ≤ x} (1 − 1/p)⁻¹` (`Gronwall.mertensProd`) and
`D(x) = log Q(x) − γ − log log x − (θ(x) − x)/(x log x)` (`mertensError`). Then

* `log_nicolasFunction_le`: `log f(x) ≤ −D(x)` for `x > 1`, `θ(x) > 1`;
* `neg_sub_le_log_nicolasFunction`: `−D(x) − 10 (θ(x)/x − 1)² ≤ log f(x)` for `x ≥ 3`,
  `|θ(x)/x − 1| ≤ 1/4`; together `abs_log_nicolasFunction_add_le`;
* `frequently_log_nicolasFunction_ge` (**Nicolas's Ω₊ transfer**): if `|θ(x)/x − 1| ≤ C x^{−a}`
  eventually and `D(x) ≤ −c x^{−b}` for arbitrarily large `x`, with `c > 0` and `b < 2a`, then
  `log f(x) ≥ (c/2) x^{−b}` for arbitrarily large `x`;
* `frequently_not_nicolasIneq`, `not_nicolasStatement`: under the same hypotheses Nicolas's inequality
  `e^γ log log N_k < N_k/φ(N_k)` fails for infinitely many `k`;
* `frequently_nicolasIneq` (the easy `Ω₋` direction, no hypothesis on `θ`): if `D(x) > 0` for
  arbitrarily large `x`, the inequality holds for infinitely many `k`.

The quadratic term is why the `Ω₊` half is the hard one: `log(1 + u) ≤ u` gives the upper bound for
free, while the lower bound costs `(θ(x)/x − 1)²`, which is small against `x^{−b}` only given a power
saving `θ(x) − x = O(x^{1−a})`.
-/

open Real Finset Filter Asymptotics Topology

noncomputable section

namespace LeanClassics.NicolasOmega

open LeanClassics.Nicolas

/-- The Mertens error `D(x) = log Q(x) − γ − log log x − (θ(x) − x)/(x log x)`,
`Q(x) = ∏_{p ≤ x} (1 − 1/p)⁻¹`. -/
def mertensError (x : ℝ) : ℝ :=
  log (Gronwall.mertensProd x) - eulerMascheroniConstant - log (log x) -
    (Chebyshev.theta x - x) / (x * log x)

lemma nicolasFunction_eq (x : ℝ) :
    nicolasFunction x =
      exp eulerMascheroniConstant * log (Chebyshev.theta x) * (Gronwall.mertensProd x)⁻¹ := by
  rw [nicolasFunction, prod_one_sub_eq]

lemma nicolasFunction_pos {x : ℝ} (hθ : 1 < Chebyshev.theta x) : 0 < nicolasFunction x := by
  rw [nicolasFunction_eq]
  have := mertensProd_pos x
  have := log_pos hθ
  positivity

/-- `log f(x) = γ + log log θ(x) − log Q(x)` when `θ(x) > 1`. -/
lemma log_nicolasFunction {x : ℝ} (hθ : 1 < Chebyshev.theta x) :
    log (nicolasFunction x) = eulerMascheroniConstant + log (log (Chebyshev.theta x)) -
      log (Gronwall.mertensProd x) := by
  have hQ := mertensProd_pos x
  have hl := log_pos hθ
  rw [nicolasFunction_eq, log_mul (by positivity) (inv_pos.mpr hQ).ne', log_mul (exp_pos _).ne'
    hl.ne', log_exp, log_inv]
  ring

/-- `log f(x) + D(x) = log log θ(x) − log log x − (θ(x) − x)/(x log x)`. -/
lemma log_nicolasFunction_add {x : ℝ} (hθ : 1 < Chebyshev.theta x) :
    log (nicolasFunction x) + mertensError x =
      log (log (Chebyshev.theta x)) - log (log x) - (Chebyshev.theta x - x) / (x * log x) := by
  rw [log_nicolasFunction hθ, mertensError]
  ring

/-- `log log θ − log log x = log (1 + log(θ/x)/log x)`. -/
lemma log_log_sub {x : ℝ} (hx : 1 < x) (hθ : 1 < Chebyshev.theta x) :
    log (log (Chebyshev.theta x)) - log (log x) =
      log (1 + log (Chebyshev.theta x / x) / log x) := by
  have hL := log_pos hx
  have hθ0 : 0 < Chebyshev.theta x := by linarith
  rw [← log_div (log_pos hθ).ne' hL.ne', log_div hθ0.ne' (by linarith : (0 : ℝ) < x).ne']
  congr 1
  field_simp
  ring

/-- **Upper bound**: `log f(x) ≤ −D(x)` for `x > 1` and `θ(x) > 1`. -/
theorem log_nicolasFunction_le {x : ℝ} (hx : 1 < x) (hθ : 1 < Chebyshev.theta x) :
    log (nicolasFunction x) ≤ -mertensError x := by
  have hL := log_pos hx
  have hx0 : 0 < x := by linarith
  have hθ0 : 0 < Chebyshev.theta x := by linarith
  have key : log (nicolasFunction x) + mertensError x ≤ 0 := by
    rw [log_nicolasFunction_add hθ, log_log_sub hx hθ]
    have hrat : 1 + log (Chebyshev.theta x / x) / log x = log (Chebyshev.theta x) / log x := by
      rw [log_div hθ0.ne' hx0.ne']; field_simp; ring
    have ha : 0 < 1 + log (Chebyshev.theta x / x) / log x := by
      rw [hrat]
      exact div_pos (log_pos hθ) hL
    have h1 := log_le_sub_one_of_pos ha
    have h2 : log (Chebyshev.theta x / x) ≤ Chebyshev.theta x / x - 1 :=
      log_le_sub_one_of_pos (div_pos hθ0 hx0)
    have h3 : log (Chebyshev.theta x / x) / log x ≤ (Chebyshev.theta x / x - 1) / log x :=
      div_le_div_of_nonneg_right h2 hL.le
    have h4 : (Chebyshev.theta x / x - 1) / log x = (Chebyshev.theta x - x) / (x * log x) := by
      field_simp
    linarith
  linarith

/-- `|log (1 + t) − t| ≤ 2 t²` for `|t| ≤ 1/2`. -/
lemma abs_log_one_add_sub_le {t : ℝ} (ht : |t| ≤ 1 / 2) : |log (1 + t) - t| ≤ 2 * t ^ 2 := by
  have h := Real.abs_log_sub_add_sum_range_le (x := -t) (by rw [abs_neg]; linarith) 1
  simp only [range_one, sum_singleton, zero_add, pow_one, Nat.cast_zero, div_one,
    sub_neg_eq_add, abs_neg] at h
  have h' : |log (1 + t) - t| ≤ |t| ^ 2 / (1 - |t|) := by
    rw [show log (1 + t) - t = -t + log (1 + t) by ring]
    simpa [add_comm] using h
  have hden : (1 : ℝ) / 2 ≤ 1 - |t| := by linarith
  have hsq : |t| ^ 2 = t ^ 2 := sq_abs t
  calc |log (1 + t) - t| ≤ |t| ^ 2 / (1 - |t|) := h'
    _ ≤ |t| ^ 2 / (1 / 2) := div_le_div_of_nonneg_left (sq_nonneg _) (by norm_num) hden
    _ = 2 * t ^ 2 := by rw [hsq]; ring

/-- **Lower bound**: `−D(x) − 10 (θ(x)/x − 1)² ≤ log f(x)` for `x ≥ 3` and `|θ(x)/x − 1| ≤ 1/4`. -/
theorem neg_sub_le_log_nicolasFunction {x : ℝ} (hx : 3 ≤ x)
    (hθx : |Chebyshev.theta x / x - 1| ≤ 1 / 4) :
    -mertensError x - 10 * (Chebyshev.theta x / x - 1) ^ 2 ≤ log (nicolasFunction x) := by
  have hx0 : 0 < x := by linarith
  have hx1 : 1 < x := by linarith
  have hL1 : 1 ≤ log x := by
    rw [← log_exp 1]
    exact log_le_log (exp_pos 1) (by linarith [exp_one_lt_d9])
  have hL : 0 < log x := by linarith
  set t := Chebyshev.theta x / x - 1 with ht_def
  have hθeq : Chebyshev.theta x = x * (1 + t) := by
    rw [ht_def]; field_simp; ring
  have ht1 : |t| ≤ 1 / 2 := by linarith
  have hθ : 1 < Chebyshev.theta x := by
    rw [hθeq]
    have : -(1 / 4 : ℝ) ≤ t := by linarith [neg_abs_le t]
    nlinarith
  -- `a = log(θ/x)/log x`
  set a := log (Chebyshev.theta x / x) / log x with ha_def
  have hθx1 : Chebyshev.theta x / x = 1 + t := by rw [ht_def]; ring
  have hlog_t := abs_log_one_add_sub_le ht1
  have hlogt_abs : |log (1 + t)| ≤ 2 * |t| := by
    have : |log (1 + t)| ≤ |log (1 + t) - t| + |t| := by
      calc |log (1 + t)| = |(log (1 + t) - t) + t| := by ring_nf
        _ ≤ |log (1 + t) - t| + |t| := abs_add_le _ _
    have hsq : 2 * t ^ 2 ≤ |t| := by
      rw [← sq_abs]; nlinarith [abs_nonneg t]
    linarith
  have ha_abs : |a| ≤ 2 * |t| := by
    rw [ha_def, hθx1, abs_div, abs_of_pos hL]
    calc |log (1 + t)| / log x ≤ |log (1 + t)| / 1 :=
          div_le_div_of_nonneg_left (abs_nonneg _) one_pos hL1
      _ = |log (1 + t)| := div_one _
      _ ≤ 2 * |t| := hlogt_abs
  have ha_half : |a| ≤ 1 / 2 := by linarith
  have hloga := abs_log_one_add_sub_le ha_half
  have hloga' : a - 2 * a ^ 2 ≤ log (1 + a) := by
    have := (abs_le.mp hloga).1; linarith
  have ha2 : a ^ 2 ≤ 4 * t ^ 2 := by
    have : a ^ 2 = |a| ^ 2 := (sq_abs a).symm
    rw [this]
    have h0 := abs_nonneg a
    nlinarith [abs_nonneg t, sq_abs t]
  -- `a ≥ w − 2t²`, `w = t / log x = (θ − x)/(x log x)`
  have hw : (Chebyshev.theta x - x) / (x * log x) = t / log x := by
    rw [ht_def]; field_simp
  have ha_lower : t / log x - 2 * t ^ 2 ≤ a := by
    have h1 : t - 2 * t ^ 2 ≤ log (1 + t) := by
      have := (abs_le.mp hlog_t).1; linarith
    rw [ha_def, hθx1]
    have h2 : (t - 2 * t ^ 2) / log x ≤ log (1 + t) / log x :=
      div_le_div_of_nonneg_right h1 hL.le
    have h3 : 2 * t ^ 2 / log x ≤ 2 * t ^ 2 := by
      calc 2 * t ^ 2 / log x ≤ 2 * t ^ 2 / 1 :=
            div_le_div_of_nonneg_left (by positivity) one_pos hL1
        _ = 2 * t ^ 2 := div_one _
    have h4 : (t - 2 * t ^ 2) / log x = t / log x - 2 * t ^ 2 / log x := by ring
    linarith
  have key : -(10 * t ^ 2) ≤ log (nicolasFunction x) + mertensError x := by
    rw [log_nicolasFunction_add hθ, log_log_sub hx1 hθ, hw]
    linarith
  linarith

/-- **Sandwich**: `|log f(x) + D(x)| ≤ 10 (θ(x)/x − 1)²` for `x ≥ 3` and `|θ(x)/x − 1| ≤ 1/4`. -/
theorem abs_log_nicolasFunction_add_le {x : ℝ} (hx : 3 ≤ x)
    (hθx : |Chebyshev.theta x / x - 1| ≤ 1 / 4) :
    |log (nicolasFunction x) + mertensError x| ≤ 10 * (Chebyshev.theta x / x - 1) ^ 2 := by
  have hlow := neg_sub_le_log_nicolasFunction hx hθx
  have hθ : 1 < Chebyshev.theta x := by
    have h := (abs_le.mp hθx).1
    have hx0 : 0 < x := by linarith
    have : (3 / 4 : ℝ) ≤ Chebyshev.theta x / x := by linarith
    rw [le_div_iff₀ hx0] at this
    linarith
  have hup := log_nicolasFunction_le (by linarith) hθ
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg (Chebyshev.theta x / x - 1)]

/-- `θ(x)/x → 1`, so eventually `|θ(x)/x − 1| ≤ 1/4` and `θ(x) > 1`. -/
lemma eventually_theta_near :
    ∀ᶠ x : ℝ in atTop, |Chebyshev.theta x / x - 1| ≤ 1 / 4 ∧ 1 < Chebyshev.theta x := by
  have hθ : Tendsto (fun x => Chebyshev.theta x / x) atTop (𝓝 1) :=
    (isEquivalent_iff_tendsto_one (eventually_ne_atTop 0)).mp PNT.theta_isEquivalent
  have h1 : ∀ᶠ x : ℝ in atTop, |Chebyshev.theta x / x - 1| ≤ 1 / 4 := by
    have := (Metric.tendsto_nhds.mp hθ) (1 / 4) (by norm_num)
    filter_upwards [this] with x hx
    rw [Real.dist_eq] at hx
    exact hx.le
  filter_upwards [h1, eventually_ge_atTop 2] with x hx h2
  refine ⟨hx, ?_⟩
  have h := (abs_le.mp hx).1
  have hx0 : (0 : ℝ) < x := by linarith
  have : (3 / 4 : ℝ) ≤ Chebyshev.theta x / x := by linarith
  rw [le_div_iff₀ hx0] at this
  linarith

/-- **Nicolas's Ω₊ transfer**: if `|θ(x)/x − 1| ≤ C x^{−a}` eventually and `D(x) ≤ −c x^{−b}` for
arbitrarily large `x`, with `c > 0` and `b < 2a`, then `log f(x) ≥ (c/2) x^{−b}` for arbitrarily
large `x`. -/
theorem frequently_log_nicolasFunction_ge {a b c C : ℝ} (hc : 0 < c) (hab : b < 2 * a)
    (hθ : ∀ᶠ x : ℝ in atTop, |Chebyshev.theta x / x - 1| ≤ C * x ^ (-a))
    (hD : ∃ᶠ x : ℝ in atTop, mertensError x ≤ -(c * x ^ (-b))) :
    ∃ᶠ x : ℝ in atTop, c / 2 * x ^ (-b) ≤ log (nicolasFunction x) := by
  -- `20 C² x^{b − 2a} → 0`
  have hsmall : ∀ᶠ x : ℝ in atTop, 20 * C ^ 2 * x ^ (-(2 * a - b)) ≤ c := by
    have h0 := (tendsto_rpow_neg_atTop (by linarith : 0 < 2 * a - b)).const_mul (20 * C ^ 2)
    rw [mul_zero] at h0
    exact (h0.eventually (gt_mem_nhds hc)).mono fun _ h => h.le
  refine hD.mp ?_
  filter_upwards [hθ, hsmall, eventually_theta_near, eventually_ge_atTop 3] with x hxθ hxs hnear hx3
    hxD
  have hx0 : 0 < x := by linarith
  have hlow := neg_sub_le_log_nicolasFunction hx3 hnear.1
  -- `(θ/x − 1)² ≤ C² x^{−2a} = C² x^{−b} x^{−(2a − b)}`
  have hsq : (Chebyshev.theta x / x - 1) ^ 2 ≤ C ^ 2 * (x ^ (-b) * x ^ (-(2 * a - b))) := by
    have h1 : (Chebyshev.theta x / x - 1) ^ 2 ≤ (C * x ^ (-a)) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hxθ 2
    have h2 : (C * x ^ (-a)) ^ 2 = C ^ 2 * (x ^ (-b) * x ^ (-(2 * a - b))) := by
      rw [mul_pow, sq (x ^ (-a)), ← rpow_add hx0, ← rpow_add hx0]
      congr 2
      ring
    linarith
  have hpos : 0 < x ^ (-b) := rpow_pos_of_pos hx0 _
  have hmul : 10 * (C ^ 2 * (x ^ (-b) * x ^ (-(2 * a - b)))) ≤ c / 2 * x ^ (-b) := by
    have : 10 * (C ^ 2 * (x ^ (-b) * x ^ (-(2 * a - b)))) =
        (20 * C ^ 2 * x ^ (-(2 * a - b))) / 2 * x ^ (-b) := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_right (by linarith) hpos.le
  nlinarith

/-- From `log f(x) > 0` for arbitrarily large `x` to infinitely many failures of Nicolas's inequality. -/
theorem frequently_not_nicolasIneq_of_frequently
    (h : ∃ᶠ x : ℝ in atTop, 1 < nicolasFunction x) : ∃ᶠ k : ℕ in atTop, ¬ NicolasIneq k := by
  rw [frequently_atTop]
  intro K
  obtain ⟨x, hx, hf⟩ := frequently_atTop.mp h (max 2 (Nat.nth Nat.Prime K : ℝ))
  refine ⟨Nat.primeCounting ⌊x⌋₊, ?_, ?_⟩
  · have hp : Nat.nth Nat.Prime K ≤ ⌊x⌋₊ := Nat.le_floor ((le_max_right _ _).trans hx)
    have := Nat.monotone_primeCounting hp
    rw [primeCounting_nth] at this
    omega
  · rw [nicolasIneq_iff]
    exact not_lt.mpr hf.le

/-- **Nicolas's criterion fails infinitely often**, given the two analytic inputs of the `Ω₊` half: a
power saving `|θ(x)/x − 1| ≤ C x^{−a}` and `D(x) ≤ −c x^{−b}` for arbitrarily large `x`, `b < 2a`. -/
theorem frequently_not_nicolasIneq {a b c C : ℝ} (hc : 0 < c) (hab : b < 2 * a)
    (hθ : ∀ᶠ x : ℝ in atTop, |Chebyshev.theta x / x - 1| ≤ C * x ^ (-a))
    (hD : ∃ᶠ x : ℝ in atTop, mertensError x ≤ -(c * x ^ (-b))) :
    ∃ᶠ k : ℕ in atTop, ¬ NicolasIneq k := by
  apply frequently_not_nicolasIneq_of_frequently
  refine (frequently_log_nicolasFunction_ge hc hab hθ hD).mp ?_
  filter_upwards [eventually_theta_near, eventually_gt_atTop 0] with x hnear hx0 hlog
  have hpos : 0 < c / 2 * x ^ (-b) := by have := rpow_pos_of_pos hx0 (-b); positivity
  exact (log_pos_iff (nicolasFunction_pos hnear.2).le).mp (hpos.trans_le hlog)

/-- Under the same hypotheses, `NicolasStatement` (the right-hand side of Nicolas's criterion) is
false. -/
theorem not_nicolasStatement {a b c C : ℝ} (hc : 0 < c) (hab : b < 2 * a)
    (hθ : ∀ᶠ x : ℝ in atTop, |Chebyshev.theta x / x - 1| ≤ C * x ^ (-a))
    (hD : ∃ᶠ x : ℝ in atTop, mertensError x ≤ -(c * x ^ (-b))) :
    ¬ NicolasStatement := by
  intro h
  obtain ⟨k, hk, hk'⟩ := frequently_atTop.mp (frequently_not_nicolasIneq hc hab hθ hD) 1
  exact hk' (h k hk)

/-- **The easy (`Ω₋`) direction**, with no hypothesis on `θ`: if `D(x) > 0` for arbitrarily large
`x`, Nicolas's inequality holds for infinitely many `k`. -/
theorem frequently_nicolasIneq (hD : ∃ᶠ x : ℝ in atTop, 0 < mertensError x) :
    ∃ᶠ k : ℕ in atTop, NicolasIneq k := by
  rw [frequently_atTop]
  intro K
  have h : ∃ᶠ x : ℝ in atTop, nicolasFunction x < 1 := by
    refine hD.mp ?_
    filter_upwards [eventually_theta_near, eventually_gt_atTop 1] with x hnear hx1 hDx
    have hf := nicolasFunction_pos hnear.2
    have hle := log_nicolasFunction_le hx1 hnear.2
    exact (log_neg_iff hf).mp (by linarith)
  obtain ⟨x, hx, hf⟩ := frequently_atTop.mp h (max 2 (Nat.nth Nat.Prime K : ℝ))
  refine ⟨Nat.primeCounting ⌊x⌋₊, ?_, (nicolasIneq_iff x).mpr hf⟩
  have hp : Nat.nth Nat.Prime K ≤ ⌊x⌋₊ := Nat.le_floor ((le_max_right _ _).trans hx)
  have := Nat.monotone_primeCounting hp
  rw [primeCounting_nth] at this
  omega

end LeanClassics.NicolasOmega
