import LeanClassics.MertensThirdRH
import LeanClassics.Gronwall

/-!
# Mertens' third theorem with an explicit error, from a Dusart-type bound on `θ`

`ThetaDusart a Y`: `|θ(x) − x| ≤ a x / log² x` for every `x ≥ Y`.

* `log_Q_sub_le`: if `ThetaDusart a Y` with `Y ≥ 2`, then for every `y ≥ Y`, with `L = log y`,
  `log ∏_{p ≤ y} (1 − 1/p)⁻¹ − log log y − γ ≤ a (1/(2L²) + 4/(3L³))`.
* `mertensProd_le`: the same, exponentiated.

Proof. `MertensThirdRH.log_Q_eq`: `log Q(y) − log log y − γ = (P(y) − log log y − B) − tail`, and the tail
`∑_{p > y} (−log(1 − 1/p) − 1/p)` is `≥ 0`. `MertensSecondRH.error_eq`:
`P(y) − log log y − B = (S(y) − log y)/log y − ∫_y^∞ (S(t) − log t)/(t log² t) dt`, `S(t) = ∑_{p ≤ t} log p/p`.
Since `∫_y^∞ dt/(t log² t) = 1/log y`, this is `−∫_y^∞ D(t)/(t log² t) dt` with `D(t) = S(t) − S(y) − log(t/y)`.
Abel summation (`sum_mul_eq_sub_sub_integral_mul`) gives `S(t) − S(y) = θ(t)/t − θ(y)/y + ∫_y^t θ(u)/u² du`, so
`ThetaDusart` gives `−D(t) ≤ a/log² t + a/log² y + a/log y − a/log t`, and integrating against `1/(t log² t)`
gives `a/(3L³) + a/L³ + a/L² − a/(2L²)`.
-/

open Real MeasureTheory Set Filter

noncomputable section

namespace LeanClassics.MertensThirdTheta

open MertensSecond (S c h integrableOn_h integral_tail integrableOn_tail S_sub_log_bound)
open MertensSecondRH (P B error_eq)
open MertensThirdRH (Q log_Q_eq)

/-- **Dusart-type bound**: `|θ(x) − x| ≤ a x / log² x` for `x ≥ Y`. -/
def ThetaDusart (a Y : ℝ) : Prop :=
  ∀ x : ℝ, Y ≤ x → |Chebyshev.theta x - x| ≤ a * x / log x ^ 2

/-! ### The tail of `∑_p (−log(1 − 1/p) − 1/p)` is nonnegative -/

lemma dd_one_nonneg (n : ℕ) : 0 ≤ MertensThird.dd 1 n := by
  rw [MertensThird.dd_one]
  split_ifs with hp
  · have h2 : (2 : ℝ) ≤ n := by exact_mod_cast hp.two_le
    have h0 : 0 < 1 - 1 / (n : ℝ) := by
      have : 1 / (n : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) h2
      linarith
    have := Real.log_le_sub_one_of_pos h0
    linarith
  · exact le_rfl

lemma tail_nonneg (x : ℝ) :
    0 ≤ ∑' n, MertensThird.dd 1 n - ∑ n ∈ Finset.Icc 0 ⌊x⌋₊, MertensThird.dd 1 n := by
  have := (MertensThird.summable_dd le_rfl).sum_le_tsum (Finset.Icc 0 ⌊x⌋₊)
    (fun n _ => dd_one_nonneg n)
  linarith

lemma log_Q_sub_le_P (x : ℝ) :
    log (Q x) - log (log x) - eulerMascheroniConstant ≤ P x - log (log x) - B := by
  rw [log_Q_eq]; linarith [tail_nonneg x]

/-! ### Abel summation: `S(t) − S(y)` through `θ` -/

/-- `c'(k) = log k` on primes. -/
def cθ (k : ℕ) : ℝ := if k.Prime then Real.log k else 0

lemma sum_cθ (x : ℝ) : ∑ k ∈ Finset.Icc 0 ⌊x⌋₊, cθ k = Chebyshev.theta x := by
  rw [Chebyshev.theta_eq_sum_Icc, Finset.sum_filter]; rfl

lemma deriv_inv_fun : deriv (fun u : ℝ => u⁻¹) = fun u => -(u ^ 2)⁻¹ := by
  funext u; exact deriv_inv

lemma intOn_deriv {y t : ℝ} (hy : 0 < y) : IntegrableOn (deriv fun u : ℝ => u⁻¹) (Icc y t) := by
  rw [deriv_inv_fun]
  refine ContinuousOn.integrableOn_Icc ?_
  intro u hu
  have : u ≠ 0 := by linarith [hu.1]
  exact ((continuousAt_id.pow 2).inv₀ (pow_ne_zero 2 this)).neg.continuousWithinAt

lemma S_sub_S {y t : ℝ} (hy : 0 < y) (hyt : y ≤ t) :
    S t - S y = t⁻¹ * Chebyshev.theta t - y⁻¹ * Chebyshev.theta y +
      ∫ u in Ioc y t, (u ^ 2)⁻¹ * Chebyshev.theta u := by
  have habel := sum_mul_eq_sub_sub_integral_mul cθ (f := fun u : ℝ => u⁻¹) hy.le hyt
    (fun u hu => differentiableAt_inv (by linarith [hu.1])) (intOn_deriv hy)
  simp only [sum_cθ, deriv_inv_fun] at habel
  have hL : ∑ k ∈ Finset.Ioc ⌊y⌋₊ ⌊t⌋₊, (k : ℝ)⁻¹ * cθ k = S t - S y := by
    have hfl : ⌊y⌋₊ ≤ ⌊t⌋₊ := Nat.floor_le_floor hyt
    have hc := Finset.sum_Ioc_consecutive c (Nat.zero_le ⌊y⌋₊) hfl
    rw [S, S, Finset.Icc_eq_cons_Ioc (Nat.zero_le _), Finset.Icc_eq_cons_Ioc (Nat.zero_le _),
      Finset.sum_cons, Finset.sum_cons, ← hc]
    ring_nf
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [cθ, c]
    split_ifs <;> ring
  rw [hL] at habel
  rw [habel]
  have : ∫ u in Ioc y t, -(u ^ 2)⁻¹ * Chebyshev.theta u = -∫ u in Ioc y t, (u ^ 2)⁻¹ * Chebyshev.theta u := by
    rw [← integral_neg]; congr 1; funext u; ring
  rw [this]; ring

/-! ### Explicit tail integrals `∫_y^∞ dt/(t log^{n+2} t) = 1/((n+1) log^{n+1} y)` -/

lemma hasDerivAt_tailF (n : ℕ) {t : ℝ} (ht : 1 < t) :
    HasDerivAt (fun u => -((n + 1 : ℝ) * log u ^ (n + 1))⁻¹) (t⁻¹ / log t ^ (n + 2)) t := by
  have hl : 0 < log t := log_pos ht
  have ht0 : t ≠ 0 := by linarith
  have h1 : HasDerivAt (fun u => (n + 1 : ℝ) * log u ^ (n + 1))
      ((n + 1 : ℝ) * (((n + 1 : ℕ) : ℝ) * log t ^ n * t⁻¹)) t := by
    simpa using ((hasDerivAt_log ht0).pow (n + 1)).const_mul ((n : ℝ) + 1)
  have h2 := (h1.inv (by positivity)).neg
  refine h2.congr_deriv ?_
  push_cast
  field_simp
  ring

lemma tendsto_tailF (n : ℕ) :
    Tendsto (fun u => -((n + 1 : ℝ) * log u ^ (n + 1))⁻¹) atTop (nhds 0) := by
  have h : Tendsto (fun u => (n + 1 : ℝ) * log u ^ (n + 1)) atTop atTop :=
    Tendsto.const_mul_atTop (by positivity) ((tendsto_pow_atTop (by omega)).comp tendsto_log_atTop)
  simpa using (h.inv_tendsto_atTop).neg

lemma integrableOn_tailN (n : ℕ) {x : ℝ} (hx : 1 < x) :
    IntegrableOn (fun t => t⁻¹ / log t ^ (n + 2)) (Ioi x) :=
  integrableOn_Ioi_deriv_of_nonneg ((hasDerivAt_tailF n hx).continuousAt.continuousWithinAt)
    (fun t ht => hasDerivAt_tailF n (hx.trans ht))
    (fun t ht => by
      have : 1 < t := hx.trans ht
      have := log_pos this
      have : 0 < t := by linarith
      positivity)
    (tendsto_tailF n)

lemma integral_tailN (n : ℕ) {x : ℝ} (hx : 1 < x) :
    ∫ t in Ioi x, t⁻¹ / log t ^ (n + 2) = ((n + 1 : ℝ) * log x ^ (n + 1))⁻¹ := by
  rw [integral_Ioi_of_hasDerivAt_of_nonneg
    ((hasDerivAt_tailF n hx).continuousAt.continuousWithinAt)
    (fun t ht => hasDerivAt_tailF n (hx.trans ht))
    (fun t ht => by
      have : 1 < t := hx.trans ht
      have := log_pos this
      have : 0 < t := by linarith
      positivity)
    (tendsto_tailF n)]
  ring

/-! ### The lower bound for `D(t) = S(t) − S(y) − log(t/y)` -/

/-- Primitive of `1/u − a/(u log² u)`. -/
lemma hasDerivAt_G (a : ℝ) {u : ℝ} (hu : 1 < u) :
    HasDerivAt (fun v => log v + a / log v) (u⁻¹ - a * (u⁻¹ / log u ^ 2)) u := by
  have hl : 0 < log u := log_pos hu
  have hu0 : u ≠ 0 := by linarith
  have h1 := hasDerivAt_log hu0
  have h2 := (hasDerivAt_log hu0).inv hl.ne'
  have h3 := h1.add (h2.const_mul a)
  refine (h3.congr_deriv ?_)
  field_simp
  ring

lemma D_ge {a Y y t : ℝ} (hθ : ThetaDusart a Y) (hY : 2 ≤ Y) (hy : Y ≤ y) (hyt : y ≤ t) :
    -(a / log t ^ 2 + a / log y ^ 2 + a / log y - a / log t) ≤ S t - S y - (log t - log y) := by
  have hy2 : 2 ≤ y := hY.trans hy
  have hy0 : 0 < y := by linarith
  have hy1 : 1 < y := by linarith
  have ht1 : 1 < t := by linarith
  have ht0 : 0 < t := by linarith
  have hly : 0 < log y := log_pos hy1
  have hlt : 0 < log t := log_pos ht1
  rw [S_sub_S hy0 hyt]
  -- boundary terms
  have hbt : 1 - a / log t ^ 2 ≤ t⁻¹ * Chebyshev.theta t := by
    have := hθ t (hy.trans hyt)
    have h := (abs_le.mp this).1
    rw [inv_mul_eq_div, le_div_iff₀ ht0]
    have e : (1 - a / log t ^ 2) * t = t - a * t / log t ^ 2 := by ring
    rw [e]; linarith
  have hby : y⁻¹ * Chebyshev.theta y ≤ 1 + a / log y ^ 2 := by
    have := hθ y hy
    have h := (abs_le.mp this).2
    rw [inv_mul_eq_div, div_le_iff₀ hy0]
    have e : (1 + a / log y ^ 2) * y = y + a * y / log y ^ 2 := by ring
    rw [e]; linarith
  -- the integral
  have hint_lo : ∫ u in Ioc y t, (u⁻¹ - a * (u⁻¹ / log u ^ 2)) ≤
      ∫ u in Ioc y t, (u ^ 2)⁻¹ * Chebyshev.theta u := by
    refine setIntegral_mono_on ?_ ?_ measurableSet_Ioc fun u hu => ?_
    · refine (ContinuousOn.integrableOn_Icc ?_).mono_set Ioc_subset_Icc_self
      intro v hv
      have hv1 : 1 < v := by linarith [hv.1]
      have := (hasDerivAt_G a hv1).differentiableAt
      exact (by
        have hv0 : v ≠ 0 := by linarith
        have hl : log v ≠ 0 := (log_pos hv1).ne'
        exact (ContinuousAt.sub (continuousAt_inv₀ hv0)
          (continuousAt_const.mul ((continuousAt_inv₀ hv0).div
            ((continuousAt_log hv0).pow 2) (pow_ne_zero 2 hl)))).continuousWithinAt)
    · have := integrableOn_mul_sum_Icc cθ (m := 0) hy0.le (g := fun u : ℝ => (u ^ 2)⁻¹) (b := t)
        (by
          refine ContinuousOn.integrableOn_Icc fun v hv => ?_
          have hv0 : v ≠ 0 := by linarith [hv.1]
          exact ((continuous_pow 2).continuousAt.inv₀ (pow_ne_zero 2 hv0)).continuousWithinAt)
      simp only [sum_cθ] at this
      exact this.mono_set Ioc_subset_Icc_self
    · have hu1 : 1 < u := by linarith [hu.1]
      have hu0 : 0 < u := by linarith
      have hl : 0 < log u := log_pos hu1
      have := hθ u (hy.trans hu.1.le)
      have h := (abs_le.mp this).1
      have e : u⁻¹ - a * (u⁻¹ / log u ^ 2) = (u ^ 2)⁻¹ * (u - a * u / log u ^ 2) := by
        field_simp
      rw [e]
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hint_eq : ∫ u in Ioc y t, (u⁻¹ - a * (u⁻¹ / log u ^ 2)) =
      (log t + a / log t) - (log y + a / log y) := by
    rw [← intervalIntegral.integral_of_le hyt]
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun v => log v + a / log v) (fun u hu => ?_) ?_
    · rw [uIcc_of_le hyt] at hu
      exact hasDerivAt_G a (by linarith [hu.1])
    · refine (ContinuousOn.intervalIntegrable ?_)
      intro v hv
      rw [uIcc_of_le hyt] at hv
      have hv1 : 1 < v := by linarith [hv.1]
      have hv0 : v ≠ 0 := by linarith
      have hl : log v ≠ 0 := (log_pos hv1).ne'
      exact (ContinuousAt.sub (continuousAt_inv₀ hv0)
        (continuousAt_const.mul ((continuousAt_inv₀ hv0).div
          ((continuousAt_log hv0).pow 2) (pow_ne_zero 2 hl)))).continuousWithinAt
  rw [hint_eq] at hint_lo
  linarith

/-! ### The main estimate -/

theorem P_sub_le {a Y y : ℝ} (hθ : ThetaDusart a Y) (hY : 2 ≤ Y) (hy : Y ≤ y) :
    P y - log (log y) - B ≤ a * (1 / (2 * log y ^ 2) + 4 / (3 * log y ^ 3)) := by
  have hy2 : 2 ≤ y := hY.trans hy
  have hy1 : 1 < y := by linarith
  have hly : 0 < log y := log_pos hy1
  obtain ⟨K, -, hK⟩ := S_sub_log_bound
  rw [error_eq hy2]
  set c0 := S y - log y
  set L := log y
  -- pointwise lower bound for h on (y, ∞)
  set g : ℝ → ℝ := fun t => c0 * (t⁻¹ / log t ^ 2) -
    (a * (t⁻¹ / log t ^ (2 + 2)) + (a / L ^ 2 + a / L) * (t⁻¹ / log t ^ (0 + 2)) -
      a * (t⁻¹ / log t ^ (1 + 2))) with hg
  have hgi : IntegrableOn g (Ioi y) := by
    refine ((integrableOn_tail hy1).const_mul c0).sub ?_
    refine (((integrableOn_tailN 2 hy1).const_mul a).add
      ((integrableOn_tailN 0 hy1).const_mul _)).sub ((integrableOn_tailN 1 hy1).const_mul a)
  have hmono : ∫ t in Ioi y, g t ≤ ∫ t in Ioi y, h t := by
    refine setIntegral_mono_on hgi (integrableOn_h hK hy2) measurableSet_Ioi fun t ht => ?_
    have ht1 : 1 < t := hy1.trans ht
    have hlt : 0 < log t := log_pos ht1
    have ht0 : 0 < t := by linarith
    have hD := D_ge hθ hY hy (le_of_lt ht)
    simp only [hg, h]
    have e : S t - log t = c0 + (S t - S y - (log t - log y)) := by simp only [c0]; ring
    rw [e]
    have hw : 0 ≤ t⁻¹ / log t ^ 2 := by positivity
    have : c0 * (t⁻¹ / log t ^ 2) - (a * (t⁻¹ / log t ^ (2 + 2)) + (a / L ^ 2 + a / L) * (t⁻¹ / log t ^ (0 + 2)) -
        a * (t⁻¹ / log t ^ (1 + 2))) =
        (c0 - (a / log t ^ 2 + a / L ^ 2 + a / L - a / log t)) * (t⁻¹ / log t ^ 2) := by
      field_simp; ring
    rw [this, show t⁻¹ * (c0 + (S t - S y - (log t - log y))) / log t ^ 2 =
      (c0 + (S t - S y - (log t - log y))) * (t⁻¹ / log t ^ 2) by ring]
    exact mul_le_mul_of_nonneg_right (by linarith) hw
  have hgv : ∫ t in Ioi y, g t = c0 * L⁻¹ - (a * ((2 + 1 : ℝ) * L ^ (2 + 1))⁻¹ +
      (a / L ^ 2 + a / L) * ((0 + 1 : ℝ) * L ^ (0 + 1))⁻¹ - a * ((1 + 1 : ℝ) * L ^ (1 + 1))⁻¹) := by
    simp only [hg]
    rw [integral_sub ((integrableOn_tail hy1).const_mul c0), integral_const_mul, integral_tail hy1,
      integral_sub, integral_add, integral_const_mul, integral_const_mul, integral_const_mul,
      integral_tailN 2 hy1, integral_tailN 0 hy1, integral_tailN 1 hy1]
    · push_cast; ring
    · exact (integrableOn_tailN 2 hy1).const_mul a
    · exact (integrableOn_tailN 0 hy1).const_mul _
    · exact ((integrableOn_tailN 2 hy1).const_mul a).add ((integrableOn_tailN 0 hy1).const_mul _)
    · exact (integrableOn_tailN 1 hy1).const_mul a
    · exact (((integrableOn_tailN 2 hy1).const_mul a).add
        ((integrableOn_tailN 0 hy1).const_mul _)).sub ((integrableOn_tailN 1 hy1).const_mul a)
  rw [hgv] at hmono
  have : L⁻¹ * c0 - ∫ t in Ioi y, h t ≤ (a * ((2 + 1 : ℝ) * L ^ (2 + 1))⁻¹ +
      (a / L ^ 2 + a / L) * ((0 + 1 : ℝ) * L ^ (0 + 1))⁻¹ - a * ((1 + 1 : ℝ) * L ^ (1 + 1))⁻¹) := by
    linarith
  refine this.trans (le_of_eq ?_)
  field_simp
  ring

/-- **Explicit Mertens' third theorem from `ThetaDusart`**: for `y ≥ Y ≥ 2`, with `L = log y`,
`log ∏_{p ≤ y} (1 − 1/p)⁻¹ ≤ log log y + γ + a (1/(2L²) + 4/(3L³))`. -/
theorem log_Q_sub_le {a Y y : ℝ} (hθ : ThetaDusart a Y) (hY : 2 ≤ Y) (hy : Y ≤ y) :
    log (Q y) - log (log y) - eulerMascheroniConstant ≤ a * (1 / (2 * log y ^ 2) + 4 / (3 * log y ^ 3)) :=
  (log_Q_sub_le_P y).trans (P_sub_le hθ hY hy)

/-- Exponentiated: `∏_{p ≤ y} (1 − 1/p)⁻¹ ≤ e^γ log y · exp(a (1/(2L²) + 4/(3L³)))`. -/
theorem mertensProd_le {a Y y : ℝ} (hθ : ThetaDusart a Y) (hY : 2 ≤ Y) (hy : Y ≤ y) :
    Gronwall.mertensProd y ≤
      exp eulerMascheroniConstant * log y * exp (a * (1 / (2 * log y ^ 2) + 4 / (3 * log y ^ 3))) := by
  have hy1 : 1 < y := by linarith
  have hly : 0 < log y := log_pos hy1
  have h := log_Q_sub_le hθ hY hy
  have hQ : Gronwall.mertensProd y = Q y := rfl
  rw [hQ]
  have hQ0 := MertensThirdRH.Q_pos y
  have : log (Q y) ≤ log (exp eulerMascheroniConstant * log y *
      exp (a * (1 / (2 * log y ^ 2) + 4 / (3 * log y ^ 3)))) := by
    rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity), log_exp, log_exp]
    linarith
  exact (log_le_log_iff hQ0 (by positivity)).mp this

end LeanClassics.MertensThirdTheta
