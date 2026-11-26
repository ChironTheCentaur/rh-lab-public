/-
**Nyman–Beurling on every zero-free half-plane.** For `1/2 ≤ b < 1`,

  ζ has no zero with Re s > b  ⇔  for every σ > b, `1` is a limit in `L²((0, 1), x^{2σ−1} dx)` of
                                  Nyman functions `∑ c_k {θ_k/x}`, `θ_k = 1/(k+1)`, `∑ c_k θ_k = 0`

(`zeroFreeRight_iff_nymanWeighted`). At `b = 1/2` the weight is `x⁰ = 1` and this is Nyman's criterion
`Nyman.Converse.riemannHypothesis_iff_nyman` (with integer dilations, `NymanConverse`). The mathematics is
Beurling's (PNAS 41 (1955) 312–314, the `L^p` form with `p = 1/b`; the weighted `L²` form is Bagchi's `H²(C_σ)`
statement through Mellin–Plancherel); what is new here is the Lean proof at every `b`.

Proof.
* `⇐` (`zeroFreeRight_of_nymanWeighted_gen`): `Nyman.riemannHypothesis_of_nyman` with a weight. A zero `ρ` with
  `b < Re ρ < 1` gives `∫₀¹ (1 − f(x)) x^{ρ−1} dx = 1/ρ` (`Converse.mellin_nyman`), and for `b < σ < Re ρ`,
  `|1 − f| x^{Re ρ − 1} = (|1 − f| x^{σ − 1/2}) · x^{Re ρ − σ − 1/2} ≤ (t |1 − f|² x^{2σ−1} + x^{2Re ρ − 2σ − 1}/t)/2`
  bounds `1/|ρ|` by the weighted norm. Zeros with `Re ρ ≥ 1` do not exist (Mathlib).
* `⇒` (`nymanWeighted_of_zeroFreeRight`) on the line `Re s = σ ∈ (b, 1)`: `NymanConverse`'s argument with the line
  moved from `1/2` to `σ`. Plancherel on `Re s = σ` is the `1/2` one applied to `g(x) x^{σ−1/2}`
  (`integral_norm_sq_mellin_weighted`). Since the line lies strictly inside the zero-free region, RH's three
  uses are replaced by: `|ζ(σ + it)| ≤ C(1 + |t|)^{1/16}` from `LogZetaSigmaB.abs_log_norm_zeta_le_b`
  (`zeta_line_bound_b`); `|1/ζ| ≤ C(1 + |t|)^η` uniformly on `Re s ≥ b + 2δ` from `MertensB.G_bound_b`
  (`G_bound_ext`), which also dominates `1 − ζ(s)/ζ(s + ε)` uniformly in `ε` (so no ratio lemma and no
  null-set-of-zeros step); and the smoothed Möbius sums approximate `1/ζ` on `Re w = σ + ε`
  (`smoothed_inv_zeta_b`, `Nyman.Smooth.smoothed_inv_zeta` with `G_bound_ext`). Lines `σ ≥ 1` follow from a line
  below 1 because the weight `x^{2σ−1}` decreases in `σ` on `(0, 1]`.
-/
import LeanClassics.NymanConverse
import LeanClassics.MertensB
import LeanClassics.LogZetaSigmaB

open Complex Real Set Filter Topology MeasureTheory
open scoped ArithmeticFunction.Moebius

noncomputable section

namespace LeanClassics.NymanB

open LeanClassics.SBMGen (ZeroFreeRight)

/-- **Weighted Nyman density on the line `σ`**: `1` is a limit in `L²((0, 1), x^{2σ−1} dx)` of
`∑ c_k {θ_k / x}` with `θ_k = 1/(k+1)` and `∑ c_k θ_k = 0`. -/
def NymanWeighted (σ : ℝ) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ (n : ℕ) (c : Fin n → ℂ),
    ∑ k : Fin n, c k * ((1 / ((k : ℝ) + 1) : ℝ) : ℂ) = 0 ∧
    ∫ x in Ioc (0 : ℝ) 1,
      ‖1 - ∑ k : Fin n, c k * ((Int.fract ((1 / ((k : ℝ) + 1)) / x) : ℝ) : ℂ)‖ ^ 2 * x ^ (2 * σ - 1) < η

/-! ### 1. Weighted density ⇒ no zeros right of `b` -/

lemma rpow_sq_eq {x : ℝ} (hx : 0 ≤ x) (a : ℝ) : (x ^ a) ^ 2 = x ^ (2 * a) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx, mul_comm]
  norm_num

lemma integrableOn_rpow_Ioc {a : ℝ} (ha : -1 < a) :
    IntegrableOn (fun x : ℝ => x ^ a) (Ioc (0 : ℝ) 1) :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1
    (intervalIntegral.intervalIntegrable_rpow' ha)

/-- A bounded measurable function times `x^a`, `a > −1`, is integrable on `(0, 1]`. -/
lemma integrableOn_bdd_mul_rpow {g : ℝ → ℝ} (hg : Measurable g) {M : ℝ}
    (hM : ∀ x ∈ Ioc (0 : ℝ) 1, |g x| ≤ M) {a : ℝ} (ha : -1 < a) :
    IntegrableOn (fun x : ℝ => g x * x ^ a) (Ioc (0 : ℝ) 1) := by
  refine ((integrableOn_rpow_Ioc ha).const_mul M).mono'
    (hg.mul (measurable_id.pow_const a)).aestronglyMeasurable
    ((ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun x hx => ?_))
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg hx.1.le a)]
  exact mul_le_mul_of_nonneg_right (hM x hx) (Real.rpow_nonneg hx.1.le a)

/-- **Weighted Nyman (Beurling), sufficient direction, any dilations.** If for every `σ ∈ (b, 1)` the
constant `1` is a limit in `L²((0, 1), x^{2σ−1} dx)` of `∑ c_k {θ_k/x}` (`0 < θ_k ≤ 1`, `∑ c_k θ_k = 0`),
then ζ has no zero with `Re s > b`. -/
theorem zeroFreeRight_of_nymanWeighted_gen {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ σ : ℝ, b < σ → σ < 1 → ∀ ε : ℝ, 0 < ε → ∃ (n : ℕ) (c : Fin n → ℂ) (θ : Fin n → ℝ),
      (∀ k, 0 < θ k ∧ θ k ≤ 1) ∧ ∑ k, c k * (θ k : ℂ) = 0 ∧
      ∫ x in Ioc (0 : ℝ) 1,
        ‖1 - ∑ k, c k * ((Int.fract (θ k / x) : ℝ) : ℂ)‖ ^ 2 * x ^ (2 * σ - 1) < ε) :
    ZeroFreeRight b := by
  intro ρ hz
  by_contra hρb
  push Not at hρb
  have hρ1 : ρ.re < 1 := by
    by_contra h1
    exact riemannZeta_ne_zero_of_one_le_re (not_lt.mp h1) hz
  have hρpos : 0 < ρ.re := by linarith
  have hρ0 : ρ ≠ 0 := fun h => by simp [h] at hρpos
  have hnρ : 0 < ‖ρ‖ := norm_pos_iff.2 hρ0
  set σ : ℝ := (b + ρ.re) / 2 with hσ
  have hbσ : b < σ := by rw [hσ]; linarith
  have hσρ : σ < ρ.re := by rw [hσ]; linarith
  have hσ1 : σ < 1 := by linarith
  have hσ0 : 0 < σ := by linarith
  -- B = ∫₀¹ x^{2 Re ρ − 2σ − 1}
  have hBint : IntegrableOn (fun x : ℝ => x ^ (2 * ρ.re - 2 * σ - 1)) (Ioc 0 1) :=
    integrableOn_rpow_Ioc (by linarith)
  set B : ℝ := ∫ x in Ioc (0 : ℝ) 1, x ^ (2 * ρ.re - 2 * σ - 1) with hB
  have hB0 : 0 ≤ B := setIntegral_nonneg measurableSet_Ioc fun x hx => by
    have : (0 : ℝ) < x := hx.1
    positivity
  set a : ℝ := 1 / ‖ρ‖ with ha
  have ha0 : 0 < a := by positivity
  set t : ℝ := 2 * (B + 1) / a with ht
  have ht0 : 0 < t := by positivity
  obtain ⟨n, c, θ, hθ, hsum, hA⟩ := h σ hbσ hσ1 (a / (2 * t)) (by positivity)
  set g : ℝ → ℂ := fun x => 1 - ∑ k, c k * ((Int.fract (θ k / x) : ℝ) : ℂ) with hg
  have hfm : ∀ k, Measurable (fun x : ℝ => ((Int.fract (θ k / x) : ℝ) : ℂ)) := fun k =>
    Complex.measurable_ofReal.comp (measurable_fract.comp (measurable_const.div measurable_id))
  have hgm : Measurable g :=
    measurable_const.sub (Finset.measurable_fun_sum _ fun k _ => measurable_const.mul (hfm k))
  have hgb : ∀ x, ‖g x‖ ≤ 1 + ∑ k, ‖c k‖ := fun x => by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_one]
    refine add_le_add le_rfl ((norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_))
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (Nyman.norm_fract_le _)
  have hg2 : IntegrableOn (fun x => ‖g x‖ ^ 2 * x ^ (2 * σ - 1)) (Ioc (0 : ℝ) 1) := by
    refine integrableOn_bdd_mul_rpow (hgm.norm.pow_const 2) (M := (1 + ∑ k, ‖c k‖) ^ 2)
      (fun x _ => ?_) (by linarith)
    rw [abs_of_nonneg (by positivity)]
    exact pow_le_pow_left₀ (norm_nonneg _) (hgb x) 2
  -- the identity ∫₀¹ g(x) x^{ρ−1} dx = 1/ρ
  have hid : ∫ x in Ioc (0 : ℝ) 1, g x * (x : ℂ) ^ (ρ - 1) = 1 / ρ := by
    simp only [hg]
    rw [Nyman.Converse.mellin_nyman c θ hθ hsum hρpos hρ1, hz]
    simp
  -- the weighted Cauchy–Schwarz bound
  have hamgm : ∀ u v : ℝ, u * v ≤ (t * u ^ 2 + v ^ 2 / t) / 2 := fun u v => by
    have key : (t * u ^ 2 + v ^ 2 / t) / 2 - u * v = (t * u - v) ^ 2 / (2 * t) := by
      field_simp; ring
    have : 0 ≤ (t * u - v) ^ 2 / (2 * t) := by positivity
    linarith
  have hpt : ∀ x ∈ Ioc (0 : ℝ) 1, ‖g x * (x : ℂ) ^ (ρ - 1)‖ ≤
      (t * (‖g x‖ ^ 2 * x ^ (2 * σ - 1)) + x ^ (2 * ρ.re - 2 * σ - 1) / t) / 2 := by
    intro x hx
    have hx0 : 0 < x := hx.1
    have e1 : ‖(x : ℂ) ^ (ρ - 1)‖ = x ^ (σ - 1 / 2) * x ^ (ρ.re - σ - 1 / 2) := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hx0, ← Real.rpow_add hx0]
      congr 1; simp; ring
    have e2 : (‖g x‖ * x ^ (σ - 1 / 2)) ^ 2 = ‖g x‖ ^ 2 * x ^ (2 * σ - 1) := by
      rw [mul_pow, rpow_sq_eq hx0.le, show 2 * (σ - 1 / 2) = 2 * σ - 1 by ring]
    have e3 : (x ^ (ρ.re - σ - 1 / 2)) ^ 2 = x ^ (2 * ρ.re - 2 * σ - 1) := by
      rw [rpow_sq_eq hx0.le]
      congr 1; ring
    rw [norm_mul, e1, ← e2, ← e3, ← mul_assoc]
    exact hamgm _ _
  have hbound : ‖∫ x in Ioc (0 : ℝ) 1, g x * (x : ℂ) ^ (ρ - 1)‖ ≤
      (t * ∫ x in Ioc (0 : ℝ) 1, ‖g x‖ ^ 2 * x ^ (2 * σ - 1)) / 2 + B / t / 2 := by
    refine (norm_integral_le_integral_norm _).trans ?_
    have hR : IntegrableOn (fun x : ℝ =>
        (t * (‖g x‖ ^ 2 * x ^ (2 * σ - 1)) + x ^ (2 * ρ.re - 2 * σ - 1) / t) / 2) (Ioc 0 1) :=
      ((hg2.const_mul t).add (hBint.div_const t)).div_const 2
    calc ∫ x in Ioc (0 : ℝ) 1, ‖g x * (x : ℂ) ^ (ρ - 1)‖
        ≤ ∫ x in Ioc (0 : ℝ) 1,
            (t * (‖g x‖ ^ 2 * x ^ (2 * σ - 1)) + x ^ (2 * ρ.re - 2 * σ - 1) / t) / 2 := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun x => norm_nonneg _) hR
            ((ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall hpt))
      _ = (t * ∫ x in Ioc (0 : ℝ) 1, ‖g x‖ ^ 2 * x ^ (2 * σ - 1)) / 2 + B / t / 2 := by
          rw [integral_div, integral_add (hg2.const_mul t) (hBint.div_const t), integral_const_mul,
            integral_div]
          ring
  rw [hid, norm_div, norm_one] at hbound
  have h1 : t * (∫ x in Ioc (0 : ℝ) 1, ‖g x‖ ^ 2 * x ^ (2 * σ - 1)) < a / 2 := by
    have := mul_lt_mul_of_pos_left hA ht0
    calc _ < t * (a / (2 * t)) := this
      _ = a / 2 := by field_simp
  have h2 : B / t ≤ a / 2 := by
    rw [ht, div_le_iff₀ (by positivity)]
    field_simp
    nlinarith
  have : 1 / ‖ρ‖ < 1 / ‖ρ‖ := by
    calc 1 / ‖ρ‖ ≤ _ := hbound
      _ < a / 2 / 2 + a / 2 / 2 + a / 2 := by linarith
      _ = 1 / ‖ρ‖ := by rw [ha]; ring
  exact lt_irrefl _ this

/-- **Weighted Nyman, sufficient direction** (integer dilations). -/
theorem zeroFreeRight_of_nymanWeighted {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ σ : ℝ, b < σ → σ < 1 → NymanWeighted σ) : ZeroFreeRight b := by
  refine zeroFreeRight_of_nymanWeighted_gen hb fun σ hbσ hσ1 ε hε => ?_
  obtain ⟨n, c, hsum, hint⟩ := h σ hbσ hσ1 ε hε
  refine ⟨n, c, fun k => 1 / ((k : ℝ) + 1), fun k => ⟨by positivity, ?_⟩, hsum, hint⟩
  rw [div_le_one (by positivity)]
  linarith [(Nat.cast_nonneg (k : ℕ) : (0 : ℝ) ≤ k)]

/-! ### 2. Bounds inside the zero-free region -/

/-- `|ζ(σ + it)| ≤ C (1 + |t|)^{1/16}` on a line `b < σ < 1` inside the zero-free region. -/
lemma zeta_line_bound_b {b : ℝ} (hH : ZeroFreeRight b) (hb : 0 < b) {σ : ℝ} (hbσ : b < σ)
    (hσ1 : σ < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, ‖riemannZeta (σ + t * I)‖ ≤ C * (1 + |t|) ^ (1 / 16 : ℝ) := by
  obtain ⟨C, T₀, hC⟩ := LogZetaSigmaB.abs_log_norm_zeta_le_b hH hb hbσ hσ1
  set θ : ℝ := (1 - σ) / (1 - b) with hθ
  have hθ1 : θ < 1 := by rw [hθ, div_lt_one (by linarith)]; linarith
  have hθ0 : 0 ≤ θ := div_nonneg (by linarith) (by linarith)
  have hev : ∀ᶠ T : ℝ in atTop, 16 * max C 0 ≤ Real.log T ^ (1 - θ) :=
    ((tendsto_rpow_atTop (by linarith)).comp Real.tendsto_log_atTop).eventually_ge_atTop _
  obtain ⟨T₁, hT₁⟩ := eventually_atTop.mp hev
  set T : ℝ := max (max T₀ T₁) (Real.exp (Real.exp 1)) with hT
  have hpos : ∀ t : ℝ, T ≤ t → ‖riemannZeta (σ + t * I)‖ ≤ (1 + |t|) ^ (1 / 16 : ℝ) := by
    intro t ht
    have ht0 : T₀ ≤ t := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) ht
    have ht1 : T₁ ≤ t := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) ht
    have hte : Real.exp (Real.exp 1) ≤ t := le_trans (le_max_right _ _) ht
    have htpos : 0 < t := lt_of_lt_of_le (Real.exp_pos _) hte
    have hL : Real.exp 1 ≤ Real.log t := by
      have := Real.log_le_log (Real.exp_pos _) hte
      rwa [Real.log_exp] at this
    have hL0 : 0 < Real.log t := lt_of_lt_of_le (Real.exp_pos 1) hL
    have hLL : 1 ≤ Real.log (Real.log t) := by
      have := Real.log_le_log (Real.exp_pos _) hL
      rwa [Real.log_exp] at this
    by_cases hz : riemannZeta (σ + t * I) = 0
    · rw [hz, norm_zero]; positivity
    have hn : 0 < ‖riemannZeta (σ + t * I)‖ := norm_pos_iff.mpr hz
    have hLθ : 0 ≤ Real.log t ^ θ := Real.rpow_nonneg hL0.le θ
    have h1 : Real.log ‖riemannZeta (σ + t * I)‖ ≤ Real.log t / 16 := by
      have hb1 := (le_abs_self _).trans (hC t ht0)
      have hq : Real.log t ^ θ / Real.log (Real.log t) ≤ Real.log t ^ θ :=
        div_le_self hLθ hLL
      have hmax : C * (Real.log t ^ θ / Real.log (Real.log t)) ≤ max C 0 * Real.log t ^ θ :=
        calc C * (Real.log t ^ θ / Real.log (Real.log t))
            ≤ max C 0 * (Real.log t ^ θ / Real.log (Real.log t)) :=
              mul_le_mul_of_nonneg_right (le_max_left _ _) (div_nonneg hLθ (by linarith))
          _ ≤ max C 0 * Real.log t ^ θ := mul_le_mul_of_nonneg_left hq (le_max_right _ _)
      have hsplit : Real.log t ^ (1 - θ) * Real.log t ^ θ = Real.log t := by
        rw [← Real.rpow_add hL0]; simp
      have h16 : 16 * max C 0 * Real.log t ^ θ ≤ Real.log t :=
        calc 16 * max C 0 * Real.log t ^ θ ≤ Real.log t ^ (1 - θ) * Real.log t ^ θ :=
              mul_le_mul_of_nonneg_right (hT₁ t ht1) hLθ
          _ = Real.log t := hsplit
      linarith
    have h2 : ‖riemannZeta (σ + t * I)‖ ≤ t ^ (1 / 16 : ℝ) := by
      rw [Real.rpow_def_of_pos htpos, ← Real.exp_log hn]
      exact Real.exp_le_exp.mpr (by linarith)
    refine h2.trans (Real.rpow_le_rpow htpos.le ?_ (by norm_num))
    rw [abs_of_pos htpos]; linarith
  have hall : ∀ t : ℝ, T ≤ |t| → ‖riemannZeta (σ + t * I)‖ ≤ (1 + |t|) ^ (1 / 16 : ℝ) := by
    intro t ht
    rcases le_or_gt 0 t with h0 | h0
    · rw [abs_of_nonneg h0] at ht; exact hpos t ht
    · rw [abs_of_neg h0] at ht
      have hconj : (starRingEnd ℂ) ((σ : ℂ) + ((-t : ℝ) : ℂ) * I) = (σ : ℂ) + t * I := by
        apply Complex.ext <;> simp
      rw [← hconj, riemannZeta_conj, Complex.norm_conj]
      have := hpos (-t) ht
      rwa [abs_neg] at this
  have hcont : ContinuousOn (fun t : ℝ => riemannZeta (σ + t * I)) (Icc (-T) T) := by
    intro t _
    refine ContinuousAt.continuousWithinAt ?_
    have hne : (σ : ℂ) + t * I ≠ 1 := by
      intro h; have := congrArg Complex.re h; simp at this; linarith
    exact ContinuousAt.comp (g := riemannZeta) (differentiableAt_riemannZeta hne).continuousAt
      (by fun_prop)
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  refine ⟨max 1 M, le_trans zero_le_one (le_max_left _ _), fun t => ?_⟩
  have hu : 1 ≤ (1 + |t|) ^ (1 / 16 : ℝ) := Real.one_le_rpow (by linarith [abs_nonneg t])
    (by norm_num)
  have hC0 : 0 ≤ max 1 M := le_trans zero_le_one (le_max_left _ _)
  rcases le_or_gt |t| T with htT | htT
  · calc ‖riemannZeta (σ + t * I)‖ ≤ M := hM t (abs_le.mp htT)
      _ ≤ max 1 M := le_max_right _ _
      _ ≤ _ := le_mul_of_one_le_right hC0 hu
  · calc ‖riemannZeta (σ + t * I)‖ ≤ (1 + |t|) ^ (1 / 16 : ℝ) := hall t htT.le
      _ ≤ max 1 M * (1 + |t|) ^ (1 / 16 : ℝ) :=
          le_mul_of_one_le_left (by positivity) (le_max_left _ _)

/-- `|1/ζ| ≤ C (1 + |t|)^η` uniformly on the half-plane `Re s ≥ b + 2δ` (`MertensB.G_bound_b` up to
`Re s = 2`, and `|ζ| ≥ 1/3` beyond). -/
lemma G_bound_ext {b : ℝ} (hH : ZeroFreeRight b) (hb₀ : 1 / 2 ≤ b) (hb₁ : b < 1) {δ : ℝ}
    (hδ0 : 0 < δ) (hδ : δ ≤ (1 - b) / 4) {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ σ t : ℝ, b + 2 * δ ≤ σ →
      ‖MertensRH.G (σ + t * I)‖ ≤ C * (1 + |t|) ^ η := by
  obtain ⟨C, hC0, hC⟩ := MertensB.G_bound_b hH hb₀ hb₁ hδ0 hδ hη
  have hM0 : 0 ≤ max C 3 := le_trans hC0 (le_max_left _ _)
  refine ⟨max C 3, hM0, fun σ t hσ => ?_⟩
  have hu : 1 ≤ (1 + |t|) ^ η := Real.one_le_rpow (by linarith [abs_nonneg t]) hη.le
  rcases le_or_gt σ 2 with h2 | h2
  · exact (hC σ t hσ h2).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  · have hre : (2 : ℝ) ≤ ((σ : ℂ) + t * I).re := by simp; linarith
    have hne : (σ : ℂ) + t * I ≠ 1 := by
      intro h; have := congrArg Complex.re h; simp at this; linarith
    rw [MertensRH.G_eq hne, norm_inv]
    have hlo := RHLindelof.norm_zeta_ge hre
    calc ‖riemannZeta (σ + t * I)‖⁻¹ ≤ (1 / 3 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hlo
      _ = 3 := by norm_num
      _ ≤ max C 3 := le_max_right _ _
      _ ≤ max C 3 * (1 + |t|) ^ η := le_mul_of_one_le_right hM0 hu

/-! ### 3. Smoothed Möbius sums approximate `1/ζ` on `Re w = b + ε` -/

local notation "𝓜" => mellin

variable {ν : ℝ → ℝ}

/-- The line `Re w = b + ε`. -/
abbrev wB (b ε τ : ℝ) : ℂ := ((b + ε : ℝ) : ℂ) + τ * I

lemma H_differentiableAt_b {b : ℝ} (hH : ZeroFreeRight b) (hb₀ : 1 / 2 ≤ b) (hb₁ : b < 1)
    (hν : Continuous ν) (suppν : ν.support ⊆ Icc (1 / 2) 2) {κ N : ℝ} (hN : 0 < N) {w z : ℂ}
    (hz : b < (w + z).re) : DifferentiableAt ℂ (Nyman.Smooth.H ν κ N w) z := by
  unfold Nyman.Smooth.H
  refine ((Nyman.Smooth.mellin_nu_differentiableAt hν suppν _).comp z
    ((differentiableAt_id).const_mul _) |>.mul ?_).mul ?_
  · exact (differentiableAt_id (x := z)).const_cpow (Or.inl (by exact_mod_cast hN.ne'))
  · exact (MertensB.G_differentiableAt_b hH hb₀ hb₁ hz).comp z ((differentiableAt_id).const_add w)

lemma H_div_bound_b {b : ℝ} (hH : ZeroFreeRight b) (hb₀ : 1 / 2 ≤ b) (hb₁ : b < 1)
    (diffν : ContDiff ℝ 1 ν) (suppν : ν.support ⊆ Icc (1 / 2) 2) {κ : ℝ} (hκ : 0 < κ) (hκ1 : κ < 1)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1 - b) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ N : ℝ, 0 < N → ∀ τ : ℝ, ∀ z : ℂ, -(ε / 2) ≤ z.re → z.re ≤ 5 / 4 →
      z ≠ 0 → ‖Nyman.Smooth.H ν κ N (wB b ε τ) z / z‖ ≤
        K * N ^ z.re * (1 + |τ|) ^ (1 / 8 : ℝ) * ((1 + |z.im|) ^ (1 / 8 : ℝ) / ‖z‖ ^ 2) := by
  obtain ⟨C, hC0, hC⟩ := Nyman.Smooth.mellin_nu_bounds diffν suppν
  obtain ⟨CG, hCG0, hG⟩ := G_bound_ext hH hb₀ hb₁ (δ := ε / 4) (by positivity) (by linarith)
    (η := 1 / 8) (by norm_num)
  refine ⟨C / κ * CG, by positivity, fun N hN τ z h1 h2 hz => ?_⟩
  have hzn : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hre : ((κ : ℂ) * z).re = κ * z.re := by simp
  have hε2 : ε ≤ 1 / 2 := by linarith
  obtain ⟨-, hM⟩ := hC ((κ : ℂ) * z) (by rw [hre]; nlinarith) (by rw [hre]; nlinarith)
  have hκz : ‖(κ : ℂ) * z‖ = κ * ‖z‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hκ]
  rw [hκz] at hM
  have hM' : ‖𝓜 (fun x ↦ (ν x : ℂ)) (κ * z)‖ ≤ C / κ / ‖z‖ := by
    rw [div_div, le_div_iff₀ (by positivity)]; linarith
  have hwz : wB b ε τ + z = ((b + ε + z.re : ℝ) : ℂ) + ((τ + z.im : ℝ) : ℂ) * I := by
    apply Complex.ext <;> simp
  have hGb := hG (b + ε + z.re) (τ + z.im) (by linarith)
  rw [← hwz] at hGb
  have hsplit := Nyman.Smooth.one_add_abs_add_rpow_le (p := 1 / 8) (by norm_num) τ z.im
  have hNz : ‖(N : ℂ) ^ z‖ = N ^ z.re := Complex.norm_cpow_eq_rpow_re_of_pos hN z
  unfold Nyman.Smooth.H
  rw [norm_div, norm_mul, norm_mul, hNz]
  have hG' : ‖MertensRH.G (wB b ε τ + z)‖ ≤
      CG * ((1 + |τ|) ^ (1 / 8 : ℝ) * (1 + |z.im|) ^ (1 / 8 : ℝ)) :=
    hGb.trans (mul_le_mul_of_nonneg_left hsplit hCG0)
  calc ‖𝓜 (fun x ↦ (ν x : ℂ)) (κ * z)‖ * N ^ z.re * ‖MertensRH.G (wB b ε τ + z)‖ / ‖z‖
      ≤ C / κ / ‖z‖ * N ^ z.re *
          (CG * ((1 + |τ|) ^ (1 / 8 : ℝ) * (1 + |z.im|) ^ (1 / 8 : ℝ))) / ‖z‖ := by
        gcongr
    _ = _ := by field_simp

/-- **Smoothed Möbius sums approximate `G = 1/ζ` on `Re w = b + ε`, up to and including `Re w = 1`**:
`|∑ μ(n) n^{−w} S(n/N) − G(w)| ≤ C N^{−ε/2} (1 + |τ|)^{1/8}` for `w = b + ε + iτ`, `0 < ε ≤ 1 − b`, `N ≥ 1`,
where `G = MertensRH.G` is `1/ζ` off `s = 1` and `G(1) = 0`. At `ε = 1 − b, τ = 0` this is
`|∑ μ(n) n^{−1} S(n/N)| ≤ C N^{−(1−b)/2}` (`smoothed_mobius_one_b`). -/
theorem smoothed_G_b {b : ℝ} (hH : ZeroFreeRight b) (hb₀ : 1 / 2 ≤ b) (hb₁ : b < 1)
    (diffν : ContDiff ℝ 1 ν) (νpos : ∀ x > 0, 0 ≤ ν x) (suppν : ν.support ⊆ Icc (1 / 2) 2)
    (mass_one : ∫ x in Ioi (0 : ℝ), ν x / x = 1) {κ : ℝ} (hκ : 0 < κ) (hκ1 : κ < 1)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1 - b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℝ, 1 ≤ N → ∀ τ : ℝ,
      ‖(∑' n : ℕ, (μ n : ℂ) * (n : ℂ) ^ (-wB b ε τ) * (Smooth1 ν κ (n / N) : ℂ)) -
        MertensRH.G (wB b ε τ)‖ ≤ C * N ^ (-(ε / 2)) * (1 + |τ|) ^ (1 / 8 : ℝ) := by
  obtain ⟨K, hK0, hK⟩ := H_div_bound_b hH hb₀ hb₁ diffν suppν hκ hκ1 hε hε1
  set a : ℝ := -(ε / 2) with ha
  have ha0 : a < 0 := by rw [ha]; linarith
  set m : ℝ := min |a| 1 with hm
  have hm0 : 0 < m := lt_min (abs_pos.mpr ha0.ne) one_pos
  have hJint : Integrable (fun y : ℝ => (1 + |y|) ^ (-(15 / 8 : ℝ))) := by
    have : Integrable (fun x : ℝ => (1 + ‖x‖) ^ (-(15 / 8 : ℝ))) :=
      integrable_one_add_norm (by simp; norm_num)
    simpa [Real.norm_eq_abs] using this
  set J : ℝ := ∫ y : ℝ, (1 + |y|) ^ (-(15 / 8 : ℝ)) with hJ
  have hJ0 : 0 ≤ J := integral_nonneg fun y => by positivity
  refine ⟨K * (4 / m ^ 2) * J / (2 * π), by positivity, fun N hN τ => ?_⟩
  have hN0 : 0 < N := by linarith
  set w : ℂ := wB b ε τ with hw
  have hwre : w.re = b + ε := by simp [hw]
  set f : ℂ → ℂ := fun z => Nyman.Smooth.H ν κ N w z / z with hf
  have hHd : ∀ z : ℂ, -(3 / 4 * ε) < z.re → DifferentiableAt ℂ (Nyman.Smooth.H ν κ N w) z :=
    fun z hz => H_differentiableAt_b hH hb₀ hb₁ diffν.continuous suppν hN0
      (by simp [hwre]; linarith)
  have hline : ∀ σ₀ : ℝ, σ₀ ≠ 0 → a ≤ σ₀ → σ₀ ≤ 5 / 4 → ∀ y : ℝ,
      ‖f (σ₀ + y * I)‖ ≤ K * N ^ σ₀ * (1 + |τ|) ^ (1 / 8 : ℝ) * (4 / (min |σ₀| 1) ^ 2) *
        (1 + |y|) ^ (-(15 / 8 : ℝ)) := by
    intro σ₀ hσ₀ h1 h2 y
    have hz : (σ₀ : ℂ) + y * I ≠ 0 := by
      intro h; apply hσ₀; simpa using congrArg Complex.re h
    have hb := hK N hN0 τ (σ₀ + y * I) (by simpa using h1) (by simpa using h2) hz
    simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
      add_zero, add_im, mul_im, zero_add] at hb
    calc ‖f (σ₀ + y * I)‖ ≤ K * N ^ σ₀ * (1 + |τ|) ^ (1 / 8 : ℝ) *
          ((1 + |y|) ^ (1 / 8 : ℝ) / ‖(σ₀ : ℂ) + y * I‖ ^ 2) := hb
      _ ≤ K * N ^ σ₀ * (1 + |τ|) ^ (1 / 8 : ℝ) *
          (4 / (min |σ₀| 1) ^ 2 * (1 + |y|) ^ (-(15 / 8 : ℝ))) :=
          mul_le_mul_of_nonneg_left (Nyman.Smooth.line_weight hσ₀ y) (by positivity)
      _ = _ := by ring
  have hcont : ∀ σ₀ : ℝ, σ₀ ≠ 0 → a ≤ σ₀ → Continuous (fun y : ℝ => f (σ₀ + y * I)) := by
    intro σ₀ hσ₀ h1
    refine continuous_iff_continuousAt.mpr fun y => ?_
    have hz : (σ₀ : ℂ) + y * I ≠ 0 := by
      intro h; apply hσ₀; simpa using congrArg Complex.re h
    have hc : ContinuousAt (fun y : ℝ => (σ₀ : ℂ) + y * I) y := by fun_prop
    refine ContinuousAt.comp (f := fun y : ℝ => (σ₀ : ℂ) + y * I) (g := f) ?_ hc
    exact ((hHd _ (by simp; linarith)).div differentiableAt_id hz).continuousAt
  have hint : ∀ σ₀ : ℝ, σ₀ ≠ 0 → a ≤ σ₀ → σ₀ ≤ 5 / 4 →
      Integrable (fun y : ℝ => f (σ₀ + y * I)) := fun σ₀ hσ₀ h1 h2 =>
    (hJint.const_mul _).mono' (hcont σ₀ hσ₀ h1).aestronglyMeasurable
      (ae_of_all _ (hline σ₀ hσ₀ h1 h2))
  set U : Set ℂ := {z : ℂ | -(3 / 4 * ε) < z.re} with hU
  have hUo : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hU0 : (0 : ℂ) ∈ U := by simp [hU]; linarith
  have hdsl : DifferentiableOn ℂ (dslope (Nyman.Smooth.H ν κ N w) 0) U :=
    (differentiableOn_dslope (hUo.mem_nhds hU0)).mpr fun z hz =>
      (hHd z hz).differentiableWithinAt
  have hshift := Nyman.Smooth.vertical_shift_pole (f := f) (g := dslope (Nyman.Smooth.H ν κ N w) 0)
    (a := a) (b := 5 / 4) (R := Nyman.Smooth.H ν κ N w 0) ha0 (by norm_num)
    (fun s h1 _ => hdsl.differentiableAt (hUo.mem_nhds (by simp [hU]; linarith)))
    (fun s hs _ _ => by
      rw [hf, dslope_of_ne _ hs, slope_def_field, sub_zero]
      field_simp; ring)
    (hint a ha0.ne le_rfl (by linarith)) (hint (5 / 4) (by norm_num) (by linarith) le_rfl)
    (by
      intro η hη
      set B : ℝ := K * N ^ (5 / 4 : ℝ) * (1 + |τ|) ^ (1 / 8 : ℝ) with hB
      have hB0 : 0 ≤ B := by positivity
      refine ⟨max 1 (2 * B / η), fun T hT σ hσ => ?_⟩
      have hT1 : 1 ≤ |T| := (le_max_left _ _).trans hT
      have hz : (σ : ℂ) + T * I ≠ 0 := by
        intro h; have := congrArg Complex.im h; simp at this; rw [this] at hT1; norm_num at hT1
      have hb := hK N hN0 τ (σ + T * I) (by simpa using hσ.1) (by simpa using hσ.2) hz
      simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
        add_zero, add_im, mul_im, zero_add] at hb
      have hzT : |T| ≤ ‖(σ : ℂ) + T * I‖ := by
        have := Complex.abs_im_le_norm ((σ : ℂ) + T * I); simpa using this
      have hNσ : N ^ σ ≤ N ^ (5 / 4 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN hσ.2
      have hT0 : 0 < |T| := by linarith
      calc ‖f (σ + T * I)‖ ≤ K * N ^ σ * (1 + |τ|) ^ (1 / 8 : ℝ) *
            ((1 + |T|) ^ (1 / 8 : ℝ) / ‖(σ : ℂ) + T * I‖ ^ 2) := hb
        _ ≤ B * ((1 + |T|) ^ (1 / 8 : ℝ) / ‖(σ : ℂ) + T * I‖ ^ 2) := by
            rw [hB]; gcongr
        _ ≤ 2 * B / |T| := Nyman.Smooth.decay_aux hB0 hT1 hzT
        _ ≤ η := by
            rw [div_le_iff₀ hT0]
            have := (le_max_right _ _).trans hT
            rw [div_le_iff₀ hη] at this
            linarith)
  have hper := Nyman.Smooth.perron_bounded diffν νpos suppν mass_one hκ hκ1 hN0 (σ := 5 / 4)
    (by norm_num) (by norm_num) (a := Nyman.Smooth.tw w) (Nyman.Smooth.tw_zero w)
    (Nyman.Smooth.norm_tw_le (by rw [hwre]; linarith))
  have hright : (∫ t : ℝ, f ((5 / 4 : ℝ) + t * I)) =
      2 * π * ∑' n : ℕ, Nyman.Smooth.tw w n * (Smooth1 ν κ (n / N) : ℂ) := by
    rw [← hper]
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    have hre : 0 < ((5 / 4 : ℝ) + t * I : ℂ).re := by simp
    have hwz : 1 < (w + ((5 / 4 : ℝ) + t * I)).re := by simp [hwre]; linarith
    simp only [hf]
    rw [Nyman.Smooth.H_div_eq diffν suppν hκ hre hwz, Nyman.Smooth.tsum_tw hwz]
  have hH0 : Nyman.Smooth.H ν κ N w 0 = MertensRH.G w := by
    simp [Nyman.Smooth.H, Nyman.Smooth.mellin_nu_zero mass_one]
  rw [hright, hH0] at hshift
  have hsum : (∑' n : ℕ, (μ n : ℂ) * (n : ℂ) ^ (-w) * (Smooth1 ν κ (n / N) : ℂ)) =
      ∑' n : ℕ, Nyman.Smooth.tw w n * (Smooth1 ν κ (n / N) : ℂ) := rfl
  have hpi : (2 * π : ℂ) ≠ 0 := by
    have := Real.pi_pos; exact mul_ne_zero two_ne_zero (by exact_mod_cast this.ne')
  have key : (∑' n : ℕ, Nyman.Smooth.tw w n * (Smooth1 ν κ (n / N) : ℂ)) - MertensRH.G w =
      (∫ t : ℝ, f (a + t * I)) / (2 * π) := by
    rw [eq_div_iff hpi]; linear_combination hshift
  have hleft : ‖∫ t : ℝ, f (a + t * I)‖ ≤
      K * N ^ a * (1 + |τ|) ^ (1 / 8 : ℝ) * (4 / m ^ 2) * J := by
    rw [hJ, ← integral_const_mul]
    exact norm_integral_le_of_norm_le (hJint.const_mul _)
      (ae_of_all _ (hline a ha0.ne le_rfl (by linarith)))
  have hpin : ‖(2 * π : ℂ)‖ = 2 * π := by
    rw [norm_mul, Complex.norm_two, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
  rw [hsum, key, norm_div, hpin, div_le_iff₀ (by positivity)]
  calc ‖∫ t : ℝ, f (a + t * I)‖ ≤ K * N ^ a * (1 + |τ|) ^ (1 / 8 : ℝ) * (4 / m ^ 2) * J := hleft
    _ = K * (4 / m ^ 2) * J / (2 * π) * N ^ (-(ε / 2)) * (1 + |τ|) ^ (1 / 8 : ℝ) * (2 * π) := by
        rw [ha]; field_simp

/-- **Given no zeros right of `b`, smoothed Möbius sums approximate `1/ζ` on `Re w = b + ε`**:
`|∑ μ(n) n^{−w} S(n/N) − 1/ζ(w)| ≤ C N^{−ε/2} (1 + |τ|)^{1/8}` for `w = b + ε + iτ`, `N ≥ 1`.
`Nyman.Smooth.smoothed_inv_zeta` with `1/2` replaced by `b`. -/
theorem smoothed_inv_zeta_b {b : ℝ} (hH : ZeroFreeRight b) (hb₀ : 1 / 2 ≤ b) (hb₁ : b < 1)
    (diffν : ContDiff ℝ 1 ν) (νpos : ∀ x > 0, 0 ≤ ν x) (suppν : ν.support ⊆ Icc (1 / 2) 2)
    (mass_one : ∫ x in Ioi (0 : ℝ), ν x / x = 1) {κ : ℝ} (hκ : 0 < κ) (hκ1 : κ < 1)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1 - b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℝ, 1 ≤ N → ∀ τ : ℝ,
      ‖(∑' n : ℕ, (μ n : ℂ) * (n : ℂ) ^ (-wB b ε τ) * (Smooth1 ν κ (n / N) : ℂ)) -
        (riemannZeta (wB b ε τ))⁻¹‖ ≤ C * N ^ (-(ε / 2)) * (1 + |τ|) ^ (1 / 8 : ℝ) := by
  obtain ⟨C, hC0, hC⟩ := smoothed_G_b hH hb₀ hb₁ diffν νpos suppν mass_one hκ hκ1 hε hε1.le
  refine ⟨C, hC0, fun N hN τ => ?_⟩
  have hw1 : wB b ε τ ≠ 1 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  rw [← MertensRH.G_eq hw1]
  exact hC N hN τ

/-- **The smoothed sum `∑ μ(n) n^{−1} S(n/N)` is `O(N^{−(1−b)/2})`** given no zeros right of `b`
(`smoothed_G_b` at `w = 1`, where `G(1) = 0`). -/
theorem smoothed_mobius_one_b {b : ℝ} (hH : ZeroFreeRight b) (hb₀ : 1 / 2 ≤ b) (hb₁ : b < 1)
    (diffν : ContDiff ℝ 1 ν) (νpos : ∀ x > 0, 0 ≤ ν x) (suppν : ν.support ⊆ Icc (1 / 2) 2)
    (mass_one : ∫ x in Ioi (0 : ℝ), ν x / x = 1) {κ : ℝ} (hκ : 0 < κ) (hκ1 : κ < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℝ, 1 ≤ N →
      ‖∑' n : ℕ, (μ n : ℂ) * (n : ℂ) ^ (-(1 : ℂ)) * (Smooth1 ν κ (n / N) : ℂ)‖ ≤
        C * N ^ (-((1 - b) / 2)) := by
  obtain ⟨C, hC0, hC⟩ := smoothed_G_b hH hb₀ hb₁ diffν νpos suppν mass_one hκ hκ1
    (ε := 1 - b) (by linarith) le_rfl
  refine ⟨C, hC0, fun N hN => ?_⟩
  have hw : wB b (1 - b) 0 = 1 := by apply Complex.ext <;> simp
  have hG1 : MertensRH.G 1 = 0 := by simp [MertensRH.G]
  have h := hC N hN 0
  rw [hw, hG1, sub_zero] at h
  simpa using h

/-! ### 4. Plancherel on the line `Re s = σ` -/

/-- `s(ξ) = σ + 2πiξ`. -/
abbrev sB (σ ξ : ℝ) : ℂ := (σ : ℂ) + 2 * Real.pi * ξ * I

lemma sB_eq (σ ξ : ℝ) : sB σ ξ = (σ : ℂ) + ((2 * π * ξ : ℝ) : ℂ) * I := by
  simp [sB]

lemma sB_re (σ ξ : ℝ) : (sB σ ξ).re = σ := by simp [sB]

/-- **Plancherel in Mellin form on `Re s = σ ≥ 1/2`.** For `g` measurable and bounded on `(0, 1]`,
`∫₀¹ |g(x)|² x^{2σ−1} dx = ∫ |∫₀¹ g(x) x^{σ + 2πiξ − 1} dx|² dξ` (the `σ = 1/2` identity applied to
`g(x) x^{σ−1/2}`). -/
theorem integral_norm_sq_mellin_weighted {g : ℝ → ℂ} (hg : Measurable g) {B : ℝ}
    (hB : ∀ x ∈ Ioc (0 : ℝ) 1, ‖g x‖ ≤ B) {σ : ℝ} (hσ : 1 / 2 ≤ σ) :
    ∫ x in Ioc (0 : ℝ) 1, ‖g x‖ ^ 2 * x ^ (2 * σ - 1) =
      ∫ ξ : ℝ, ‖∫ x in Ioc (0 : ℝ) 1, g x * (x : ℂ) ^ (sB σ ξ - 1)‖ ^ 2 := by
  set g' : ℝ → ℂ := fun x => g x * (x : ℂ) ^ (((σ - 1 / 2 : ℝ)) : ℂ) with hg'
  have hg'm : Measurable g' := hg.mul (Complex.measurable_ofReal.pow_const _)
  have hnorm : ∀ x ∈ Ioc (0 : ℝ) 1, ‖g' x‖ = ‖g x‖ * x ^ (σ - 1 / 2) := by
    intro x hx
    simp only [hg']
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx.1, ofReal_re]
  have hB' : ∀ x ∈ Ioc (0 : ℝ) 1, ‖g' x‖ ≤ B := by
    intro x hx
    rw [hnorm x hx]
    have h1 : x ^ (σ - 1 / 2) ≤ 1 := Real.rpow_le_one hx.1.le hx.2 (by linarith)
    calc ‖g x‖ * x ^ (σ - 1 / 2) ≤ ‖g x‖ * 1 := mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
      _ ≤ B := by rw [mul_one]; exact hB x hx
  have h := Nyman.Plancherel.integral_norm_sq_mellin hg'm hB'
  have hl : ∫ x in Ioc (0 : ℝ) 1, ‖g' x‖ ^ 2 =
      ∫ x in Ioc (0 : ℝ) 1, ‖g x‖ ^ 2 * x ^ (2 * σ - 1) := by
    refine setIntegral_congr_fun measurableSet_Ioc fun x hx => ?_
    rw [hnorm x hx, mul_pow, rpow_sq_eq hx.1.le, show 2 * (σ - 1 / 2) = 2 * σ - 1 by ring]
  have hr : ∀ ξ : ℝ, ∫ x in Ioc (0 : ℝ) 1, g' x * (x : ℂ) ^ (Nyman.Plancherel.sLine ξ - 1) =
      ∫ x in Ioc (0 : ℝ) 1, g x * (x : ℂ) ^ (sB σ ξ - 1) := by
    intro ξ
    refine setIntegral_congr_fun measurableSet_Ioc fun x hx => ?_
    have hx0 : (x : ℂ) ≠ 0 := by exact_mod_cast hx.1.ne'
    simp only [hg']
    rw [mul_assoc, ← Complex.cpow_add _ _ hx0]
    congr 2
    simp only [Nyman.Plancherel.sLine, sB]
    push_cast
    ring
  rw [← hl, h]
  simp_rw [hr]

/-! ### 5. No zeros right of `b` ⇒ weighted density on every line `b < σ < 1` -/

lemma norm_sB_ge {σ : ℝ} (hσ : 0 < σ) (ξ : ℝ) :
    min σ 1 * (1 + |2 * π * ξ|) / 2 ≤ ‖sB σ ξ‖ := by
  have h1 : |(sB σ ξ).re| ≤ ‖sB σ ξ‖ := Complex.abs_re_le_norm _
  have h2 : |(sB σ ξ).im| ≤ ‖sB σ ξ‖ := Complex.abs_im_le_norm _
  have him : (sB σ ξ).im = 2 * π * ξ := by simp [sB]
  rw [sB_re, abs_of_pos hσ] at h1
  rw [him] at h2
  have hm1 : min σ 1 ≤ 1 := min_le_right _ _
  have hmσ : min σ 1 ≤ σ := min_le_left _ _
  have hm0 : 0 < min σ 1 := lt_min hσ one_pos
  have hu := abs_nonneg (2 * π * ξ)
  have : min σ 1 * |2 * π * ξ| ≤ |2 * π * ξ| := mul_le_of_le_one_left hu hm1
  nlinarith

lemma sq_div_le_B {σ : ℝ} (hσ : 0 < σ) {ξ : ℝ} {X : ℂ} {B p : ℝ}
    (hX : ‖X‖ ≤ B * (1 + |2 * π * ξ|) ^ p) :
    ‖X / sB σ ξ‖ ^ 2 ≤ 4 / (min σ 1) ^ 2 * B ^ 2 * (1 + |2 * π * ξ|) ^ (2 * p - 2) := by
  have hs := norm_sB_ge hσ ξ
  set u : ℝ := 1 + |2 * π * ξ| with hu
  set m := min σ 1 with hm
  have hm0 : 0 < m := lt_min hσ one_pos
  have hu0 : 0 < u := by positivity
  have hs0 : 0 < ‖sB σ ξ‖ := lt_of_lt_of_le (by positivity) hs
  rw [norm_div, div_pow]
  have hnum : ‖X‖ ^ 2 ≤ (B * u ^ p) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hX 2
  have hden : (m * u / 2) ^ 2 ≤ ‖sB σ ξ‖ ^ 2 := pow_le_pow_left₀ (by positivity) hs 2
  have hpow : (B * u ^ p) ^ 2 / (m * u / 2) ^ 2 = 4 / m ^ 2 * B ^ 2 * u ^ (2 * p - 2) := by
    have e1 : u ^ (2 * p - 2) = (u ^ p) ^ 2 / u ^ 2 := by
      rw [Real.rpow_sub hu0, mul_comm 2 p, Real.rpow_mul hu0.le]
      simp only [Real.rpow_two]
    rw [e1]
    field_simp
    ring
  calc ‖X‖ ^ 2 / ‖sB σ ξ‖ ^ 2 ≤ (B * u ^ p) ^ 2 / (m * u / 2) ^ 2 :=
        div_le_div₀ (by positivity) hnum (by positivity) hden
    _ = _ := hpow

lemma continuous_zeta_sB {σ : ℝ} (hσ : σ ≠ 1) :
    Continuous (fun ξ : ℝ => riemannZeta (sB σ ξ)) := by
  refine continuous_iff_continuousAt.mpr fun ξ => ?_
  have hne : sB σ ξ ≠ 1 := by
    intro h; have := congrArg Complex.re h; rw [sB_re] at this; simp at this; exact hσ this
  exact ContinuousAt.comp (g := riemannZeta) (differentiableAt_riemannZeta hne).continuousAt
    (by fun_prop)

lemma sB_add (σ ξ ε : ℝ) : sB σ ξ + (ε : ℂ) = sB (σ + ε) ξ := by
  simp [sB]; ring

open Nyman.Converse in
/-- **No zeros right of `b` ⇒ weighted Nyman density on every line `b < σ < 1`.** -/
theorem nymanWeighted_of_zeroFreeRight_lt_one {b : ℝ} (hH : ZeroFreeRight b) (hb₀ : 1 / 2 ≤ b)
    (hb₁ : b < 1) {σ : ℝ} (hbσ : b < σ) (hσ1 : σ < 1) : NymanWeighted σ := by
  intro η hη
  have hσ0 : 0 < σ := by linarith
  have ⟨ν, ContDiffν, ν_nonneg', suppν, ν_massOne'⟩ := SmoothExistence
  have diffν : ContDiff ℝ 1 ν := ContDiffν.of_le (by simp)
  have νpos : ∀ x > 0, 0 ≤ ν x := fun x _ ↦ ν_nonneg' x
  have mass_one : ∫ x in Ioi 0, ν x / x = 1 := by
    rwa [← MeasureTheory.integral_Ici_eq_integral_Ioi]
  set A₀ : ℝ := 4 / (min σ 1) ^ 2 with hA₀
  have hA₀0 : 0 ≤ A₀ := by positivity
  obtain ⟨C₁, hC₁, hζ⟩ := zeta_line_bound_b hH (by linarith) hbσ hσ1
  have hζξ : ∀ ξ : ℝ, ‖riemannZeta (sB σ ξ)‖ ≤ C₁ * (1 + |2 * π * ξ|) ^ (1 / 16 : ℝ) :=
    fun ξ => by rw [sB_eq]; exact hζ _
  set δ : ℝ := min ((σ - b) / 2) ((1 - b) / 4) with hδ
  have hδ0 : 0 < δ := lt_min (by linarith) (by linarith)
  obtain ⟨CG, hCG, hG⟩ := G_bound_ext hH hb₀ hb₁ hδ0 (min_le_right _ _) (η := 1 / 16)
    (by norm_num)
  set ε₀ : ℝ := min (1 / 4) ((1 - σ) / 2) with hε₀
  have hε₀0 : 0 < ε₀ := lt_min (by norm_num) (by linarith)
  have hε₀σ : σ + ε₀ < 1 := by
    have : ε₀ ≤ (1 - σ) / 2 := min_le_right _ _
    linarith
  have hGε : ∀ ε : ℝ, 0 ≤ ε → ε ≤ ε₀ → ∀ ξ : ℝ,
      ‖(riemannZeta (sB σ ξ + ε))⁻¹‖ ≤ CG * (1 + |2 * π * ξ|) ^ (1 / 16 : ℝ) := by
    intro ε hε hεε ξ
    have hne : sB σ ξ + ε ≠ 1 := by
      intro h; have := congrArg Complex.re h; rw [sB_add, sB_re] at this; simp at this; linarith
    rw [← MertensRH.G_eq hne, sB_add, sB_eq]
    refine hG _ _ ?_
    have : δ ≤ (σ - b) / 2 := min_le_left _ _
    linarith
  have hzε : ∀ ε : ℝ, 0 ≤ ε → ∀ ξ : ℝ, riemannZeta (sB σ ξ + ε) ≠ 0 := by
    intro ε hε ξ
    refine SBMGen.zeta_ne_zero hH ?_
    rw [sB_add, sB_re]; linarith
  have hsne : ∀ ξ : ℝ, sB σ ξ ≠ 0 := fun ξ h => by
    have := congrArg Complex.re h; rw [sB_re] at this; simp at this; linarith
  set J₂ : ℝ := ∫ ξ : ℝ, (1 + |2 * π * ξ|) ^ (-(13 / 8 : ℝ)) with hJ₂
  set J₃ : ℝ := ∫ ξ : ℝ, (1 + |2 * π * ξ|) ^ (-(15 / 8 : ℝ)) with hJ₃
  -- the first term, by dominated convergence as ε → 0
  set F₁ : ℝ → ℝ → ℝ := fun ε ξ =>
    ‖(1 - riemannZeta (sB σ ξ) / riemannZeta (sB σ ξ + ε)) / sB σ ξ‖ ^ 2 with hF₁
  have hcont₁ : ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → Continuous (F₁ ε) := by
    intro ε hε hεε
    have hz0 : Continuous fun ξ : ℝ => riemannZeta (sB σ ξ) := continuous_zeta_sB (by linarith)
    have hzε' : Continuous fun ξ : ℝ => riemannZeta (sB σ ξ + ε) := by
      simp_rw [sB_add]; exact continuous_zeta_sB (by linarith)
    have hs : Continuous fun ξ : ℝ => sB σ ξ := by unfold sB; fun_prop
    exact ((continuous_const.sub (hz0.div hzε' (hzε ε hε.le))).div hs hsne).norm.pow 2
  set B₁ : ℝ := 1 + C₁ * CG with hB₁
  have hbound₁ : ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → ∀ ξ : ℝ,
      F₁ ε ξ ≤ A₀ * B₁ ^ 2 * (1 + |2 * π * ξ|) ^ (-(7 / 4 : ℝ)) := by
    intro ε hε hεε ξ
    set u : ℝ := 1 + |2 * π * ξ| with hu
    have hu1 : 1 ≤ u ^ (1 / 8 : ℝ) := Real.one_le_rpow (by rw [hu]; linarith [abs_nonneg (2 * π * ξ)])
      (by norm_num)
    have hr : ‖riemannZeta (sB σ ξ) / riemannZeta (sB σ ξ + ε)‖ ≤ C₁ * CG * u ^ (1 / 8 : ℝ) := by
      rw [div_eq_mul_inv, norm_mul]
      calc ‖riemannZeta (sB σ ξ)‖ * ‖(riemannZeta (sB σ ξ + ε))⁻¹‖
          ≤ (C₁ * u ^ (1 / 16 : ℝ)) * (CG * u ^ (1 / 16 : ℝ)) :=
            mul_le_mul (hζξ ξ) (hGε ε hε.le hεε ξ) (norm_nonneg _) (by positivity)
        _ = C₁ * CG * (u ^ (1 / 16 : ℝ) * u ^ (1 / 16 : ℝ)) := by ring
        _ = C₁ * CG * u ^ (1 / 8 : ℝ) := by
            rw [← Real.rpow_add (by positivity)]; norm_num
    have hX : ‖1 - riemannZeta (sB σ ξ) / riemannZeta (sB σ ξ + ε)‖ ≤ B₁ * u ^ (1 / 8 : ℝ) := by
      calc _ ≤ ‖(1 : ℂ)‖ + ‖riemannZeta (sB σ ξ) / riemannZeta (sB σ ξ + ε)‖ := norm_sub_le _ _
        _ ≤ 1 * u ^ (1 / 8 : ℝ) + C₁ * CG * u ^ (1 / 8 : ℝ) := by
            rw [norm_one]; linarith
        _ = B₁ * u ^ (1 / 8 : ℝ) := by rw [hB₁]; ring
    have h := sq_div_le_B hσ0 hX
    rw [show 2 * (1 / 8 : ℝ) - 2 = -(7 / 4) by norm_num] at h
    exact h
  set εs : ℕ → ℝ := fun j => ε₀ / ((j : ℝ) + 1) with hεs
  have hεs0 : ∀ j, 0 < εs j := fun j => by positivity
  have hεsle : ∀ j, εs j ≤ ε₀ := fun j => by
    rw [hεs]; exact div_le_self hε₀0.le (by linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)])
  have hεslim : Tendsto εs atTop (𝓝 0) := by
    have := tendsto_one_div_add_atTop_nhds_zero_nat.const_mul ε₀
    simp only [mul_zero] at this
    refine this.congr fun j => ?_
    rw [hεs]; ring
  have hT1 : Tendsto (fun j => ∫ ξ, F₁ (εs j) ξ) atTop (𝓝 0) := by
    have := tendsto_integral_of_dominated_convergence
      (F := fun j ξ => F₁ (εs j) ξ) (f := fun _ => (0 : ℝ))
      (fun ξ => A₀ * B₁ ^ 2 * (1 + |2 * π * ξ|) ^ (-(7 / 4 : ℝ)))
      (fun j => (hcont₁ _ (hεs0 j) (hεsle j)).aestronglyMeasurable)
      ((integrable_weight (by norm_num)).const_mul _)
      (fun j => ae_of_all _ fun ξ => by
        rw [Real.norm_of_nonneg (by positivity)]
        exact hbound₁ _ (hεs0 j) (hεsle j) ξ)
      (ae_of_all _ fun ξ => by
        have hξ : riemannZeta (sB σ ξ) ≠ 0 := by simpa using hzε 0 le_rfl ξ
        have hne : sB σ ξ ≠ 1 := fun h => by
          have := congrArg Complex.re h; rw [sB_re] at this; simp at this; linarith
        have h1 : Tendsto (fun j => riemannZeta (sB σ ξ + (εs j : ℂ))) atTop
            (𝓝 (riemannZeta (sB σ ξ))) := by
          have h2 : Tendsto (fun j => sB σ ξ + (εs j : ℂ)) atTop (𝓝 (sB σ ξ + ((0 : ℝ) : ℂ))) :=
            tendsto_const_nhds.add ((continuous_ofReal.tendsto 0).comp hεslim)
          rw [ofReal_zero, add_zero] at h2
          exact ((differentiableAt_riemannZeta hne).continuousAt.tendsto).comp h2
        have h3 := (((tendsto_const_nhds (x := (1 : ℂ))).sub
          ((tendsto_const_nhds (x := riemannZeta (sB σ ξ))).div h1 hξ)).div_const
            (sB σ ξ)).norm.pow 2
        rw [div_self hξ, sub_self, zero_div, norm_zero] at h3
        simpa [hF₁] using h3)
    simpa using this
  have hT3lim : Tendsto (fun j => A₀ * (C₁ * (2 * εs j)) ^ 2 * J₃) atTop (𝓝 0) := by
    have := ((((hεslim.const_mul 2).const_mul C₁).pow 2).const_mul A₀).mul_const J₃
    simpa using this
  obtain ⟨j, hj1, hj3⟩ := ((hT1.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < η / 9))).and
    (hT3lim.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < η / 9)))).exists
  set ε : ℝ := εs j with hεdef
  have hε : 0 < ε := hεs0 j
  have hεε : ε ≤ ε₀ := hεsle j
  -- the second and third terms: choose N
  obtain ⟨C₂, hC₂, hsm⟩ := smoothed_inv_zeta_b hH hb₀ hb₁ diffν νpos suppν mass_one
    (κ := 1 / 2) (by norm_num) (by norm_num) (ε := σ - b + ε) (by linarith) (by linarith)
  set e₂ : ℝ := (σ - b + ε) / 2 with he₂
  have he₂0 : 0 < e₂ := by rw [he₂]; linarith
  have hT2lim : Tendsto (fun N : ℝ => A₀ * (C₁ * C₂ * N ^ (-e₂)) ^ 2 * J₂) atTop (𝓝 0) := by
    have := (((tendsto_rpow_neg_atTop he₂0).const_mul (C₁ * C₂)).pow 2
      |>.const_mul A₀).mul_const J₂
    simpa using this
  have hDlim := Metric.tendsto_nhds.mp (D_tendsto ν suppν νpos mass_one hε) ε hε
  obtain ⟨N, hN1, hN2, hN3⟩ := ((eventually_ge_atTop (1 : ℝ)).and
    ((hT2lim.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < η / 9))).and hDlim)).exists
  have hN0 : 0 < N := by linarith
  have hM : 0 < Mn N := Nat.ceil_pos.mpr (by linarith)
  have hD1 : ‖D ν N (1 + ε)‖ ≤ 2 * ε := by
    rw [dist_eq_norm] at hN3
    have := norm_inv_zeta_le hε
    calc ‖D ν N (1 + ε)‖ ≤ ‖D ν N (1 + ε) - (riemannZeta (1 + ε))⁻¹‖ +
          ‖(riemannZeta (1 + ε))⁻¹‖ := norm_le_norm_sub_add _ _
      _ ≤ ε + ε := add_le_add hN3.le this
      _ = 2 * ε := by ring
  refine ⟨Mn N, cN ν ε N, sum_cN_θN ν ε N hM, ?_⟩
  -- Plancherel on the line σ
  set g : ℝ → ℂ := fun x => 1 - ∑ k, cN ν ε N k * ((Int.fract (θN N k / x) : ℝ) : ℂ) with hg
  have hfm : ∀ k, Measurable (fun x : ℝ => ((Int.fract (θN N k / x) : ℝ) : ℂ)) := fun k =>
    Complex.measurable_ofReal.comp (measurable_fract.comp (measurable_const.div measurable_id))
  have hgm : Measurable g :=
    measurable_const.sub (Finset.measurable_fun_sum _ fun k _ => measurable_const.mul (hfm k))
  have hgb : ∀ x ∈ Ioc (0 : ℝ) 1, ‖g x‖ ≤ 1 + ∑ k, ‖cN ν ε N k‖ := fun x _ => by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_one]
    refine add_le_add le_rfl ((norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_))
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (Nyman.norm_fract_le _)
  show ∫ x in Ioc (0 : ℝ) 1, ‖g x‖ ^ 2 * x ^ (2 * σ - 1) < η
  rw [integral_norm_sq_mellin_weighted hgm hgb (by linarith)]
  -- the pointwise bound
  set mf : ℝ → ℝ := fun ξ => 3 * (F₁ ε ξ +
    A₀ * (C₁ * C₂ * N ^ (-e₂)) ^ 2 * (1 + |2 * π * ξ|) ^ (-(13 / 8 : ℝ)) +
    A₀ * (C₁ * (2 * ε)) ^ 2 * (1 + |2 * π * ξ|) ^ (-(15 / 8 : ℝ))) with hmf
  have hpt : ∀ ξ : ℝ, ‖∫ x in Ioc (0 : ℝ) 1, g x * (x : ℂ) ^ (sB σ ξ - 1)‖ ^ 2 ≤ mf ξ := by
    intro ξ
    rw [mellin_nyman (cN ν ε N) (θN N) (θN_mem N) (sum_cN_θN ν ε N hM)
      (by rw [sB_re]; exact hσ0) (by rw [sB_re]; exact hσ1), sum_cN_cpow ν suppν hN0 hM]
    set s := sB σ ξ
    set z := riemannZeta s
    set X₁ : ℂ := 1 - z / riemannZeta (s + ε)
    set X₂ : ℂ := z * (D ν N (s + ε) - (riemannZeta (s + ε))⁻¹)
    set X₃ : ℂ := z * D ν N (1 + ε)
    have halg : (1 + z * (D ν N (1 + ε) - D ν N (s + ε))) / s = X₁ / s - X₂ / s + X₃ / s := by
      simp only [X₁, X₂, X₃, div_eq_mul_inv]; ring
    have hwB : s + ε = wB b (σ - b + ε) (2 * π * ξ) := by
      apply Complex.ext
      · simp [s, sB, wB]; ring
      · simp [s, sB, wB]
    have h2 : ‖D ν N (s + ε) - (riemannZeta (s + ε))⁻¹‖ ≤
        C₂ * N ^ (-e₂) * (1 + |2 * π * ξ|) ^ (1 / 8 : ℝ) := by
      rw [hwB]; exact hsm N hN1 (2 * π * ξ)
    have hu : 0 < 1 + |2 * π * ξ| := by positivity
    have hX₂ : ‖X₂‖ ≤ C₁ * C₂ * N ^ (-e₂) * (1 + |2 * π * ξ|) ^ (3 / 16 : ℝ) := by
      rw [norm_mul]
      calc ‖z‖ * ‖D ν N (s + ε) - (riemannZeta (s + ε))⁻¹‖ ≤
            (C₁ * (1 + |2 * π * ξ|) ^ (1 / 16 : ℝ)) *
              (C₂ * N ^ (-e₂) * (1 + |2 * π * ξ|) ^ (1 / 8 : ℝ)) :=
            mul_le_mul (hζξ ξ) h2 (norm_nonneg _) (by positivity)
        _ = C₁ * C₂ * N ^ (-e₂) *
              ((1 + |2 * π * ξ|) ^ (1 / 16 : ℝ) * (1 + |2 * π * ξ|) ^ (1 / 8 : ℝ)) := by ring
        _ = _ := by rw [← Real.rpow_add hu]; norm_num
    have hX₃ : ‖X₃‖ ≤ C₁ * (2 * ε) * (1 + |2 * π * ξ|) ^ (1 / 16 : ℝ) := by
      rw [norm_mul]
      calc ‖z‖ * ‖D ν N (1 + ε)‖ ≤ (C₁ * (1 + |2 * π * ξ|) ^ (1 / 16 : ℝ)) * (2 * ε) :=
            mul_le_mul (hζξ ξ) hD1 (norm_nonneg _) (by positivity)
        _ = _ := by ring
    have b₂ := sq_div_le_B hσ0 hX₂
    have b₃ := sq_div_le_B hσ0 hX₃
    rw [show 2 * (3 / 16 : ℝ) - 2 = -(13 / 8) by norm_num] at b₂
    rw [show 2 * (1 / 16 : ℝ) - 2 = -(15 / 8) by norm_num] at b₃
    rw [halg]
    refine (norm_add3_sq_le _ _ _).trans ?_
    simp only [hmf, hF₁]
    gcongr
  -- integrate
  have hF₁int : Integrable (F₁ ε) :=
    ((integrable_weight (r := 7 / 4) (by norm_num)).const_mul (A₀ * B₁ ^ 2)).mono'
      (hcont₁ ε hε hεε).aestronglyMeasurable (ae_of_all _ fun ξ => by
        rw [Real.norm_of_nonneg (by positivity)]; exact hbound₁ ε hε hεε ξ)
  have hw₂ := (integrable_weight (r := 13 / 8) (by norm_num)).const_mul
    (A₀ * (C₁ * C₂ * N ^ (-e₂)) ^ 2)
  have hw₃ := (integrable_weight (r := 15 / 8) (by norm_num)).const_mul (A₀ * (C₁ * (2 * ε)) ^ 2)
  have hmint : Integrable mf := ((hF₁int.add hw₂).add hw₃).const_mul 3
  have hint_m : ∫ ξ, mf ξ = 3 * ((∫ ξ, F₁ ε ξ) + A₀ * (C₁ * C₂ * N ^ (-e₂)) ^ 2 * J₂ +
      A₀ * (C₁ * (2 * ε)) ^ 2 * J₃) := by
    have e1 := integral_add (hF₁int.add hw₂) hw₃
    have e2 := integral_add hF₁int hw₂
    simp only [Pi.add_apply] at e1 e2
    simp only [hmf]
    rw [integral_const_mul, e1, e2, integral_const_mul, integral_const_mul]
  calc (∫ ξ : ℝ, ‖∫ x in Ioc (0 : ℝ) 1, g x * (x : ℂ) ^ (sB σ ξ - 1)‖ ^ 2) ≤ ∫ ξ, mf ξ :=
        integral_mono_of_nonneg (ae_of_all _ fun ξ => by positivity) hmint (ae_of_all _ hpt)
    _ < η := by rw [hint_m]; linarith

/-! ### 6. The criterion -/

/-- The weight `x^{2σ−1}` decreases in `σ` on `(0, 1]`, so density on one line gives it on every line to the
right. -/
theorem NymanWeighted.mono {σ σ' : ℝ} (h : NymanWeighted σ) (hσ : σ ≤ σ') (hσ0 : 0 < σ) :
    NymanWeighted σ' := by
  intro η hη
  obtain ⟨n, c, hsum, hint⟩ := h η hη
  refine ⟨n, c, hsum, lt_of_le_of_lt ?_ hint⟩
  set g : ℝ → ℝ := fun x =>
    ‖1 - ∑ k : Fin n, c k * ((Int.fract ((1 / ((k : ℝ) + 1)) / x) : ℝ) : ℂ)‖ ^ 2 with hg
  have hfm : ∀ k : Fin n, Measurable (fun x : ℝ => ((Int.fract ((1 / ((k : ℝ) + 1)) / x) : ℝ) : ℂ)) :=
    fun k => Complex.measurable_ofReal.comp (measurable_fract.comp (measurable_const.div measurable_id))
  have hgm : Measurable g := ((measurable_const.sub (Finset.measurable_fun_sum _ fun k _ =>
    measurable_const.mul (hfm k))).norm).pow_const 2
  have hgb : ∀ x ∈ Ioc (0 : ℝ) 1, |g x| ≤ (1 + ∑ k, ‖c k‖) ^ 2 := fun x _ => by
    rw [abs_of_nonneg (by positivity)]
    refine pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans ?_) 2
    rw [norm_one]
    refine add_le_add le_rfl ((norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_))
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (Nyman.norm_fract_le _)
  have hi : IntegrableOn (fun x => g x * x ^ (2 * σ - 1)) (Ioc (0 : ℝ) 1) :=
    integrableOn_bdd_mul_rpow hgm hgb (by linarith)
  refine setIntegral_mono_on (integrableOn_bdd_mul_rpow hgm hgb (by linarith)) hi measurableSet_Ioc
    fun x hx => ?_
  have hg0 : 0 ≤ g x := by positivity
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_ge hx.1 hx.2 (by linarith)) hg0

/-- **No zeros right of `b` ⇒ weighted Nyman density on every line `σ > b`.** -/
theorem nymanWeighted_of_zeroFreeRight {b : ℝ} (hH : ZeroFreeRight b) (hb₁ : b < 1) {σ : ℝ}
    (hbσ : b < σ) : NymanWeighted σ := by
  have hb₀ : 1 / 2 ≤ b := Abscissa.half_le_of_zeroFreeRight hH
  rcases lt_or_ge σ 1 with hσ1 | hσ1
  · exact nymanWeighted_of_zeroFreeRight_lt_one hH hb₀ hb₁ hbσ hσ1
  · exact (nymanWeighted_of_zeroFreeRight_lt_one hH hb₀ hb₁ (σ := (b + 1) / 2) (by linarith)
      (by linarith)).mono (by linarith) (by linarith)

/-- **Nyman–Beurling on every zero-free half-plane.** For `b < 1`: ζ has no zero with `Re s > b` iff for
every `σ > b`, `1` is a limit in `L²((0, 1), x^{2σ−1} dx)` of Nyman functions `∑ c_k {θ_k/x}`, `θ_k = 1/(k+1)`,
`∑ c_k θ_k = 0`. -/
theorem zeroFreeRight_iff_nymanWeighted {b : ℝ} (hb₀ : 0 ≤ b) (hb₁ : b < 1) :
    ZeroFreeRight b ↔ ∀ σ : ℝ, b < σ → NymanWeighted σ :=
  ⟨fun hH _ hσ => nymanWeighted_of_zeroFreeRight hH hb₁ hσ,
   fun h => zeroFreeRight_of_nymanWeighted hb₀ fun σ hσ _ => h σ hσ⟩

/-- **The same, as a statement valid for every real `b`** (the form used as a row of the master TFAE):
`ZeroFreeRight b ↔ 1/2 ≤ b ∧ NymanWeighted σ for every b < σ < 1`. For `b ≥ 1` both sides hold trivially,
for `b < 1/2` both fail. -/
theorem zeroFreeRight_iff_nymanRow (b : ℝ) :
    ZeroFreeRight b ↔ 1 / 2 ≤ b ∧ ∀ σ : ℝ, b < σ → σ < 1 → NymanWeighted σ := by
  constructor
  · intro hH
    have hb₀ := Abscissa.half_le_of_zeroFreeRight hH
    refine ⟨hb₀, fun σ hbσ hσ1 => nymanWeighted_of_zeroFreeRight hH (by linarith) hbσ⟩
  · rintro ⟨hb₀, h⟩
    rcases lt_or_ge b 1 with hb₁ | hb₁
    · exact zeroFreeRight_of_nymanWeighted (by linarith) h
    · intro s hs
      by_contra hsb
      push Not at hsb
      exact riemannZeta_ne_zero_of_one_le_re (by linarith) hs

/-- At `b = 1/2` the weight is `x⁰ = 1`: weighted density on the line `1/2` is Nyman's integer criterion. -/
theorem nymanWeighted_half_iff :
    NymanWeighted (1 / 2) ↔ ∀ η : ℝ, 0 < η → ∃ (n : ℕ) (c : Fin n → ℂ),
      ∑ k : Fin n, c k * ((1 / ((k : ℝ) + 1) : ℝ) : ℂ) = 0 ∧
      ∫ x in Ioc (0 : ℝ) 1,
        ‖1 - ∑ k : Fin n, c k * ((Int.fract ((1 / ((k : ℝ) + 1)) / x) : ℝ) : ℂ)‖ ^ 2 < η := by
  unfold NymanWeighted
  norm_num

/-- **Consistency with Nyman's criterion**: weighted density on the line `1/2` is RH
(`Nyman.Converse.nyman_integer_of_riemannHypothesis`, `Nyman.riemannHypothesis_of_nyman`). -/
theorem riemannHypothesis_iff_nymanWeighted_half : RiemannHypothesis ↔ NymanWeighted (1 / 2) := by
  rw [nymanWeighted_half_iff]
  refine ⟨Nyman.Converse.nyman_integer_of_riemannHypothesis,
    fun h => Nyman.riemannHypothesis_of_nyman fun ε hε => ?_⟩
  obtain ⟨n, c, hsum, hint⟩ := h ε hε
  refine ⟨n, c, fun k => 1 / ((k : ℝ) + 1), fun k => ⟨by positivity, ?_⟩, hsum, hint⟩
  rw [div_le_one (by positivity)]
  linarith [(Nat.cast_nonneg (k : ℕ) : (0 : ℝ) ≤ k)]

end LeanClassics.NymanB
