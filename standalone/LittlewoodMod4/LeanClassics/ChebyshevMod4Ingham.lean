import LeanClassics.ChebyshevMod4EF
import LeanClassics.PiLiFejer
import LeanClassics.ZetaNearReal
import Zeta23.ThmE.RvMChi
import Zeta23.XiPrime.ZeroCount.Basic

/-!
# Littlewood's theorem modulo 4 under GRH for `L(s, χ₄)`

Rung R1b of the mod-4 Chebyshev-bias ladder, file 3 of 3: Ingham's method (Ingham 1936; Montgomery–Vaughan,
*Multiplicative Number Theory I*, §15.2) on the explicit formula of `L(s, χ₄)`, as `PiLiIngham` runs it on
`ζ`, in both directions.

Let `s = ±1`. If `−B ≤ s · Re Z_χ(v)` for all large `v`, with `B` independent of `δ` (`ChebyshevMod4EF`), average
`s Z_χ(v₁ + y)` against the Fejér kernel `W_T ≥ 0`: the average is the finite sum
`s Σ_{|γ|<T} m (1 − |γ|/T) e^{iγv₁} K̂(γ)/(1/2 + iγ)` and it is `≥ −B − 1` for large `v₁`. At
`v₁ = v_D − s/T`, `δ = 1/(2T)`, where `e^{iγ v_D} ≈ 1` for all `|γ| < T` (Dirichlet), every term has
`s`-real part `≤ (e^{1/2}/2 − γ²/(πT))/(1/4 + γ²)` (`re_Khat_mul_le_s`; for `s = −1` the shift `+1/T` keeps
`|γ|(x + 1/T) ≤ 3/2 ≤ π/2`), so the sum is `≤ 2 e^{1/2} Σ m/(1 + γ²) + 1 − N_χ(1, T/2)/(4πT)`. Since
`N_χ(T, 2T) ≥ (T/2π) log T − O(T)` (`Zeta23.ThmE.rvmChi`), this is impossible for large `T`.

Main results, all under `GRHchi4` (formal-conjectures' `hGRH`, GRH for `L(s, χ₄)` only):
* `frequently_race_gt_of_grh`, `frequently_race_lt_of_grh`: for every `K`,
  `π(n; 4, 1) − π(n; 4, 3) > K √n / log n` and `< −K √n / log n` both hold for infinitely many `n`;
* `littlewood_mod_four_sign_changes_of_grh`: formal-conjectures' `littlewood_mod_four_sign_changes`
  (`chebyshevModFourLeadSet.Infinite ∧ {n | π(n;4,3) < π(n;4,1)}.Infinite`), with `hGRH` as hypothesis.

A zero at `s = 1/2` (ordinate `0`) is allowed throughout.
-/

open MeasureTheory Complex Set Filter Topology
open scoped Real

noncomputable section

namespace LeanClassics.ChebyshevMod4

open LeanClassics.PiLiTest LeanClassics.PiLiFejer
open LeanClassics.PiLiEF (zterm half_le_norm_half_add norm_half_add_pos norm_cexp_I_mul_mul)
open Zeta23 Zeta23.ThmE

local notation "𝒵χ" => Zc.carrier

variable {δ T : ℝ}

/-! ### `Z_χ(v)` is bounded and continuous -/

/-- `B_δ = Σ_ρ m_ρ |K̂(γ)|/|1/2 + iγ|`, a bound for `|Z_χ(v)|`. -/
def Bδχ (δ : ℝ) : ℝ := ∑' ρ : 𝒵χ, (Zc.mult (ρ : ℂ) : ℝ) * ‖zterm δ 0 (ρ : ℂ).im‖

lemma norm_mzterm (δ v : ℝ) (ρ : 𝒵χ) :
    ‖(Zc.mult (ρ : ℂ) : ℂ) * zterm δ v (ρ : ℂ).im‖ = (Zc.mult (ρ : ℂ) : ℝ) * ‖zterm δ 0 (ρ : ℂ).im‖ := by
  rw [norm_mul, Complex.norm_natCast, norm_zterm_eq']

lemma Bδχ_nonneg : 0 ≤ Bδχ δ := tsum_nonneg fun _ => by positivity

lemma norm_Zchi_le (hGRH : GRHchi4) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (v : ℝ) : ‖Zchi δ v‖ ≤ Bδχ δ := by
  have hs := summable_norm_zterm hGRH hδ hδ1
  refine (norm_tsum_le_tsum_norm (hs.congr fun ρ => (norm_mzterm δ v ρ).symm)).trans (le_of_eq ?_)
  exact tsum_congr fun ρ => norm_mzterm δ v ρ

lemma continuous_zterm (δ γ : ℝ) : Continuous fun v : ℝ => zterm δ v γ := by
  unfold zterm; fun_prop

lemma continuous_Zchi (hGRH : GRHchi4) (hδ : 0 < δ) (hδ1 : δ ≤ 1) : Continuous (Zchi δ) := by
  show Continuous fun v => ∑' ρ : 𝒵χ, (Zc.mult (ρ : ℂ) : ℂ) * zterm δ v (ρ : ℂ).im
  exact continuous_tsum (fun ρ => continuous_const.mul (continuous_zterm δ _))
    (summable_norm_zterm hGRH hδ hδ1) (fun ρ v => (norm_mzterm δ v ρ).le)

/-! ### The Fejér average -/

lemma integrable_W_cexp' (hT : 0 < T) (γ : ℝ) :
    Integrable fun y : ℝ => (W T y : ℂ) * cexp (I * γ * y) := by
  refine Integrable.mono' (integrable_W hT)
    ((Complex.measurable_ofReal.comp measurable_W).aestronglyMeasurable.mul
      (Continuous.aestronglyMeasurable (by fun_prop))) (Eventually.of_forall fun y => ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (W_nonneg hT y),
    show I * (γ : ℂ) * y = ((γ * y : ℝ) : ℂ) * I by push_cast; ring, Complex.norm_exp_ofReal_mul_I,
    mul_one]

/-- **Fubini.** `∫ W_T(y) Z_χ(v₁ + y) dy = Σ_ρ m_ρ (1 − |γ|/T)₊ e^{iγv₁} K̂(γ)/(1/2 + iγ)`. -/
lemma integral_W_Zchi (hGRH : GRHchi4) (hT : 0 < T) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (v₁ : ℝ) :
    ∫ y, (W T y : ℂ) * Zchi δ (v₁ + y) =
      ∑' ρ : 𝒵χ, (Zc.mult (ρ : ℂ) : ℂ) * (tri T (ρ : ℂ).im : ℂ) * zterm δ v₁ (ρ : ℂ).im := by
  have hterm : ∀ (ρ : 𝒵χ) (y : ℝ), (W T y : ℂ) * ((Zc.mult (ρ : ℂ) : ℂ) * zterm δ (v₁ + y) (ρ : ℂ).im) =
      ((Zc.mult (ρ : ℂ) : ℂ) * zterm δ v₁ (ρ : ℂ).im) * ((W T y : ℂ) * cexp (I * (ρ : ℂ).im * y)) := by
    intro ρ y
    simp only [zterm]
    rw [show I * (((ρ : ℂ).im : ℝ) : ℂ) * ((v₁ + y : ℝ) : ℂ) =
      I * (((ρ : ℂ).im : ℝ) : ℂ) * v₁ + I * (((ρ : ℂ).im : ℝ) : ℂ) * y by push_cast; ring,
      Complex.exp_add]
    ring
  have hint : ∀ ρ : 𝒵χ, Integrable fun y =>
      (W T y : ℂ) * ((Zc.mult (ρ : ℂ) : ℂ) * zterm δ (v₁ + y) (ρ : ℂ).im) := by
    intro ρ
    simp_rw [hterm ρ]
    exact (integrable_W_cexp' hT _).const_mul _
  have hnorm : ∀ ρ : 𝒵χ, ∫ y, ‖(W T y : ℂ) * ((Zc.mult (ρ : ℂ) : ℂ) * zterm δ (v₁ + y) (ρ : ℂ).im)‖ =
      (Zc.mult (ρ : ℂ) : ℝ) * ‖zterm δ 0 (ρ : ℂ).im‖ := by
    intro ρ
    have : (fun y => ‖(W T y : ℂ) * ((Zc.mult (ρ : ℂ) : ℂ) * zterm δ (v₁ + y) (ρ : ℂ).im)‖) =
        fun y => W T y * ((Zc.mult (ρ : ℂ) : ℝ) * ‖zterm δ 0 (ρ : ℂ).im‖) := funext fun y => by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (W_nonneg hT y), norm_mzterm]
    rw [this, integral_mul_const, integral_W hT, one_mul]
  have e : (fun y => (W T y : ℂ) * Zchi δ (v₁ + y)) = fun y =>
      ∑' ρ : 𝒵χ, (W T y : ℂ) * ((Zc.mult (ρ : ℂ) : ℂ) * zterm δ (v₁ + y) (ρ : ℂ).im) :=
    funext fun y => by rw [Zchi, ← tsum_mul_left]
  rw [e, ← integral_tsum_of_summable_integral_norm hint
    (by simp_rw [hnorm]; exact summable_norm_zterm hGRH hδ hδ1)]
  refine tsum_congr fun ρ => ?_
  simp_rw [hterm ρ]
  rw [EF.cintegral_const_mul, integral_W_mul_cexp hT]
  ring

/-! ### The lower bound -/

lemma tendsto_tail' (hT : 0 < T) :
    Tendsto (fun Y : ℝ => ∫ y, (Iio (-Y)).indicator (W T) y) atTop (𝓝 0) := by
  have h := tendsto_integral_filter_of_dominated_convergence (μ := volume) (l := atTop)
    (F := fun Y : ℝ => (Iio (-Y)).indicator (W T)) (f := fun _ => (0 : ℝ)) (W T)
    (Eventually.of_forall fun Y => (measurable_W.indicator measurableSet_Iio).aestronglyMeasurable)
    (Eventually.of_forall fun Y => Eventually.of_forall fun y => by
      rw [Real.norm_eq_abs, abs_of_nonneg (indicator_nonneg (fun y _ => W_nonneg hT y) y)]
      exact indicator_le_self' (fun y _ => W_nonneg hT y) y)
    (integrable_W hT)
    (Eventually.of_forall fun y => tendsto_const_nhds.congr' (by
      filter_upwards [eventually_gt_atTop (-y)] with Y hY
      rw [indicator_of_notMem (by simp only [mem_Iio, not_lt]; linarith)]))
  simpa using h

/-- For a continuous `F` with `‖F‖ ≤ Bd`: `Re ∫ W_T(y) F(v₁ + y) dy ≥ −B − Bd ∫_{y < V₁ − v₁} W_T` when
`Re F(v) ≥ −B` for `v ≥ V₁`. -/
lemma re_integral_ge_of (hT : 0 < T) {F : ℝ → ℂ} (hF : Continuous F) {Bd : ℝ}
    (hFb : ∀ v, ‖F v‖ ≤ Bd) {B V₁ v₁ : ℝ} (hB0 : 0 ≤ B) (hB : ∀ v, V₁ ≤ v → -B ≤ (F v).re) :
    -B - Bd * ∫ y, (Iio (V₁ - v₁)).indicator (W T) y ≤ (∫ y, (W T y : ℂ) * F (v₁ + y)).re := by
  have hc : Continuous fun y => F (v₁ + y) := hF.comp (continuous_const.add continuous_id)
  have hint : Integrable fun y => (W T y : ℂ) * F (v₁ + y) := by
    refine Integrable.mono' ((integrable_W hT).mul_const Bd)
      ((Complex.measurable_ofReal.comp measurable_W).aestronglyMeasurable.mul hc.aestronglyMeasurable)
      (Eventually.of_forall fun y => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (W_nonneg hT y)]
    exact mul_le_mul_of_nonneg_left (hFb _) (W_nonneg hT y)
  have hre : (∫ y, (W T y : ℂ) * F (v₁ + y)).re = ∫ y, W T y * (F (v₁ + y)).re := by
    have h := integral_re hint
    simp only [RCLike.re_to_complex] at h
    rw [← h]
    congr 1; ext y; rw [Complex.re_ofReal_mul]
  rw [hre]
  have hind : Integrable ((Iio (V₁ - v₁)).indicator (W T)) :=
    (integrable_W hT).indicator measurableSet_Iio
  have hintR : Integrable fun y => W T y * (F (v₁ + y)).re := by
    refine Integrable.mono' ((integrable_W hT).mul_const Bd)
      (measurable_W.aestronglyMeasurable.mul (Complex.continuous_re.comp hc).aestronglyMeasurable)
      (Eventually.of_forall fun y => ?_)
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (W_nonneg hT y)]
    exact mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans (hFb _)) (W_nonneg hT y)
  have hlow : ∀ y, -B * W T y - Bd * (Iio (V₁ - v₁)).indicator (W T) y ≤ W T y * (F (v₁ + y)).re := by
    intro y
    have hW := W_nonneg hT y
    have hZ : -Bd ≤ (F (v₁ + y)).re := by
      linarith [neg_abs_le (F (v₁ + y)).re, Complex.abs_re_le_norm (F (v₁ + y)), hFb (v₁ + y)]
    by_cases hy : y ∈ Iio (V₁ - v₁)
    · rw [indicator_of_mem hy]; nlinarith
    · rw [indicator_of_notMem hy]
      have := hB (v₁ + y) (by simp only [mem_Iio, not_lt] at hy; linarith)
      nlinarith
  calc -B - Bd * ∫ y, (Iio (V₁ - v₁)).indicator (W T) y
      = ∫ y, (-B * W T y - Bd * (Iio (V₁ - v₁)).indicator (W T) y) := by
        rw [integral_sub ((integrable_W hT).const_mul _) (hind.const_mul _), integral_const_mul,
          integral_const_mul, integral_W hT]; ring
    _ ≤ ∫ y, W T y * (F (v₁ + y)).re :=
        integral_mono (((integrable_W hT).const_mul _).sub (hind.const_mul _)) hintR hlow

/-! ### The kernel at the shifted point, both signs -/

/-- **Main-term sign for the shift `+1/T`.** For `|γ| ≤ T` and `δ ≤ 1/(2T)`:
`Re(K̂(γ) e^{iγ/T} (1/2 − iγ)) ≥ −e^{1/2}/2 + γ²/(πT)`. -/
lemma re_Khat_mul_ge (hT : 0 < T) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hδT : δ ≤ 1 / (2 * T))
    {γ : ℝ} (hγ : |γ| ≤ T) :
    -(Real.exp (1 / 2) / 2) + γ ^ 2 / (π * T) ≤
      (Khat δ γ * cexp (I * γ * ((1 / T : ℝ) : ℂ)) * ((1 / 2 : ℂ) - I * γ)).re := by
  rw [re_Khat_mul hδ hδ1]
  have hb : ∀ x, K δ x * (-(1 / 2)) + K δ x * (γ ^ 2 / (π * T)) ≤
      K δ x * (Real.cos (γ * (x + 1 / T)) / 2 + γ * Real.sin (γ * (x + 1 / T))) := by
    intro x
    by_cases hx : x ∈ Icc 0 δ
    · have hK := K_nonneg hδ x
      have hc : -(1 / 2) ≤ Real.cos (γ * (x + 1 / T)) / 2 := by
        linarith [Real.neg_one_le_cos (γ * (x + 1 / T))]
      set a := x + 1 / T with ha_def
      have ha : 1 / T ≤ a := by linarith [hx.1]
      have ha' : a ≤ 3 / (2 * T) := by
        have : 1 / T + 1 / (2 * T) = 3 / (2 * T) := by field_simp; ring
        linarith [hx.2]
      have hapos : 0 < a := lt_of_lt_of_le (by positivity) ha
      have hga : |γ| * a ≤ π / 2 := by
        calc |γ| * a ≤ T * (3 / (2 * T)) := mul_le_mul hγ ha' hapos.le hT.le
          _ = 3 / 2 := by field_simp
          _ ≤ π / 2 := by linarith [Real.pi_gt_three]
      have hs : 2 / π * (|γ| * a) ≤ Real.sin (|γ| * a) :=
        Real.mul_le_sin (by positivity) hga
      have hsin : γ * Real.sin (γ * a) = |γ| * Real.sin (|γ| * a) := by
        rcases le_or_gt 0 γ with h | h
        · rw [abs_of_nonneg h]
        · rw [abs_of_neg h, show -γ * a = -(γ * a) by ring, Real.sin_neg]; ring
      have hlow : γ ^ 2 / (π * T) ≤ |γ| * Real.sin (|γ| * a) := by
        have h1 : γ ^ 2 / (π * T) ≤ |γ| * (2 / π * (|γ| * a)) := by
          rw [div_le_iff₀ (by positivity)]
          have : |γ| * (2 / π * (|γ| * a)) * (π * T) = 2 * γ ^ 2 * (a * T) := by
            rw [← sq_abs γ]; field_simp
          rw [this]
          have : 1 ≤ a * T := by
            have := mul_le_mul_of_nonneg_right ha hT.le
            rwa [show 1 / T * T = 1 by field_simp] at this
          nlinarith [sq_nonneg γ]
        exact h1.trans (mul_le_mul_of_nonneg_left hs (abs_nonneg γ))
      rw [hsin]
      nlinarith
    · have h0 : K δ x = 0 := K_eq_zero hδ hx
      simp [h0]
  have hi1 : Integrable fun x => K δ x * (Real.cos (γ * (x + 1 / T)) / 2 + γ * Real.sin (γ * (x + 1 / T))) :=
    (contDiff_K.continuous.mul (by fun_prop)).integrable_of_hasCompactSupport
      ((Zeta23.hasCompactSupport_of_support_subset_abs (Λ := 1) fun x hx => K_support hδ hδ1 x
        (by simpa [KC] using hx)).mul_right)
  have hi2 : Integrable fun x => K δ x * (-(1 / 2)) + K δ x * (γ ^ 2 / (π * T)) :=
    ((integrable_K hδ hδ1).mul_const _).add ((integrable_K hδ hδ1).mul_const _)
  refine le_trans ?_ (integral_mono hi2 hi1 hb)
  rw [integral_add ((integrable_K hδ hδ1).mul_const _) ((integrable_K hδ hδ1).mul_const _),
    integral_mul_const, integral_mul_const]
  have h1 := one_le_integral_K hδ hδ1
  have h2 := integral_K_le hδ hδ1
  have hg : 0 ≤ γ ^ 2 / (π * T) := by positivity
  nlinarith

/-- `s = ±1`: `s · Re(K̂(γ) e^{−iγs/T} (1/2 − iγ)) ≤ e^{1/2}/2 − γ²/(πT)`. -/
lemma re_Khat_mul_le_s {s : ℝ} (hs : s = 1 ∨ s = -1) (hT : 0 < T) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hδT : δ ≤ 1 / (2 * T)) {γ : ℝ} (hγ : |γ| ≤ T) :
    s * (Khat δ γ * cexp (I * γ * ((-(s / T) : ℝ) : ℂ)) * ((1 / 2 : ℂ) - I * γ)).re ≤
      Real.exp (1 / 2) / 2 - γ ^ 2 / (π * T) := by
  rcases hs with rfl | rfl
  · rw [one_mul]; exact re_Khat_mul_le hT hδ hδ1 hδT hγ
  · have h := re_Khat_mul_ge hT hδ hδ1 hδT hγ
    rw [show -(-1 / T) = 1 / T by ring]
    linarith

lemma re_term_le_s {s : ℝ} (hs : s = 1 ∨ s = -1) (hT : 0 < T) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hδT : δ ≤ 1 / (2 * T)) {γ vD η : ℝ} (hγ : |γ| ≤ T) (hal : ‖cexp (I * γ * vD) - 1‖ ≤ η) :
    ((s : ℂ) * zterm δ (vD - s / T) γ).re ≤
      (Real.exp (1 / 2) / 2 - γ ^ 2 / (π * T)) / (1 / 4 + γ ^ 2) + η * (2 * Real.exp (1 / 2)) := by
  set Y := cexp (I * γ * ((-(s / T) : ℝ) : ℂ)) * Khat δ γ / ((1 / 2 : ℂ) + I * γ) with hYdef
  have hz : zterm δ (vD - s / T) γ = cexp (I * γ * vD) * Y := by
    simp only [zterm, hYdef]
    rw [show I * (γ : ℂ) * ((vD - s / T : ℝ) : ℂ) = I * γ * vD + I * γ * ((-(s / T) : ℝ) : ℂ) by
      push_cast; ring, Complex.exp_add]
    ring
  have hq : (0 : ℝ) < 1 / 4 + γ ^ 2 := by positivity
  have hden : ((1 / 2 : ℂ) + I * γ) * ((1 / 2 : ℂ) - I * γ) = ((1 / 4 + γ ^ 2 : ℝ) : ℂ) := by
    push_cast; ring_nf; rw [I_sq]; ring
  have hY : Y = Khat δ γ * cexp (I * γ * ((-(s / T) : ℝ) : ℂ)) * ((1 / 2 : ℂ) - I * γ) /
      ((1 / 4 + γ ^ 2 : ℝ) : ℂ) := by
    rw [← hden, hYdef, mul_comm ((1 / 2 : ℂ) + I * γ), ← div_div,
      mul_div_assoc (Khat δ γ * cexp (I * γ * ((-(s / T) : ℝ) : ℂ))),
      div_self (sub_ne_zero.mpr fun h => by
        have := congrArg Complex.re h; simp at this)]
    ring
  have hYre : ((s : ℂ) * Y).re ≤ (Real.exp (1 / 2) / 2 - γ ^ 2 / (π * T)) / (1 / 4 + γ ^ 2) := by
    rw [Complex.re_ofReal_mul, hY, Complex.div_ofReal_re, mul_div_assoc']
    exact div_le_div_of_nonneg_right (re_Khat_mul_le_s hs hT hδ hδ1 hδT hγ) hq.le
  have hs1 : ‖(s : ℂ)‖ = 1 := by
    rcases hs with rfl | rfl <;> simp
  have hYn : ‖(s : ℂ) * Y‖ ≤ 2 * Real.exp (1 / 2) := by
    rw [norm_mul, hs1, one_mul, hYdef, norm_div, norm_mul, norm_cexp_I_mul_mul, one_mul,
      div_le_iff₀ (norm_half_add_pos γ)]
    have := norm_Khat_le hδ hδ1 γ
    have := half_le_norm_half_add γ
    nlinarith [Real.exp_pos (1 / 2)]
  have hη : 0 ≤ η := (norm_nonneg _).trans hal
  rw [hz, show (s : ℂ) * (cexp (I * γ * vD) * Y) = (s : ℂ) * Y + (cexp (I * γ * vD) - 1) * ((s : ℂ) * Y)
    by ring, Complex.add_re]
  have h2 : ((cexp (I * γ * vD) - 1) * ((s : ℂ) * Y)).re ≤ η * (2 * Real.exp (1 / 2)) := by
    refine (Complex.re_le_norm _).trans ?_
    rw [norm_mul]
    exact mul_le_mul hal hYn (norm_nonneg _) hη
  linarith

/-- **The aligned sum.** If `|e^{iγ v_D} − 1| ≤ η` for every `|γ| < T`, then
`Re s Σ_ρ m (1 − |γ|/T)₊ e^{iγ(v_D − s/T)} K̂/(1/2 + iγ) ≤ 2e^{1/2} Z₂χ + 2 η e^{1/2} Σ_{|γ|<T} m
 − (Σ_{1 < γ ≤ T/2} m)/(4πT)`. -/
lemma re_sum_le_s {s : ℝ} (hs : s = 1 ∨ s = -1) (hGRH : GRHchi4) (hT : 0 < T) (hδ : 0 < δ)
    (hδ1 : δ ≤ 1) (hδT : δ ≤ 1 / (2 * T)) (S : Finset 𝒵χ)
    (hS : ∀ ρ : 𝒵χ, ρ ∈ S ↔ |(ρ : ℂ).im| < T) {vD η : ℝ}
    (hal : ∀ ρ ∈ S, ‖cexp (I * (ρ : ℂ).im * vD) - 1‖ ≤ η) :
    (∑' ρ : 𝒵χ, (Zc.mult (ρ : ℂ) : ℂ) * (tri T (ρ : ℂ).im : ℂ) *
        ((s : ℂ) * zterm δ (vD - s / T) (ρ : ℂ).im)).re ≤
      2 * Real.exp (1 / 2) * Z₂χ + η * (2 * Real.exp (1 / 2)) * ∑ ρ ∈ S, (Zc.mult (ρ : ℂ) : ℝ)
        - (∑ ρ ∈ S.filter (fun ρ : 𝒵χ => 1 < (ρ : ℂ).im ∧ (ρ : ℂ).im ≤ T / 2),
            (Zc.mult (ρ : ℂ) : ℝ)) / (4 * π * T) := by
  rw [tsum_eq_sum (s := S) (fun ρ hρ => by
    rw [tri_eq_zero hT (not_lt.mp ((hS ρ).not.mp hρ))]; simp), Complex.re_sum]
  set e := Real.exp (1 / 2)
  have he : 0 < e := Real.exp_pos _
  have hterm : ∀ ρ ∈ S, ((Zc.mult (ρ : ℂ) : ℂ) * (tri T (ρ : ℂ).im : ℂ) *
      ((s : ℂ) * zterm δ (vD - s / T) (ρ : ℂ).im)).re ≤
      2 * e * ((Zc.mult (ρ : ℂ) : ℝ) / (1 + (ρ : ℂ).im ^ 2))
        + η * (2 * e) * (Zc.mult (ρ : ℂ) : ℝ)
        - (if 1 < (ρ : ℂ).im ∧ (ρ : ℂ).im ≤ T / 2 then (Zc.mult (ρ : ℂ) : ℝ) / (4 * π * T) else 0) := by
    intro ρ hρ
    set γ := (ρ : ℂ).im
    set m := (Zc.mult (ρ : ℂ) : ℝ)
    set t := tri T γ
    have hγT : |γ| < T := (hS ρ).mp hρ
    have hm : 0 ≤ m := Nat.cast_nonneg _
    have ht0 : 0 ≤ t := tri_nonneg _
    have ht1 : t ≤ 1 := tri_le_one hT _
    have hη : 0 ≤ η := (norm_nonneg _).trans (hal ρ hρ)
    have hz := re_term_le_s hs hT hδ hδ1 hδT hγT.le (hal ρ hρ)
    rw [show ((Zc.mult (ρ : ℂ) : ℂ) * (t : ℂ)) = ((m * t : ℝ) : ℂ) by
      rw [Complex.ofReal_mul]; simp only [m, Complex.ofReal_natCast],
      Complex.re_ofReal_mul]
    have hmt : 0 ≤ m * t := mul_nonneg hm ht0
    have h1 := mul_le_mul_of_nonneg_left hz hmt
    have hq : 0 < 1 / 4 + γ ^ 2 := by positivity
    have ha : m * t * (e / 2 / (1 / 4 + γ ^ 2)) ≤ 2 * e * (m / (1 + γ ^ 2)) := by
      have : t / (1 / 4 + γ ^ 2) ≤ 4 / (1 + γ ^ 2) := by
        rw [div_le_div_iff₀ hq (by positivity)]; nlinarith [sq_nonneg γ]
      calc m * t * (e / 2 / (1 / 4 + γ ^ 2)) = e / 2 * m * (t / (1 / 4 + γ ^ 2)) := by ring
        _ ≤ e / 2 * m * (4 / (1 + γ ^ 2)) := by gcongr
        _ = 2 * e * (m / (1 + γ ^ 2)) := by ring
    have hb : m * t * (η * (2 * e)) ≤ η * (2 * e) * m := by
      have : m * t * (η * (2 * e)) = η * (2 * e) * m * t := by ring
      rw [this]
      exact mul_le_of_le_one_right (by positivity) ht1
    have hc : (if 1 < γ ∧ γ ≤ T / 2 then m / (4 * π * T) else 0) ≤
        m * t * (γ ^ 2 / (π * T) / (1 / 4 + γ ^ 2)) := by
      split_ifs with hγ
      · have ht2 : 1 / 2 ≤ t := by
          have htt : t = 1 - |γ| / T := tri_eq hT hγT.le
          rw [htt, abs_of_pos (by linarith [hγ.1])]
          have : γ / T ≤ 1 / 2 := by rw [div_le_iff₀ hT]; linarith [hγ.2]
          linarith
        have hw : 1 / 2 ≤ γ ^ 2 / (1 / 4 + γ ^ 2) := by
          rw [le_div_iff₀ hq]; nlinarith [hγ.1]
        have hπT : 0 < π * T := by positivity
        calc m / (4 * π * T) = m * (1 / 2) * (1 / 2) / (π * T) := by ring
          _ ≤ m * t * (γ ^ 2 / (1 / 4 + γ ^ 2)) / (π * T) := by gcongr
          _ = m * t * (γ ^ 2 / (π * T) / (1 / 4 + γ ^ 2)) := by ring
      · have : 0 ≤ γ ^ 2 / (π * T) / (1 / 4 + γ ^ 2) := by positivity
        positivity
    have hsplit : (e / 2 - γ ^ 2 / (π * T)) / (1 / 4 + γ ^ 2) =
        e / 2 / (1 / 4 + γ ^ 2) - γ ^ 2 / (π * T) / (1 / 4 + γ ^ 2) := by ring
    rw [hsplit] at h1
    nlinarith
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ← Finset.sum_filter, Finset.sum_div]
  have hZ : ∑ ρ ∈ S, (Zc.mult (ρ : ℂ) : ℝ) / (1 + (ρ : ℂ).im ^ 2) ≤ Z₂χ :=
    (summable_m_div hGRH).sum_le_tsum S fun ρ _ => by positivity
  have := mul_le_mul_of_nonneg_left hZ (by positivity : (0 : ℝ) ≤ 2 * e)
  linarith

/-! ### Counting -/

lemma N_eq_sum_filter (S : Finset 𝒵χ) (hS : ∀ ρ : 𝒵χ, ρ ∈ S ↔ |(ρ : ℂ).im| < T) :
    (Zc.N 1 (T / 2) : ℝ) =
      ∑ ρ ∈ S.filter (fun ρ : 𝒵χ => 1 < (ρ : ℂ).im ∧ (ρ : ℂ).im ≤ T / 2), (Zc.mult (ρ : ℂ) : ℝ) := by
  set S' := S.filter (fun ρ : 𝒵χ => 1 < (ρ : ℂ).im ∧ (ρ : ℂ).im ≤ T / 2)
  have hset : Zc.window 1 (T / 2) = ((S'.map (Function.Embedding.subtype _) : Finset ℂ) : Set ℂ) := by
    ext z
    simp only [ZeroConfig.window, Set.mem_inter_iff, Set.mem_setOf_eq, Finset.coe_map,
      Function.Embedding.coe_subtype, Set.mem_image, Finset.mem_coe, S', Finset.mem_filter]
    constructor
    · rintro ⟨hz, h1, h2⟩
      refine ⟨⟨z, hz⟩, ⟨(hS _).mpr ?_, h1, h2⟩, rfl⟩
      rw [abs_lt]; constructor <;> simp <;> linarith
    · rintro ⟨ρ, ⟨-, h1, h2⟩, rfl⟩
      exact ⟨ρ.2, h1, h2⟩
  rw [ZeroConfig.N, hset, finsum_mem_coe_finset, Finset.sum_map, Nat.cast_sum]
  rfl

/-- `N_χ(1, T/2) > 4πT K` for some `T ≥ 2` (from `N_χ(T, 2T) = (T/2π) ℓ_{1,χ}(T) + O(log T)`). -/
lemma exists_T_chi (K : ℝ) : ∃ T : ℝ, 2 ≤ T ∧ 4 * π * T * K < Zc.N 1 (T / 2) := by
  obtain ⟨C, T₀, hmain⟩ := (rvmChi (χ := chi4) one_lt_four chi4_isPrimitive).main
  set M := 2 * π * (16 * π * |K| + |C| + 1)
  have hell : Tendsto (fun t : ℝ => ell1q 4 t) atTop atTop := by
    unfold ell1q
    refine tendsto_atTop_add_const_right _ _ ?_
    refine tendsto_atTop_add_const_right _ _ ?_
    refine Real.tendsto_log_atTop.comp ?_
    refine Tendsto.atTop_div_const (by positivity) ?_
    exact tendsto_id.const_mul_atTop' (by norm_num)
  obtain ⟨t, htm, hM⟩ := ((eventually_ge_atTop (max T₀ 1)).and
    (hell.eventually_gt_atTop M)).exists
  have ht0 : T₀ ≤ t := (le_max_left _ _).trans htm
  have ht1 : 1 ≤ t := (le_max_right _ _).trans htm
  refine ⟨4 * t, by linarith, ?_⟩
  have hm := hmain t ht0
  have hmono : Zc.N t (2 * t) ≤ Zc.N 1 (4 * t / 2) :=
    ZeroConfig.N_mono Zc ht1 (by linarith)
  have hmono' : (Zc.N t (2 * t) : ℝ) ≤ Zc.N 1 (4 * t / 2) := by exact_mod_cast hmono
  have hlog : Real.log t ≤ t := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have hlog0 : 0 ≤ Real.log t := Real.log_nonneg ht1
  have hC : C * Real.log t ≤ |C| * t := by
    calc C * Real.log t ≤ |C| * Real.log t := mul_le_mul_of_nonneg_right (le_abs_self C) hlog0
      _ ≤ |C| * t := mul_le_mul_of_nonneg_left hlog (abs_nonneg C)
  have hπ := Real.pi_pos
  have hN : t / (2 * π) * ell1q 4 t - |C| * t ≤ Zc.N t (2 * t) := by
    have := (abs_le.mp hm).1
    push_cast at this ⊢
    linarith
  have hM' : t / (2 * π) * M < t / (2 * π) * ell1q 4 t :=
    mul_lt_mul_of_pos_left hM (by positivity)
  have hMe : t / (2 * π) * M = t * (16 * π * |K| + |C| + 1) := by
    simp only [M]; field_simp
  have hK : 4 * π * (4 * t) * K ≤ 16 * π * t * |K| := by
    have := le_abs_self K
    have : 0 ≤ 16 * π * t := by positivity
    nlinarith
  nlinarith

/-! ### Ingham's contradiction, both signs -/

/-- **Ingham's contradiction.** For `s = ±1`, `s · Re Z_χ(v) ≥ −B` for all large `v`, with `B` independent
of `δ ∈ (0, 1]`, is impossible under GRH(χ₄). -/
theorem false_of_eventually_s_re_Zchi_ge {s : ℝ} (hs : s = 1 ∨ s = -1) (hGRH : GRHchi4)
    (hB₀ : ∃ B₀ : ℝ, ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ᶠ v in atTop, -B₀ ≤ s * (Zchi δ v).re) : False := by
  obtain ⟨B₀, hB₀⟩ := hB₀
  have hs1 : |s| = 1 := by rcases hs with rfl | rfl <;> simp
  obtain ⟨T, hT2, hN⟩ := exists_T_chi (|B₀| + 2 + 2 * Real.exp (1 / 2) * Z₂χ)
  have hT : 0 < T := by linarith
  have hδ : 0 < 1 / (2 * T) := by positivity
  have hδ1 : 1 / (2 * T) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  set δ := 1 / (2 * T) with hδdef
  set F : ℝ → ℂ := fun v => (s : ℂ) * Zchi δ v with hFdef
  have hFc : Continuous F := continuous_const.mul (continuous_Zchi hGRH hδ hδ1)
  have hFb : ∀ v, ‖F v‖ ≤ Bδχ δ := fun v => by
    rw [hFdef, norm_mul, Complex.norm_real, Real.norm_eq_abs, hs1, one_mul]
    exact norm_Zchi_le hGRH hδ hδ1 v
  obtain ⟨V₁, hV₁⟩ := eventually_atTop.mp (hB₀ δ hδ hδ1)
  have hB : ∀ v, V₁ ≤ v → -|B₀| ≤ (F v).re := fun v hv => by
    rw [hFdef, Complex.re_ofReal_mul]
    exact (neg_le_neg (le_abs_self B₀)).trans (hV₁ v hv)
  have hBδ0 := Bδχ_nonneg (δ := δ)
  obtain ⟨Y₀, hY₀⟩ := eventually_atTop.mp ((tendsto_tail' hT).eventually
    (ge_mem_nhds (show (0 : ℝ) < 1 / (Bδχ δ + 1) by positivity)))
  -- the zeros with `|γ| < T`
  have hfin : {ρ : 𝒵χ | |(ρ : ℂ).im| < T}.Finite := by
    refine ((Zc.finite_window (-T) T).preimage Subtype.val_injective.injOn).subset ?_
    intro ρ hρ
    have h := abs_lt.mp (show |(ρ : ℂ).im| < T from hρ)
    exact ⟨ρ.2, h.1, h.2.le⟩
  set S := hfin.toFinset
  have hS : ∀ ρ : 𝒵χ, ρ ∈ S ↔ |(ρ : ℂ).im| < T := fun ρ => by
    rw [Set.Finite.mem_toFinset]; rfl
  set MS := ∑ ρ ∈ S, (Zc.mult (ρ : ℂ) : ℝ)
  have hMS : 0 ≤ MS := Finset.sum_nonneg fun _ _ => by positivity
  set e := Real.exp (1 / 2)
  have he : 0 < e := Real.exp_pos _
  set Q : ℕ := ⌈2 * π * (2 * e) * MS⌉₊ + 1 with hQdef
  have hQ : 0 < Q := Nat.succ_pos _
  have hQpos : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hηMS : 2 * π / Q * (2 * e) * MS ≤ 1 := by
    have hQr : 2 * π * (2 * e) * MS < Q := by
      have := Nat.le_ceil (2 * π * (2 * e) * MS)
      rw [hQdef]; push_cast; linarith
    rw [show 2 * π / Q * (2 * e) * MS = (2 * π * (2 * e) * MS) / Q by ring, div_le_one hQpos]
    exact hQr.le
  -- Dirichlet alignment
  set V := |V₁| + |Y₀| + 2
  have hV : 0 < V := by positivity
  set α : Fin S.card → ℝ := fun j => ((S.equivFin.symm j : 𝒵χ) : ℂ).im * V / (2 * π)
  obtain ⟨d, hd1, -, hd⟩ := LeanClassics.ZetaNearReal.exists_simultaneous_approx α hQ
  have hal : ∀ ρ ∈ S, ‖cexp (I * (ρ : ℂ).im * (((d : ℝ) * V : ℝ) : ℂ)) - 1‖ ≤ 2 * π / Q := by
    intro ρ hρ
    have hj : α (S.equivFin ⟨ρ, hρ⟩) = (ρ : ℂ).im * V / (2 * π) := by
      simp only [α, Equiv.symm_apply_apply]
    have h := hd (S.equivFin ⟨ρ, hρ⟩)
    rw [hj] at h
    set n := round ((d : ℝ) * ((ρ : ℂ).im * V / (2 * π)))
    set ε := (d : ℝ) * ((ρ : ℂ).im * V / (2 * π)) - n with hεdef
    have hx : (ρ : ℂ).im * ((d : ℝ) * V) = 2 * π * ε + 2 * π * n := by
      rw [hεdef]; field_simp; ring
    have hc : I * (((ρ : ℂ).im : ℝ) : ℂ) * (((d : ℝ) * V : ℝ) : ℂ) =
        I * ((2 * π * ε : ℝ) : ℂ) + (n : ℂ) * (2 * π * I) := by
      have := congrArg (fun x : ℝ => (x : ℂ)) hx
      push_cast at this ⊢
      linear_combination I * this
    rw [hc, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)]
    calc 2 * π * |ε| ≤ 2 * π * (1 / Q) := by gcongr
      _ = 2 * π / Q := by ring
  have hsT : |s / T| ≤ 1 := by
    rw [abs_div, hs1, abs_of_pos hT, div_le_one hT]; linarith
  have hv₁ : Y₀ ≤ ((d : ℝ) * V - s / T) - V₁ := by
    have hd1' : (1 : ℝ) ≤ d := by exact_mod_cast hd1
    have : V ≤ (d : ℝ) * V := by nlinarith
    linarith [le_abs_self V₁, le_abs_self Y₀, le_abs_self (s / T)]
  -- the two bounds
  have hlow := re_integral_ge_of hT hFc hFb (abs_nonneg B₀) hB (v₁ := (d : ℝ) * V - s / T)
  have hint : ∫ y, (W T y : ℂ) * F ((d : ℝ) * V - s / T + y) =
      ∑' ρ : 𝒵χ, (Zc.mult (ρ : ℂ) : ℂ) * (tri T (ρ : ℂ).im : ℂ) *
        ((s : ℂ) * zterm δ ((d : ℝ) * V - s / T) (ρ : ℂ).im) := by
    have e1 : (fun y => (W T y : ℂ) * F ((d : ℝ) * V - s / T + y)) =
        fun y => (s : ℂ) * ((W T y : ℂ) * Zchi δ ((d : ℝ) * V - s / T + y)) := funext fun y => by
      simp only [hFdef]; ring
    rw [e1, EF.cintegral_const_mul, integral_W_Zchi hGRH hT hδ hδ1, ← tsum_mul_left]
    exact tsum_congr fun ρ => by ring
  rw [hint] at hlow
  have htail := hY₀ _ hv₁
  rw [neg_sub] at htail
  have hup := re_sum_le_s hs hGRH hT hδ hδ1 le_rfl S hS hal
  rw [← N_eq_sum_filter S hS] at hup
  have hτ0 : 0 ≤ ∫ y, (Iio (V₁ - ((d : ℝ) * V - s / T))).indicator (W T) y :=
    integral_nonneg fun y => indicator_nonneg (fun y _ => W_nonneg hT y) y
  have hBτ : Bδχ δ * ∫ y, (Iio (V₁ - ((d : ℝ) * V - s / T))).indicator (W T) y ≤ 1 := by
    rw [le_div_iff₀ (by positivity)] at htail
    nlinarith
  have hNT : |B₀| + 2 + 2 * e * Z₂χ < (Zc.N 1 (T / 2) : ℝ) / (4 * π * T) := by
    rw [lt_div_iff₀ (by positivity)]; linarith
  linarith

/-! ### Littlewood modulo 4 under GRH(χ₄) -/

/-- **Under GRH(χ₄), `π(n; 4, 1) − π(n; 4, 3) > K √n / log n` for infinitely many `n`, for every `K`.** -/
theorem frequently_race_gt_of_grh (hGRH : GRHchi4) (K : ℝ) :
    ∃ᶠ n : ℕ in atTop, K * √(n : ℝ) / Real.log n < race n := by
  by_contra hcon
  rw [Filter.not_frequently] at hcon
  have hr : ∀ᶠ n : ℕ in atTop, race n ≤ K * √(n : ℝ) / Real.log n := hcon.mono fun n h => not_lt.mp h
  obtain ⟨B, hB⟩ := eventually_re_Zchi_ge hGRH hr
  exact false_of_eventually_s_re_Zchi_ge (Or.inl rfl) hGRH
    ⟨B, fun δ hδ hδ1 => (hB δ hδ hδ1).mono fun v hv => by rw [one_mul]; exact hv⟩

/-- **Under GRH(χ₄), `π(n; 4, 1) − π(n; 4, 3) < −K √n / log n` for infinitely many `n`, for every `K`.** -/
theorem frequently_race_lt_of_grh (hGRH : GRHchi4) (K : ℝ) :
    ∃ᶠ n : ℕ in atTop, race n < -(K * √(n : ℝ) / Real.log n) := by
  by_contra hcon
  rw [Filter.not_frequently] at hcon
  have hr : ∀ᶠ n : ℕ in atTop, -(K * √(n : ℝ) / Real.log n) ≤ race n :=
    hcon.mono fun n h => not_lt.mp h
  obtain ⟨B, hB⟩ := eventually_re_Zchi_le hGRH hr
  exact false_of_eventually_s_re_Zchi_ge (Or.inr rfl) hGRH
    ⟨B, fun δ hδ hδ1 => (hB δ hδ hδ1).mono fun v hv => by linarith⟩

lemma eventually_half_le_scale : ∀ᶠ n : ℕ in atTop, 1 / 2 ≤ √(n : ℝ) / Real.log n := by
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hl : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn)
  have h := Real.log_le_rpow_div hn0.le (by norm_num : (0 : ℝ) < 1 / 2)
  rw [← Real.sqrt_eq_rpow, show √(n : ℝ) / (1 / 2) = 2 * √(n : ℝ) by ring] at h
  rw [le_div_iff₀ hl]; linarith

/-- **Under GRH(χ₄), `π(n; 4, 1) − π(n; 4, 3) − a` changes sign infinitely often, for every constant `a`.** -/
theorem race_sign_changes_of_grh (hGRH : GRHchi4) (a : ℝ) :
    (∃ᶠ n : ℕ in atTop, a < race n) ∧ ∃ᶠ n : ℕ in atTop, race n < a := by
  constructor
  · refine ((frequently_race_gt_of_grh hGRH (2 * |a|)).and_eventually eventually_half_le_scale).mono
      fun n hn => ?_
    have : |a| ≤ 2 * |a| * √(n : ℝ) / Real.log n := by
      rw [mul_div_assoc]; nlinarith [abs_nonneg a, hn.2]
    linarith [le_abs_self a, hn.1]
  · refine ((frequently_race_lt_of_grh hGRH (2 * |a|)).and_eventually eventually_half_le_scale).mono
      fun n hn => ?_
    have : |a| ≤ 2 * |a| * √(n : ℝ) / Real.log n := by
      rw [mul_div_assoc]; nlinarith [abs_nonneg a, hn.2]
    linarith [neg_abs_le a, hn.1]

/-- **Littlewood's theorem modulo 4, under GRH for `L(s, χ₄)`**, in formal-conjectures' wording
(`littlewood_mod_four_sign_changes`, ChebyshevBias.lean `9097e2f9`), with formal-conjectures' `hGRH` of
`knapowski_turan_natural_density_false` as the only hypothesis. -/
theorem littlewood_mod_four_sign_changes_of_grh
    (hGRH : ∀ s : ℂ, 0 < s.re → s.re < 1 →
      DirichletCharacter.LFunction (ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)) s = 0 → s.re = 1 / 2) :
    chebyshevModFourLeadSet.Infinite ∧
      {n : ℕ | primeCountingMod n 4 3 < primeCountingMod n 4 1}.Infinite := by
  obtain ⟨h1, h2⟩ := race_sign_changes_of_grh hGRH 0
  refine ⟨Nat.frequently_atTop_iff_infinite.mp (h2.mono fun n hn => ?_),
    Nat.frequently_atTop_iff_infinite.mp (h1.mono fun n hn => ?_)⟩
  · exact (mem_chebyshevModFourLeadSet_iff n).mpr hn
  · exact (race_pos_iff n).mpr hn

end LeanClassics.ChebyshevMod4
