import LeanClassics.PiLiEF
import LeanClassics.PiLiFejer
import LeanClassics.Hadamard
import LeanClassics.Corollaries
import LeanClassics.ZetaNearReal
import Zeta23.RvM.NcountWindow

/-!
# Littlewood's theorem: `π(x) − Li(x)` changes sign infinitely often

Ingham's method (Ingham 1936; Montgomery–Vaughan, *Multiplicative Number Theory I*, §15.2), run on the
explicit formula with a Fejér average and Dirichlet alignment instead of Kronecker.

Assume RH and `π(n) ≤ Li(n) + a` for all large `n` (any constant `a`). By `PiLiEF.eventually_re_Zf_ge`,
`Re Z(v) ≥ −B` for all large `v`, where `Z(v) = Σ_ρ m_ρ e^{iγv} K̂_δ(γ)/(1/2 + iγ)` and `B` does not
depend on `δ`. Average `Z(v₁ + y)` against the Fejér kernel `W_T(y) ≥ 0`, whose Fourier transform is
the triangle `(1 − |γ|/T)₊` (`integral_W_Z`): the average is the FINITE sum
`Σ_{|γ|<T} m_ρ (1 − |γ|/T) e^{iγv₁} K̂(γ)/(1/2 + iγ)`, and it is `≥ −B − 1` for large `v₁`
(`re_integral_ge`). With `δ = 1/(2T)` and `v₁ = v_D − 1/T`, where `e^{iγ v_D} ≈ 1` for all `|γ| < T`
(Dirichlet), every term has real part `≤ (e^{1/2}/2 − γ²/(πT))/|ρ|²` (`PiLiTest.re_Khat_mul_le`), so the
sum is `≤ (e^{1/2}/2) Σ m/γ² + 1 − N(1, T/2)/(4πT)` (`re_sum_le`). Since `N(T) ~ (T/2π) log T`, this
contradicts the lower bound for large `T`.

Main results:
* `frequently_Li_add_lt_primeCounting_of_RH`: RH ⇒ `Li(n) + a < π(n)` for infinitely many `n`.
* `primeCounting_sub_Li_add_sign_changes`: unconditionally, for every `a`, `π(n) < Li(n) + a` and
  `π(n) > Li(n) + a` both hold for infinitely many `n` (with `PiLiOmegaPM` for the case that RH fails).
  `a = li 2` is the classical statement for `li(x) = Li(x) + li 2`.
-/

open MeasureTheory Complex Set Filter Topology
open scoped Real

noncomputable section

namespace LeanClassics.PiLiIngham

open LeanClassics.PiLiTest LeanClassics.PiLiPrime LeanClassics.PiLiEF LeanClassics.PiLiFejer
open LeanClassics.PiLiOmegaPM (Li)
open Zeta23 Zeta23.XiPrime Zeta23.XiPrime.ZeroFree

local notation "𝒵" => zetaZeroConfig.carrier

instance : Countable 𝒵 := LeanClassics.ZeroSum.carrier_countable.to_subtype

variable {δ T : ℝ}

/-! ### `Z(v)` is bounded and continuous -/

/-- `B_δ = Σ_ρ m_ρ |K̂(γ)|/|1/2 + iγ|`, a bound for `|Z(v)|`. -/
def Bδ (δ : ℝ) : ℝ := ∑' ρ : 𝒵, (zeroMult (ρ : ℂ) : ℝ) * ‖zterm δ 0 (ρ : ℂ).im‖

lemma norm_mzterm (δ v : ℝ) (ρ : 𝒵) :
    ‖(zeroMult (ρ : ℂ) : ℂ) * zterm δ v (ρ : ℂ).im‖ = (zeroMult (ρ : ℂ) : ℝ) * ‖zterm δ 0 (ρ : ℂ).im‖ := by
  rw [norm_mul, Complex.norm_natCast, norm_zterm_eq]

lemma Bδ_nonneg : 0 ≤ Bδ δ := tsum_nonneg fun _ => by positivity

lemma norm_Zf_le (hδ : 0 < δ) (hδ1 : δ ≤ 1) (v : ℝ) : ‖Zf δ v‖ ≤ Bδ δ := by
  have hs := summable_norm_zterm hδ hδ1
  refine (norm_tsum_le_tsum_norm (hs.congr fun ρ => (norm_mzterm δ v ρ).symm)).trans (le_of_eq ?_)
  exact tsum_congr fun ρ => norm_mzterm δ v ρ

lemma continuous_zterm (δ γ : ℝ) : Continuous fun v : ℝ => zterm δ v γ := by
  unfold zterm; fun_prop

lemma continuous_Zf (hδ : 0 < δ) (hδ1 : δ ≤ 1) : Continuous (Zf δ) := by
  show Continuous fun v => ∑' ρ : 𝒵, (zeroMult (ρ : ℂ) : ℂ) * zterm δ v (ρ : ℂ).im
  exact continuous_tsum (fun ρ => continuous_const.mul (continuous_zterm δ _))
    (summable_norm_zterm hδ hδ1) (fun ρ v => (norm_mzterm δ v ρ).le)

/-! ### The Fejér average -/

lemma integrable_W_cexp (hT : 0 < T) (γ : ℝ) :
    Integrable fun y : ℝ => (W T y : ℂ) * cexp (I * γ * y) := by
  refine Integrable.mono' (integrable_W hT)
    ((Complex.measurable_ofReal.comp measurable_W).aestronglyMeasurable.mul
      (Continuous.aestronglyMeasurable (by fun_prop))) (Eventually.of_forall fun y => ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (W_nonneg hT y),
    show I * (γ : ℂ) * y = ((γ * y : ℝ) : ℂ) * I by push_cast; ring, Complex.norm_exp_ofReal_mul_I,
    mul_one]

/-- **Fubini.** `∫ W_T(y) Z(v₁ + y) dy = Σ_ρ m_ρ (1 − |γ|/T)₊ e^{iγv₁} K̂(γ)/(1/2 + iγ)`. -/
lemma integral_W_Z (hT : 0 < T) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (v₁ : ℝ) :
    ∫ y, (W T y : ℂ) * Zf δ (v₁ + y) =
      ∑' ρ : 𝒵, (zeroMult (ρ : ℂ) : ℂ) * (tri T (ρ : ℂ).im : ℂ) * zterm δ v₁ (ρ : ℂ).im := by
  have hterm : ∀ (ρ : 𝒵) (y : ℝ), (W T y : ℂ) * ((zeroMult (ρ : ℂ) : ℂ) * zterm δ (v₁ + y) (ρ : ℂ).im) =
      ((zeroMult (ρ : ℂ) : ℂ) * zterm δ v₁ (ρ : ℂ).im) * ((W T y : ℂ) * cexp (I * (ρ : ℂ).im * y)) := by
    intro ρ y
    simp only [zterm]
    rw [show I * (((ρ : ℂ).im : ℝ) : ℂ) * ((v₁ + y : ℝ) : ℂ) =
      I * (((ρ : ℂ).im : ℝ) : ℂ) * v₁ + I * (((ρ : ℂ).im : ℝ) : ℂ) * y by push_cast; ring,
      Complex.exp_add]
    ring
  have hint : ∀ ρ : 𝒵, Integrable fun y =>
      (W T y : ℂ) * ((zeroMult (ρ : ℂ) : ℂ) * zterm δ (v₁ + y) (ρ : ℂ).im) := by
    intro ρ
    simp_rw [hterm ρ]
    exact (integrable_W_cexp hT _).const_mul _
  have hnorm : ∀ ρ : 𝒵, ∫ y, ‖(W T y : ℂ) * ((zeroMult (ρ : ℂ) : ℂ) * zterm δ (v₁ + y) (ρ : ℂ).im)‖ =
      (zeroMult (ρ : ℂ) : ℝ) * ‖zterm δ 0 (ρ : ℂ).im‖ := by
    intro ρ
    have : (fun y => ‖(W T y : ℂ) * ((zeroMult (ρ : ℂ) : ℂ) * zterm δ (v₁ + y) (ρ : ℂ).im)‖) =
        fun y => W T y * ((zeroMult (ρ : ℂ) : ℝ) * ‖zterm δ 0 (ρ : ℂ).im‖) := funext fun y => by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (W_nonneg hT y), norm_mzterm]
    rw [this, integral_mul_const, integral_W hT, one_mul]
  have e : (fun y => (W T y : ℂ) * Zf δ (v₁ + y)) = fun y =>
      ∑' ρ : 𝒵, (W T y : ℂ) * ((zeroMult (ρ : ℂ) : ℂ) * zterm δ (v₁ + y) (ρ : ℂ).im) :=
    funext fun y => by rw [Zf, ← tsum_mul_left]
  rw [e, ← integral_tsum_of_summable_integral_norm hint
    (by simp_rw [hnorm]; exact summable_norm_zterm hδ hδ1)]
  refine tsum_congr fun ρ => ?_
  simp_rw [hterm ρ]
  rw [EF.cintegral_const_mul, integral_W_mul_cexp hT]
  ring

/-! ### The lower bound -/

lemma tendsto_tail (hT : 0 < T) :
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

/-- `Re ∫ W_T(y) Z(v₁ + y) dy ≥ −B − B_δ ∫_{y < V₁ − v₁} W_T` when `Re Z(v) ≥ −B` for `v ≥ V₁`. -/
lemma re_integral_ge (hT : 0 < T) (hδ : 0 < δ) (hδ1 : δ ≤ 1) {B V₁ v₁ : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ v, V₁ ≤ v → -B ≤ (Zf δ v).re) :
    -B - Bδ δ * ∫ y, (Iio (V₁ - v₁)).indicator (W T) y ≤
      (∫ y, (W T y : ℂ) * Zf δ (v₁ + y)).re := by
  have hc : Continuous fun y => Zf δ (v₁ + y) :=
    (continuous_Zf hδ hδ1).comp (continuous_const.add continuous_id)
  have hint : Integrable fun y => (W T y : ℂ) * Zf δ (v₁ + y) := by
    refine Integrable.mono' ((integrable_W hT).mul_const (Bδ δ))
      ((Complex.measurable_ofReal.comp measurable_W).aestronglyMeasurable.mul hc.aestronglyMeasurable)
      (Eventually.of_forall fun y => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (W_nonneg hT y)]
    exact mul_le_mul_of_nonneg_left (norm_Zf_le hδ hδ1 _) (W_nonneg hT y)
  have hre : (∫ y, (W T y : ℂ) * Zf δ (v₁ + y)).re = ∫ y, W T y * (Zf δ (v₁ + y)).re := by
    have h := integral_re hint
    simp only [RCLike.re_to_complex] at h
    rw [← h]
    congr 1; ext y; rw [Complex.re_ofReal_mul]
  rw [hre]
  have hind : Integrable ((Iio (V₁ - v₁)).indicator (W T)) :=
    (integrable_W hT).indicator measurableSet_Iio
  have hintR : Integrable fun y => W T y * (Zf δ (v₁ + y)).re := by
    refine Integrable.mono' ((integrable_W hT).mul_const (Bδ δ))
      (measurable_W.aestronglyMeasurable.mul (Complex.continuous_re.comp hc).aestronglyMeasurable)
      (Eventually.of_forall fun y => ?_)
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (W_nonneg hT y)]
    exact mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans (norm_Zf_le hδ hδ1 _))
      (W_nonneg hT y)
  have hlow : ∀ y, -B * W T y - Bδ δ * (Iio (V₁ - v₁)).indicator (W T) y ≤
      W T y * (Zf δ (v₁ + y)).re := by
    intro y
    have hW := W_nonneg hT y
    have hZ : -(Bδ δ) ≤ (Zf δ (v₁ + y)).re := by
      linarith [neg_abs_le (Zf δ (v₁ + y)).re, Complex.abs_re_le_norm (Zf δ (v₁ + y)),
        norm_Zf_le hδ hδ1 (v₁ + y)]
    by_cases hy : y ∈ Iio (V₁ - v₁)
    · rw [indicator_of_mem hy]; nlinarith
    · rw [indicator_of_notMem hy]
      have := hB (v₁ + y) (by simp only [mem_Iio, not_lt] at hy; linarith)
      nlinarith
  calc -B - Bδ δ * ∫ y, (Iio (V₁ - v₁)).indicator (W T) y
      = ∫ y, (-B * W T y - Bδ δ * (Iio (V₁ - v₁)).indicator (W T) y) := by
        rw [integral_sub ((integrable_W hT).const_mul _) (hind.const_mul _), integral_const_mul,
          integral_const_mul, integral_W hT]; ring
    _ ≤ ∫ y, W T y * (Zf δ (v₁ + y)).re :=
        integral_mono (((integrable_W hT).const_mul _).sub (hind.const_mul _)) hintR hlow

/-! ### The upper bound at an aligned point -/

lemma re_term_le (hT : 0 < T) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hδT : δ ≤ 1 / (2 * T)) {γ vD η : ℝ}
    (hγ : |γ| ≤ T) (hγ0 : γ ≠ 0) (hal : ‖cexp (I * γ * vD) - 1‖ ≤ η) :
    (zterm δ (vD - 1 / T) γ).re ≤
      (Real.exp (1 / 2) / 2 - γ ^ 2 / (π * T)) / (1 / 4 + γ ^ 2) + η * (Real.exp (1 / 2) / |γ|) := by
  set Y := cexp (I * γ * ((-(1 / T) : ℝ) : ℂ)) * Khat δ γ / ((1 / 2 : ℂ) + I * γ) with hYdef
  have hz : zterm δ (vD - 1 / T) γ = cexp (I * γ * vD) * Y := by
    simp only [zterm, hYdef]
    rw [show I * (γ : ℂ) * ((vD - 1 / T : ℝ) : ℂ) = I * γ * vD + I * γ * ((-(1 / T) : ℝ) : ℂ) by
      push_cast; ring, Complex.exp_add]
    ring
  have hq : (0 : ℝ) < 1 / 4 + γ ^ 2 := by positivity
  have hden : ((1 / 2 : ℂ) + I * γ) * ((1 / 2 : ℂ) - I * γ) = ((1 / 4 + γ ^ 2 : ℝ) : ℂ) := by
    push_cast; ring_nf; rw [I_sq]; ring
  have hY : Y = Khat δ γ * cexp (I * γ * ((-(1 / T) : ℝ) : ℂ)) * ((1 / 2 : ℂ) - I * γ) /
      ((1 / 4 + γ ^ 2 : ℝ) : ℂ) := by
    rw [← hden, hYdef, mul_comm ((1 / 2 : ℂ) + I * γ), ← div_div,
      mul_div_assoc (Khat δ γ * cexp (I * γ * ((-(1 / T) : ℝ) : ℂ))),
      div_self (sub_ne_zero.mpr fun h => by
        have := congrArg Complex.re h; simp at this)]
    ring
  have hYre : Y.re ≤ (Real.exp (1 / 2) / 2 - γ ^ 2 / (π * T)) / (1 / 4 + γ ^ 2) := by
    rw [hY, Complex.div_ofReal_re]
    exact div_le_div_of_nonneg_right (re_Khat_mul_le hT hδ hδ1 hδT hγ) hq.le
  have hYn : ‖Y‖ ≤ Real.exp (1 / 2) / |γ| := by
    rw [hYdef, norm_div, norm_mul, norm_cexp_I_mul_mul, one_mul]
    exact div_le_div₀ (Real.exp_pos _).le (norm_Khat_le hδ hδ1 γ) (abs_pos.mpr hγ0)
      (abs_le_norm_half_add γ)
  have hη : 0 ≤ η := (norm_nonneg _).trans hal
  rw [hz, show cexp (I * γ * vD) * Y = Y + (cexp (I * γ * vD) - 1) * Y by ring, Complex.add_re]
  have h2 : ((cexp (I * γ * vD) - 1) * Y).re ≤ η * (Real.exp (1 / 2) / |γ|) := by
    refine (Complex.re_le_norm _).trans ?_
    rw [norm_mul]
    exact mul_le_mul hal hYn (norm_nonneg _) hη
  linarith

/-- **The aligned sum.** If `|e^{iγ v_D} − 1| ≤ η` for every `|γ| < T`, then
`Re Σ_ρ m (1 − |γ|/T)₊ e^{iγ(v_D − 1/T)} K̂/(1/2 + iγ) ≤ (e^{1/2}/2) Z₂ + η e^{1/2} Σ_{|γ|<T} m/|γ|
 − (Σ_{1 < γ ≤ T/2} m)/(4πT)`. -/
lemma re_sum_le (hT : 0 < T) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hδT : δ ≤ 1 / (2 * T)) (S : Finset 𝒵)
    (hS : ∀ ρ : 𝒵, ρ ∈ S ↔ |(ρ : ℂ).im| < T) {vD η : ℝ}
    (hal : ∀ ρ ∈ S, ‖cexp (I * (ρ : ℂ).im * vD) - 1‖ ≤ η) :
    (∑' ρ : 𝒵, (zeroMult (ρ : ℂ) : ℂ) * (tri T (ρ : ℂ).im : ℂ) * zterm δ (vD - 1 / T) (ρ : ℂ).im).re ≤
      Real.exp (1 / 2) / 2 * Z₂ + η * Real.exp (1 / 2) * ∑ ρ ∈ S, (zeroMult (ρ : ℂ) : ℝ) / |(ρ : ℂ).im|
        - (∑ ρ ∈ S.filter (fun ρ : 𝒵 => 1 < (ρ : ℂ).im ∧ (ρ : ℂ).im ≤ T / 2),
            (zeroMult (ρ : ℂ) : ℝ)) / (4 * π * T) := by
  rw [tsum_eq_sum (s := S) (fun ρ hρ => by
    rw [tri_eq_zero hT (not_lt.mp ((hS ρ).not.mp hρ))]; simp), Complex.re_sum]
  set e := Real.exp (1 / 2)
  have he : 0 < e := Real.exp_pos _
  have hterm : ∀ ρ ∈ S, ((zeroMult (ρ : ℂ) : ℂ) * (tri T (ρ : ℂ).im : ℂ) *
      zterm δ (vD - 1 / T) (ρ : ℂ).im).re ≤
      e / 2 * ((zeroMult (ρ : ℂ) : ℝ) / (ρ : ℂ).im ^ 2)
        + η * e * ((zeroMult (ρ : ℂ) : ℝ) / |(ρ : ℂ).im|)
        - (if 1 < (ρ : ℂ).im ∧ (ρ : ℂ).im ≤ T / 2 then (zeroMult (ρ : ℂ) : ℝ) / (4 * π * T) else 0) := by
    intro ρ hρ
    set γ := (ρ : ℂ).im
    set m := (zeroMult (ρ : ℂ) : ℝ)
    set t := tri T γ
    have hγT : |γ| < T := (hS ρ).mp hρ
    have hγ0 : γ ≠ 0 := LeanClassics.VonKoch.im_ne_zero ρ
    have hγa : 0 < |γ| := abs_pos.mpr hγ0
    have hγ2 : 0 < γ ^ 2 := by positivity
    have hm : 0 ≤ m := Nat.cast_nonneg _
    have ht0 : 0 ≤ t := tri_nonneg _
    have ht1 : t ≤ 1 := tri_le_one hT _
    have hη : 0 ≤ η := (norm_nonneg _).trans (hal ρ hρ)
    have hz := re_term_le hT hδ hδ1 hδT hγT.le hγ0 (hal ρ hρ)
    rw [show ((zeroMult (ρ : ℂ) : ℂ) * (t : ℂ)) = ((m * t : ℝ) : ℂ) by
      rw [Complex.ofReal_mul]; simp only [m, Complex.ofReal_natCast],
      Complex.re_ofReal_mul]
    have hmt : 0 ≤ m * t := mul_nonneg hm ht0
    have h1 := mul_le_mul_of_nonneg_left hz hmt
    have hq : 0 < 1 / 4 + γ ^ 2 := by positivity
    -- the three pieces
    have ha : m * t * (e / 2 / (1 / 4 + γ ^ 2)) ≤ e / 2 * (m / γ ^ 2) := by
      have : t / (1 / 4 + γ ^ 2) ≤ 1 / γ ^ 2 :=
        div_le_div₀ zero_le_one ht1 hγ2 (by linarith)
      calc m * t * (e / 2 / (1 / 4 + γ ^ 2)) = e / 2 * m * (t / (1 / 4 + γ ^ 2)) := by ring
        _ ≤ e / 2 * m * (1 / γ ^ 2) := by gcongr
        _ = e / 2 * (m / γ ^ 2) := by ring
    have hb : m * t * (η * (e / |γ|)) ≤ η * e * (m / |γ|) := by
      have : m * t * (η * (e / |γ|)) = η * e * (m / |γ|) * t := by ring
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
  have hZ : ∑ ρ ∈ S, (zeroMult (ρ : ℂ) : ℝ) / (ρ : ℂ).im ^ 2 ≤ Z₂ :=
    summable_m_div_sq.sum_le_tsum S fun ρ _ => by positivity
  have := mul_le_mul_of_nonneg_left hZ (by positivity : (0 : ℝ) ≤ e / 2)
  linarith

/-! ### Counting -/

lemma Ncount_eq_sum_filter (S : Finset 𝒵) (hS : ∀ ρ : 𝒵, ρ ∈ S ↔ |(ρ : ℂ).im| < T) :
    (Zeta23.Ncount 1 (T / 2) : ℝ) =
      ∑ ρ ∈ S.filter (fun ρ : 𝒵 => 1 < (ρ : ℂ).im ∧ (ρ : ℂ).im ≤ T / 2), (zeroMult (ρ : ℂ) : ℝ) := by
  set S' := S.filter (fun ρ : 𝒵 => 1 < (ρ : ℂ).im ∧ (ρ : ℂ).im ≤ T / 2)
  have hset : Zeta23.zerosIn 1 (T / 2) = ((S'.map (Function.Embedding.subtype _) : Finset ℂ) : Set ℂ) := by
    ext z
    simp only [Zeta23.zerosIn, Set.mem_ofPred_eq, Finset.coe_map, Function.Embedding.coe_subtype,
      Set.mem_image, Finset.mem_coe, S', Finset.mem_filter]
    constructor
    · rintro ⟨hz, h1, h2⟩
      refine ⟨⟨z, hz⟩, ⟨(hS _).mpr ?_, h1, h2⟩, rfl⟩
      rw [abs_lt]; constructor <;> simp <;> linarith
    · rintro ⟨ρ, ⟨-, h1, h2⟩, rfl⟩
      exact ⟨ρ.2, h1, h2⟩
  rw [Zeta23.Ncount, hset, finsum_mem_coe_finset, Finset.sum_map, Nat.cast_sum]
  rfl

/-- `N(1, T/2) > 4πT K` for some `T ≥ 2` (from `N(T) ~ (T/2π) log T`). -/
lemma exists_T (K : ℝ) : ∃ T : ℝ, 2 ≤ T ∧ 4 * π * T * K < Zeta23.Ncount 1 (T / 2) := by
  have hequiv := LeanClassics.RvM.zeroCount_isEquivalent
  have hset : ∀ t : ℝ, (∑ᶠ ρ ∈ {ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im ∧ ρ.im ≤ t},
      (analyticOrderAt riemannZeta ρ).toNat) = Zeta23.Ncount 0 t := by
    intro t
    have : {ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im ∧ ρ.im ≤ t} =
        Zeta23.zerosIn 0 t := by
      ext ρ; simp only [Zeta23.zerosIn, Zeta23.IsNontrivialZero, Set.mem_ofPred_eq, and_assoc]
    rw [this]; rfl
  have e1 : (fun t : ℝ => ((∑ᶠ ρ ∈ {ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im ∧
      ρ.im ≤ t}, (analyticOrderAt riemannZeta ρ).toNat : ℕ) : ℝ)) =
      fun t => (Zeta23.Ncount 0 t : ℝ) := funext fun t => by rw [hset]
  rw [e1] at hequiv
  have hlow : ∀ᶠ t : ℝ in atTop, t / (2 * π) * Real.log t / 2 ≤ Zeta23.Ncount 0 t := by
    filter_upwards [hequiv.isLittleO.def (by norm_num : (0 : ℝ) < 1 / 2), eventually_ge_atTop 1]
      with t ht ht1
    simp only [Pi.sub_apply] at ht
    have hv : 0 ≤ t / (2 * π) * Real.log t := by
      have := Real.log_nonneg ht1; have := Real.pi_pos; positivity
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hv] at ht
    linarith [neg_abs_le ((Zeta23.Ncount 0 t : ℝ) - t / (2 * π) * Real.log t)]
  set N₁ := (Zeta23.Ncount 0 1 : ℝ)
  obtain ⟨t, ht, ht1, hlog⟩ := (hlow.and ((eventually_ge_atTop 1).and
    (Real.tendsto_log_atTop.eventually_gt_atTop (32 * π ^ 2 * K + 4 * π * N₁)))).exists
  refine ⟨2 * t, by linarith, ?_⟩
  rw [show 2 * t / 2 = t by ring]
  have hadd := Zeta23.Ncount_add (a := 0) (b := 1) (c := t) zero_le_one ht1
  have hN : (Zeta23.Ncount 1 t : ℝ) = Zeta23.Ncount 0 t - N₁ := by rw [hadd]; push_cast; ring
  rw [hN]
  have hN1 : 0 ≤ N₁ := Nat.cast_nonneg _
  have hπ := Real.pi_pos
  have h1 : t / (4 * π) * (32 * π ^ 2 * K + 4 * π * N₁) < t / (2 * π) * Real.log t / 2 := by
    have : t / (2 * π) * Real.log t / 2 = t / (4 * π) * Real.log t := by ring
    rw [this]; exact mul_lt_mul_of_pos_left hlog (by positivity)
  have h2 : t / (4 * π) * (32 * π ^ 2 * K + 4 * π * N₁) = 8 * π * t * K + t * N₁ := by
    field_simp; ring
  have h3 : N₁ ≤ t * N₁ := le_mul_of_one_le_left hN1 ht1
  nlinarith

/-! ### Littlewood's theorem -/

/-- **Ingham's contradiction.** `Re Z(v) ≥ −B` for all large `v`, with `B` independent of `δ ∈ (0, 1]`,
is impossible: at a Dirichlet-aligned point the Fejér average of `Z` is `≤ C − N(1, T/2)/(4πT)`. -/
theorem false_of_eventually_re_Zf_ge
    (hB₀ : ∃ B₀ : ℝ, ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ᶠ v in atTop, -B₀ ≤ (Zf δ v).re) : False := by
  obtain ⟨B₀, hB₀⟩ := hB₀
  obtain ⟨T, hT2, hN⟩ := exists_T (|B₀| + 2 + Real.exp (1 / 2) / 2 * Z₂)
  have hT : 0 < T := by linarith
  have hδ : 0 < 1 / (2 * T) := by positivity
  have hδ1 : 1 / (2 * T) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  obtain ⟨V₁, hV₁⟩ := eventually_atTop.mp (hB₀ (1 / (2 * T)) hδ hδ1)
  have hB : ∀ v, V₁ ≤ v → -|B₀| ≤ (Zf (1 / (2 * T)) v).re := fun v hv =>
    (neg_le_neg (le_abs_self B₀)).trans (hV₁ v hv)
  have hBδ0 := Bδ_nonneg (δ := 1 / (2 * T))
  obtain ⟨Y₀, hY₀⟩ := eventually_atTop.mp ((tendsto_tail hT).eventually
    (ge_mem_nhds (show (0 : ℝ) < 1 / (Bδ (1 / (2 * T)) + 1) by positivity)))
  -- the zeros with `|γ| < T`
  have hfin : {ρ : 𝒵 | |(ρ : ℂ).im| < T}.Finite := by
    refine ((zetaZeroConfig.finite_window (-T) T).preimage Subtype.val_injective.injOn).subset ?_
    intro ρ hρ
    have h := abs_lt.mp (show |(ρ : ℂ).im| < T from hρ)
    exact ⟨ρ.2, h.1, h.2.le⟩
  set S := hfin.toFinset
  have hS : ∀ ρ : 𝒵, ρ ∈ S ↔ |(ρ : ℂ).im| < T := fun ρ => by
    rw [Set.Finite.mem_toFinset]; rfl
  set MS := ∑ ρ ∈ S, (zeroMult (ρ : ℂ) : ℝ) / |(ρ : ℂ).im|
  have hMS : 0 ≤ MS := Finset.sum_nonneg fun _ _ => by positivity
  set e := Real.exp (1 / 2)
  have he : 0 < e := Real.exp_pos _
  set Q : ℕ := ⌈2 * π * e * MS⌉₊ + 1 with hQdef
  have hQ : 0 < Q := Nat.succ_pos _
  have hQpos : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hηMS : 2 * π / Q * e * MS ≤ 1 := by
    have hQr : 2 * π * e * MS < Q := by
      have := Nat.le_ceil (2 * π * e * MS)
      rw [hQdef]; push_cast; linarith
    rw [show 2 * π / Q * e * MS = (2 * π * e * MS) / Q by ring, div_le_one hQpos]
    exact hQr.le
  -- Dirichlet alignment
  set V := |V₁| + |Y₀| + 2
  have hV : 0 < V := by positivity
  set α : Fin S.card → ℝ := fun j => ((S.equivFin.symm j : 𝒵) : ℂ).im * V / (2 * π)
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
  have hv₁ : Y₀ ≤ ((d : ℝ) * V - 1 / T) - V₁ := by
    have hd1' : (1 : ℝ) ≤ d := by exact_mod_cast hd1
    have : V ≤ (d : ℝ) * V := by nlinarith
    have h1T : 1 / T ≤ 1 := by rw [div_le_one hT]; linarith
    linarith [le_abs_self V₁, le_abs_self Y₀]
  -- the two bounds
  have hlow := re_integral_ge hT hδ hδ1 (abs_nonneg B₀) hB (v₁ := (d : ℝ) * V - 1 / T)
  rw [integral_W_Z hT hδ hδ1] at hlow
  have htail := hY₀ _ hv₁
  rw [neg_sub] at htail
  have hup := re_sum_le hT hδ hδ1 le_rfl S hS hal
  rw [← Ncount_eq_sum_filter S hS] at hup
  have hτ0 : 0 ≤ ∫ y, (Iio (V₁ - ((d : ℝ) * V - 1 / T))).indicator (W T) y :=
    integral_nonneg fun y => indicator_nonneg (fun y _ => W_nonneg hT y) y
  have hBτ : Bδ (1 / (2 * T)) * ∫ y, (Iio (V₁ - ((d : ℝ) * V - 1 / T))).indicator (W T) y ≤ 1 := by
    rw [le_div_iff₀ (by positivity)] at htail
    nlinarith
  have hNT : |B₀| + 2 + e / 2 * Z₂ < (Zeta23.Ncount 1 (T / 2) : ℝ) / (4 * π * T) := by
    rw [lt_div_iff₀ (by positivity)]; linarith
  have hηMS' : 2 * π / Q * e * MS = 2 * π / Q * Real.exp (1 / 2) * MS := rfl
  linarith

/-- **RH ⇒ `π(n) > Li(n) + a` for infinitely many `n`, for every constant `a`** (Littlewood 1914,
via Ingham's kernel method). With `a = li 2` this is `π(n) > li(n)` infinitely often. -/
theorem frequently_Li_add_lt_primeCounting_of_RH (hRH : RiemannHypothesis) (a : ℝ) :
    ∃ᶠ n : ℕ in atTop, Li n + a < Nat.primeCounting n := by
  by_contra hcon
  rw [Filter.not_frequently] at hcon
  have hπ : ∀ᶠ n : ℕ in atTop, (Nat.primeCounting n : ℝ) ≤ Li n + a :=
    hcon.mono fun n h => not_lt.mp h
  exact false_of_eventually_re_Zf_ge (eventually_re_Zf_ge hRH hπ)

theorem frequently_Li_lt_primeCounting_of_RH (hRH : RiemannHypothesis) :
    ∃ᶠ n : ℕ in atTop, Li n < Nat.primeCounting n := by
  simpa using frequently_Li_add_lt_primeCounting_of_RH hRH 0

/-- **Littlewood (1914).** For every constant `a`, `π(n) − Li(n) − a` changes sign infinitely often:
both `π(n) < Li(n) + a` and `π(n) > Li(n) + a` hold for infinitely many `n`. Unconditional: the RH case
is `frequently_Li_add_lt_primeCounting_of_RH` (and `PiLiOmegaPM` for the other side), the other case
is `PiLiOmegaPM.primeCounting_sub_Li_omega_pm_of_not_RH`. Since `li(x) = Li(x) + li 2`, this includes
the classical statement for `li`. -/
theorem primeCounting_sub_Li_add_sign_changes (a : ℝ) :
    (∃ᶠ n : ℕ in atTop, Li n + a < Nat.primeCounting n) ∧
      (∃ᶠ n : ℕ in atTop, (Nat.primeCounting n : ℝ) < Li n + a) := by
  have hlow : ∃ᶠ n : ℕ in atTop, (Nat.primeCounting n : ℝ) < Li n + a := by
    refine (LeanClassics.PiLiOmegaPM.primeCounting_sub_Li_omega_minus le_rfl (by norm_num : (0 : ℝ) < 1 / 2)
      |a|).mono fun n hn => ?_
    simp only [Real.rpow_zero, mul_one] at hn
    linarith [neg_abs_le a]
  by_cases hRH : RiemannHypothesis
  · exact ⟨frequently_Li_add_lt_primeCounting_of_RH hRH a, hlow⟩
  · obtain ⟨θ, hθ, h⟩ := LeanClassics.PiLiOmegaPM.primeCounting_sub_Li_omega_pm_of_not_RH hRH
    refine ⟨((h |a|).1.and_eventually (eventually_ge_atTop 1)).mono fun n hn => ?_, hlow⟩
    have h1 : (1 : ℝ) ≤ (n : ℝ) ^ θ := Real.one_le_rpow (by exact_mod_cast hn.2) (by linarith)
    have : |a| ≤ |a| * (n : ℝ) ^ θ := le_mul_of_one_le_right (abs_nonneg a) h1
    linarith [hn.1, le_abs_self a]

/-- **Littlewood (1914)**, `a = 0`: `π(n) − Li(n)` changes sign infinitely often. -/
theorem primeCounting_sub_Li_sign_changes :
    (∃ᶠ n : ℕ in atTop, Li n < Nat.primeCounting n) ∧
      (∃ᶠ n : ℕ in atTop, (Nat.primeCounting n : ℝ) < Li n) := by
  simpa using primeCounting_sub_Li_add_sign_changes 0

end LeanClassics.PiLiIngham
