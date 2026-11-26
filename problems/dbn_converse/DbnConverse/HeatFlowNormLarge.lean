import DbnConverse.HeatFlowNormIneq

/-!
# Heat-flow rung D4d-9 R6: `AriasNorm` for `|u| > 100`, and `AriasNorm` itself

Rung R5 (`HeatFlowNormIneq.lean`)
proved `‖Q_⌊a⌋(u)‖ ≤ 1/2 + ariasB'(a, u)` for `|u| ≤ 100` (`ariasNormSmall`). This file covers `|u| > 100` with crude
bounds on the saddle form of R1 (`Q_N(u) = e^{iπ/8} ∫ saddleF`, `saddleF = C0F · e^{h_u(z)}`, `z = ρ/2 + ητ`), and then
assembles the full named statement `AriasNorm` (no hypotheses).

**Exponent of `saddleF`.** `Re(2πiz² + h_u) = −u log‖1 + z/a‖ + Re(2πiz² + h_0)` (R4 `re_E`), and R4's `re_E_le` at
`u = 0` gives `Re(2πiz² + h_0) ≤ −πτ²/4 + 4π·hh|τ|`. On the line `‖1 + z/a‖ ≥ 7/10`
(`‖w‖² = (1+r+q)² + q² ≥ (1+r)²/2`, `|r| ≤ 1/100`), so for `u ≥ 0` the `u`-part is at most `(3/7)u`.

**`u ≤ −97` (`norm_Qr_neg`).** R4's `re_E_le` and two AM–GM steps give `‖saddleF‖ ≤ e^{3|u| + 142 + u²/10⁹} e^{−τ²/2}/2`
for every `u`, hence `‖Q‖ ≤ e^{3|u| + 143.5 + u²/10⁹} ≤ e^{(−u+5)(−u+4)−u} = tailG(u) ≤ ariasB'(a, u)`.

**`u ≥ 100` (`norm_Qr_pos`).** `Q − C₀int(ρ) = e^{iπ/8} ∫ C0F (e^{h} − 1)`, and pointwise (`norm_sub_C0F_le`, `u ≥ 0`)
`‖saddleF − C0F‖ ≤ Dpos(u, τ)/a` with
`Dpos = e^{3u/80} e^{7/4}/2 · ((3/2)u Z + (4π/3) Z³) e^{−3τ²} + e^{3u/7} e^{−τ²/2}`, `Z = 1/2 + |τ|`:
inner region `Z ≤ a/40` by `‖e^h − 1‖ ≤ ‖h‖e^{‖h‖}`, `‖h‖ ≤ Hf/a` and `‖h‖ ≤ 3u/80 + (π/30)Z²` (R1 `norm_hU_le`,
R4 `expo_inner`); far region `Z > a/40` by `‖saddleF‖ + ‖C0F‖ ≤ e^{3u/7 − πτ²/4 + 4π·hh|τ|}` and R4's `far_ineq1`.
So `‖Q‖ ≤ ‖C₀int‖ + ∫Dpos/a ≤ 1/2 + 16 e^{83u/80}/a ≤ 1/2 + 0.2·9^u/a` (`log 9 ≥ 2.079`, `u ≥ 100`).

PROVED here (no hypotheses, standard axioms): `norm_saddleF_le_gauss`, `integrable_saddleF`, `norm_Qr_neg`,
`norm_sub_C0F_le`, `norm_Qr_pos`, `AriasNormLarge`/`ariasNormLarge`, **`ariasNorm : AriasNorm`**, and
`approxDisk_of_rs : RSFormula → RSResidues → ApproxDisk X` (R0's `approxDisk_of_ariasNorm` with `AriasNorm` discharged).
-/

open Complex MeasureTheory Set Filter Topology
open scoped Real

noncomputable section

namespace DbnConverse.HeatFlow.NormLarge

open DbnConverse.HeatFlow.Approx DbnConverse.HeatFlow.SubGaussian DbnConverse.HeatFlow.C0
  DbnConverse.HeatFlow.Saddle DbnConverse.HeatFlow.Rem2 DbnConverse.HeatFlow DbnConverse.HeatFlow.Phase
  DbnConverse.HeatFlow.AriasNorm DbnConverse.HeatFlow.NormIneq DbnConverse.HeatFlow.Remainder

/-! ### The exponent of `saddleF` -/

/-- `Re(2πiz² + h_u) = −u log‖1 + z/a‖ + Re(2πiz² + h_0)`. -/
lemma re_E_split {a : ℝ} (ha : 0 < a) (u : ℝ) (z : ℂ) :
    (2 * π * I * z ^ 2 + hU a u z).re =
      -u * Real.log ‖1 + z / a‖ + (2 * π * I * z ^ 2 + hU a 0 z).re := by
  rw [re_E ha, re_E ha]; ring

/-- The `u = 0` exponent on the line: `Re(2πiz² + h_0) ≤ −πτ²/4 + 4π·hh|τ|` (R4 `re_E_le` at `u = 0`). -/
lemma re_E0_le {a ρ τ : ℝ} (ha : 69000 ≤ a) (hρ : |ρ| ≤ 1) :
    (2 * π * I * zOf ρ τ ^ 2 + hU a 0 (zOf ρ τ)).re ≤ -(π * τ ^ 2 / 4) + 4 * π * hh * |τ| := by
  have h := re_E_le (u := 0) (τ := τ) ha hρ
  have h0 : |(0 : ℝ)| * (Zf τ / a + 2) = 0 := by simp
  linarith

/-- On the line, `‖1 + z/a‖ ≥ 7/10`. -/
lemma norm_w_ge {a ρ : ℝ} (ha : 69000 ≤ a) (hρ : |ρ| ≤ 1) (τ : ℝ) :
    7 / 10 ≤ ‖1 + zOf ρ τ / (a : ℂ)‖ := by
  have ha0 : 0 < a := by linarith
  rw [one_add_x ha0]
  set r := ρ / (2 * a)
  set q := hh * τ / a
  have hr : |r| ≤ 1 / 100 := by
    simp only [r]
    rw [abs_div, abs_of_pos (by linarith : (0 : ℝ) < 2 * a), div_le_iff₀ (by linarith)]; linarith
  have hr' := abs_le.1 hr
  have hsq : ‖(⟨1 + r + q, q⟩ : ℂ)‖ ^ 2 = (1 + r + q) ^ 2 + q ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_mk]; ring
  have h1r : 0.99 ≤ 1 + r := by linarith
  have h49 : (49 / 100 : ℝ) ≤ ‖(⟨1 + r + q, q⟩ : ℂ)‖ ^ 2 := by
    rw [hsq]; nlinarith [sq_nonneg (2 * q + 1 + r), mul_le_mul h1r h1r (by norm_num) (by linarith)]
  have hn := norm_nonneg (⟨1 + r + q, q⟩ : ℂ)
  nlinarith

/-- **For `u ≥ 0`**: `Re(2πiz² + h_u) ≤ (3/7)u − πτ²/4 + 4π·hh|τ|`. -/
lemma re_E_le_pos {a u ρ τ : ℝ} (ha : 69000 ≤ a) (hρ : |ρ| ≤ 1) (hu : 0 ≤ u) :
    (2 * π * I * zOf ρ τ ^ 2 + hU a u (zOf ρ τ)).re ≤ 3 / 7 * u - π * τ ^ 2 / 4 + 4 * π * hh * |τ| := by
  have ha0 : 0 < a := by linarith
  rw [re_E_split ha0]
  have h0 := re_E0_le (τ := τ) ha hρ
  have hw := norm_w_ge ha hρ τ
  have hpos : 0 < ‖1 + zOf ρ τ / (a : ℂ)‖ := by linarith
  have hl := Real.one_sub_inv_le_log_of_pos hpos
  have hinv : ‖1 + zOf ρ τ / (a : ℂ)‖⁻¹ ≤ 10 / 7 := by
    rw [inv_le_comm₀ hpos (by norm_num)]; linarith
  have : -u * Real.log ‖1 + zOf ρ τ / (a : ℂ)‖ ≤ 3 / 7 * u := by nlinarith
  linarith

/-! ### A Gaussian bound for `saddleF`, every `u` -/

/-- `|u|(Z/a + 2) − πτ²/4 + 4π·hh|τ| ≤ 3|u| + 142 + u²/10⁹ − τ²/2` for `a ≥ 69000`. -/
lemma expo_gauss {a u τ : ℝ} (ha : 69000 ≤ a) :
    |u| * (Zf τ / a + 2) - π * τ ^ 2 / 4 + 4 * π * hh * |τ| ≤
      3 * |u| + 142 + u ^ 2 / 10 ^ 9 + -(1 / 2) * τ ^ 2 := by
  have ha0 : 0 < a := by linarith
  set v := |u| with hv
  set t := |τ| with ht
  have hv0 : 0 ≤ v := abs_nonneg u
  have ht0 : 0 ≤ t := abs_nonneg τ
  have hsq : τ ^ 2 = t ^ 2 := (sq_abs τ).symm
  have hu2 : u ^ 2 = v ^ 2 := (sq_abs u).symm
  set y := v / a with hy
  have hy0 : 0 ≤ y := div_nonneg hv0 ha0.le
  have hya : y ≤ v / 69000 := div_le_div_of_nonneg_left hv0 (by norm_num) ha
  have hZ : v * (Zf τ / a + 2) = y / 2 + y * t + 2 * v := by
    simp only [Zf, hy, ← ht]; field_simp
  have hy2 : y / 2 ≤ v := by
    have : y ≤ v := hya.trans (by linarith)
    linarith
  have hyt : y * t ≤ 0.14 * t ^ 2 + 25 / 14 * y ^ 2 := by nlinarith [sq_nonneg (y - 0.28 * t)]
  have hyy : 25 / 14 * y ^ 2 ≤ v ^ 2 / 10 ^ 9 := by
    have : y ^ 2 ≤ (v / 69000) ^ 2 := pow_le_pow_left₀ hy0 hya 2
    have e : (v / 69000) ^ 2 = v ^ 2 / 4761000000 := by ring
    rw [e] at this
    have hv2 := sq_nonneg v
    rw [le_div_iff₀ (by norm_num)]; nlinarith
  have hpt : 4 * π * hh * t ≤ 0.14 * t ^ 2 + 142 := by
    have h1 : 4 * π * hh * t ≤ 8.8872 * t := by nlinarith [pi_hh_le]
    nlinarith [sq_nonneg (t - 31.74)]
  have hpi : 0.78 * t ^ 2 ≤ π * t ^ 2 / 4 := by
    have := Real.pi_gt_d2
    nlinarith [sq_nonneg t]
  rw [hZ, hsq, hu2]
  linarith

/-- **Every `u`**: `‖saddleF‖ ≤ e^{3|u| + 142 + u²/10⁹} · e^{−τ²/2} / 2` (`a ≥ 69000`, `|ρ| ≤ 1`). -/
theorem norm_saddleF_le_gauss {a u ρ : ℝ} (ha : 69000 ≤ a) (hρ : |ρ| ≤ 1) (τ : ℝ) :
    ‖saddleF a u ρ τ‖ ≤ Real.exp (3 * |u| + 142 + u ^ 2 / 10 ^ 9) / 2 * Real.exp (-(1 / 2) * τ ^ 2) := by
  refine (norm_saddleF_le a u ρ τ).trans ?_
  have h := (re_E_le (u := u) (τ := τ) ha hρ).trans (expo_gauss (u := u) (τ := τ) ha)
  calc Real.exp (2 * π * I * zOf ρ τ ^ 2 + hU a u (zOf ρ τ)).re / 2
      ≤ Real.exp (3 * |u| + 142 + u ^ 2 / 10 ^ 9 + -(1 / 2) * τ ^ 2) / 2 :=
        div_le_div_of_nonneg_right (Real.exp_le_exp.2 h) (by norm_num)
    _ = _ := by rw [Real.exp_add]; ring

lemma measurable_saddleF (a u ρ : ℝ) : Measurable (saddleF a u ρ) := by
  unfold saddleF hU zOf η; fun_prop

lemma integrable_gauss_half (c : ℝ) : Integrable fun τ : ℝ => c * Real.exp (-(1 / 2) * τ ^ 2) :=
  (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).const_mul c

theorem integrable_saddleF {a u ρ : ℝ} (ha : 69000 ≤ a) (hρ : |ρ| ≤ 1) : Integrable (saddleF a u ρ) :=
  (integrable_gauss_half _).mono' (measurable_saddleF a u ρ).aestronglyMeasurable
    (Eventually.of_forall (norm_saddleF_le_gauss ha hρ))

lemma sqrt_two_pi_le : Real.sqrt (π / (1 / 2)) ≤ 3 := by
  rw [show (3 : ℝ) = Real.sqrt 9 by
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  apply Real.sqrt_le_sqrt
  rw [div_le_iff₀ (by norm_num)]; linarith [Real.pi_lt_d2]

/-- `‖∫ saddleF‖ ≤ (3/2) e^{3|u| + 142 + u²/10⁹}`. -/
theorem norm_int_saddleF_le {a u ρ : ℝ} (ha : 69000 ≤ a) (hρ : |ρ| ≤ 1) :
    ‖∫ τ : ℝ, saddleF a u ρ τ‖ ≤ 3 / 2 * Real.exp (3 * |u| + 142 + u ^ 2 / 10 ^ 9) := by
  calc ‖∫ τ : ℝ, saddleF a u ρ τ‖
      ≤ ∫ τ : ℝ, Real.exp (3 * |u| + 142 + u ^ 2 / 10 ^ 9) / 2 * Real.exp (-(1 / 2) * τ ^ 2) :=
        norm_integral_le_of_norm_le (integrable_gauss_half _) (Eventually.of_forall (norm_saddleF_le_gauss ha hρ))
    _ = Real.exp (3 * |u| + 142 + u ^ 2 / 10 ^ 9) / 2 * Real.sqrt (π / (1 / 2)) := by
        rw [integral_const_mul, integral_gaussian]
    _ ≤ Real.exp (3 * |u| + 142 + u ^ 2 / 10 ^ 9) / 2 * 3 :=
        mul_le_mul_of_nonneg_left sqrt_two_pi_le (by positivity)
    _ = _ := by ring

/-! ### `u ≤ −97`: the `tailG` term -/

lemma tailG_eq {u : ℝ} (hu : u ≤ -97) : tailG u = Real.exp ((-u + 5) * (-u + 4) - u) := by
  unfold tailG; rw [if_pos hu]

lemma tailG_le_ariasB' {a u : ℝ} (ha : 69000 ≤ a) : tailG u ≤ ariasB' a u := by
  unfold ariasB' ariasB
  have h1 : 0 ≤ 0.2 / (a - 0.865) * Real.exp (Real.log 9 * u) :=
    mul_nonneg (div_nonneg (by norm_num) (by linarith)) (Real.exp_pos _).le
  have h2 : 0 ≤ 0.029 / a * Real.exp (-Real.log 2 * u) :=
    mul_nonneg (div_nonneg (by norm_num) (by linarith)) (Real.exp_pos _).le
  have h3 : 0 ≤ 0.071 / a * Real.exp (-Real.log 2 * u) :=
    mul_nonneg (div_nonneg (by norm_num) (by linarith)) (Real.exp_pos _).le
  have h4 : (0 : ℝ) ≤ 1 / 10 ^ 12 := by norm_num
  linarith

/-- **`u ≤ −97`**: `‖Q_⌊a⌋(u)‖ ≤ tailG(u) ≤ 1/2 + ariasB'(a, u)` for `a ≥ 69000`. -/
theorem norm_Qr_neg {T' : ℝ} (hT : 0 < T') (ha : 69000 ≤ aOf T') {u : ℝ} (hu : u ≤ -97) :
    ‖Qr ⌊aOf T'⌋₊ T' u‖ ≤ 1 / 2 + ariasB' (aOf T') u := by
  rw [norm_Qr_saddle hT]
  have hρ := abs_rhoOf_floor_le (a := aOf T') (by linarith)
  refine (norm_int_saddleF_le ha hρ).trans ?_
  have hv : |u| = -u := abs_of_neg (by linarith)
  have hexp : 3 / 2 * Real.exp (3 * |u| + 142 + u ^ 2 / 10 ^ 9) ≤ tailG u := by
    rw [tailG_eq hu]
    refine (exp_mul_le (by norm_num)).trans (Real.exp_le_exp.2 ?_)
    rw [hv]
    nlinarith [sq_nonneg u]
  have := tailG_le_ariasB' (u := u) ha
  linarith

/-! ### `u ≥ 100`: first-order perturbation around `C₀int` -/

/-- The dominating function for `‖saddleF − C0F‖ · a`, `u ≥ 0`. -/
def Dpos (u τ : ℝ) : ℝ :=
  Real.exp (3 / 80 * u) * (Real.exp (7 / 4) / 2) *
      (3 / 2 * u * (Zf τ * Real.exp (-3 * τ ^ 2)) + 4 * π / 3 * (Zf τ ^ 3 * Real.exp (-3 * τ ^ 2))) +
    Real.exp (3 / 7 * u) * Real.exp (-(1 / 2) * τ ^ 2)

lemma norm_exp_sub_one_le' (h : ℂ) : ‖cexp h - 1‖ ≤ ‖h‖ * Real.exp ‖h‖ := by
  have := Complex.norm_exp_sub_sum_le_norm_mul_exp h 1
  simpa [Finset.sum_range_succ] using this

/-- **Inner region** `Z ≤ a/40`, `u ≥ 0`: `‖saddleF − C0F‖ ≤ e^{3u/80} e^{−3τ²+7/4}/2 · Hf/a`. -/
theorem norm_sub_C0F_le_inner {a u ρ τ : ℝ} (ha : 69000 ≤ a) (hu : 0 ≤ u) (hρ : |ρ| ≤ 1)
    (hZ : Zf τ ≤ a / 40) :
    ‖saddleF a u ρ τ - C0F ρ τ‖ ≤
      Real.exp (3 / 80 * u) * (Real.exp (-3 * τ ^ 2 + 7 / 4) / 2) * Hf u τ / a := by
  have ha0 : 0 < a := by linarith
  set z := zOf ρ τ with hzdef
  set Z := Zf τ with hZdef
  have hZ0 : 0 < Z := Zf_pos τ
  have hz : ‖z‖ ≤ Z := norm_zOf_le' hρ τ
  have hz2 : ‖z‖ ≤ a / 2 := by linarith
  have hzn := norm_nonneg z
  have hu0 : |u| = u := abs_of_nonneg hu
  have hh1 : ‖hU a u z‖ ≤ Hf u τ / a := by
    refine (norm_hU_le ha0 u hz2).trans ?_
    apply div_le_div_of_nonneg_right _ ha0.le
    simp only [Hf, ← hZdef]
    have : ‖z‖ ^ 3 ≤ Z ^ 3 := pow_le_pow_left₀ hzn hz 3
    nlinarith [Real.pi_pos, mul_le_mul_of_nonneg_left hz (abs_nonneg u)]
  have hh2 : ‖hU a u z‖ ≤ 3 / 80 * u + π / 30 * Z ^ 2 := by
    refine hh1.trans ?_
    simp only [Hf, ← hZdef, hu0]
    rw [div_le_iff₀ ha0]
    have e1 : 3 / 2 * u * Z ≤ 3 / 80 * u * a := by nlinarith
    have e2 : 4 * π / 3 * Z ^ 3 ≤ π / 30 * Z ^ 2 * a := by
      have : Z ^ 3 = Z ^ 2 * Z := by ring
      rw [this]
      have hZ2 := sq_nonneg Z
      nlinarith [Real.pi_pos, mul_le_mul_of_nonneg_left hZ (mul_nonneg Real.pi_pos.le hZ2)]
    linarith
  have hexp : ‖cexp (hU a u z) - 1‖ ≤ Hf u τ / a * Real.exp (3 / 80 * u + π / 30 * Z ^ 2) :=
    (norm_exp_sub_one_le' _).trans (mul_le_mul hh1 (Real.exp_le_exp.2 hh2) (Real.exp_pos _).le
      (le_trans (norm_nonneg _) hh1))
  have hC := norm_C0F_le' hρ τ
  have hE := expo_inner τ
  rw [← hZdef] at hE
  have hE' : -2 * π * τ ^ 2 + 2 * π * hh * |τ| + π / 30 * Z ^ 2 ≤ -3 * τ ^ 2 + 7 / 4 := by
    have : 0 ≤ Z / 400 := by positivity
    linarith
  have hHf : 0 ≤ Hf u τ := by simp only [Hf]; have := Real.pi_pos; positivity
  have hsub : saddleF a u ρ τ - C0F ρ τ = C0F ρ τ * (cexp (hU a u z) - 1) := by
    rw [saddleF_eq]; ring
  rw [hsub, norm_mul]
  calc ‖C0F ρ τ‖ * ‖cexp (hU a u z) - 1‖
      ≤ Real.exp (-2 * π * τ ^ 2 + 2 * π * hh * |τ|) / 2 *
          (Hf u τ / a * Real.exp (3 / 80 * u + π / 30 * Z ^ 2)) :=
        mul_le_mul hC hexp (norm_nonneg _) (by positivity)
    _ = Real.exp (3 / 80 * u) * (Real.exp (-2 * π * τ ^ 2 + 2 * π * hh * |τ| + π / 30 * Z ^ 2) / 2) *
          Hf u τ / a := by
        rw [Real.exp_add (3 / 80 * u), Real.exp_add (-2 * π * τ ^ 2 + 2 * π * hh * |τ|)]; ring
    _ ≤ _ := by
        apply div_le_div_of_nonneg_right _ ha0.le
        apply mul_le_mul_of_nonneg_right _ hHf
        apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
        exact div_le_div_of_nonneg_right (Real.exp_le_exp.2 hE') (by norm_num)

/-- **Far region** `Z > a/40`, `u ≥ 0`: `‖saddleF − C0F‖ · a ≤ e^{3u/7} e^{−τ²/2}`. -/
theorem norm_sub_C0F_le_far {a u ρ τ : ℝ} (ha : 69000 ≤ a) (hu : 0 ≤ u) (hρ : |ρ| ≤ 1)
    (hZ : a / 40 < Zf τ) :
    ‖saddleF a u ρ τ - C0F ρ τ‖ * a ≤ Real.exp (3 / 7 * u) * Real.exp (-(1 / 2) * τ ^ 2) := by
  have ha0 : 0 < a := by linarith
  have ht : 1724 ≤ |τ| := by simp only [Zf] at hZ; linarith
  have hsq : τ ^ 2 = |τ| ^ 2 := (sq_abs τ).symm
  set B := -(π * τ ^ 2 / 4) + 4 * π * hh * |τ| with hB
  have hS : ‖saddleF a u ρ τ‖ ≤ Real.exp (3 / 7 * u + B) / 2 := by
    refine (norm_saddleF_le a u ρ τ).trans (div_le_div_of_nonneg_right (Real.exp_le_exp.2 ?_) (by norm_num))
    have := re_E_le_pos (τ := τ) ha hρ hu
    rw [hB]; linarith
  have hC : ‖C0F ρ τ‖ ≤ Real.exp (3 / 7 * u + B) / 2 := by
    refine (norm_C0F_le' hρ τ).trans (div_le_div_of_nonneg_right (Real.exp_le_exp.2 ?_) (by norm_num))
    have h1 : 0 ≤ π * τ ^ 2 := by positivity
    have h2 : 0 ≤ π * hh * |τ| := by have := hh_pos; positivity
    rw [hB]; nlinarith
  have hsum : ‖saddleF a u ρ τ - C0F ρ τ‖ ≤ Real.exp (3 / 7 * u + B) := by
    have := norm_sub_le (saddleF a u ρ τ) (C0F ρ τ); linarith
  have ha40 : a ≤ 40 * Real.exp (Zf τ) := by linarith [le_exp_self' (Zf τ)]
  have hfar : B + 2 * (1 / 2 + |τ|) + 800 ≤ -(1 / 2) * |τ| ^ 2 := by
    apply far_ineq1 ht; rw [hB, hsq]; linarith
  calc ‖saddleF a u ρ τ - C0F ρ τ‖ * a ≤ Real.exp (3 / 7 * u + B) * (40 * Real.exp (Zf τ)) :=
        mul_le_mul hsum ha40 ha0.le (Real.exp_pos _).le
    _ = 40 * Real.exp (3 / 7 * u + B + Zf τ) := by rw [Real.exp_add (3 / 7 * u + B)]; ring
    _ ≤ Real.exp (3 / 7 * u + B + Zf τ + 40) := exp_mul_le (by norm_num)
    _ ≤ Real.exp (3 / 7 * u + -(1 / 2) * τ ^ 2) := by
        apply Real.exp_le_exp.2; rw [hsq]; simp only [Zf]; linarith
    _ = _ := Real.exp_add _ _

/-- **The pointwise bound**, `u ≥ 0`, every `τ`: `‖saddleF − C0F‖ ≤ Dpos(u, τ)/a`. -/
theorem norm_sub_C0F_le {a u ρ : ℝ} (ha : 69000 ≤ a) (hu : 0 ≤ u) (hρ : |ρ| ≤ 1) (τ : ℝ) :
    ‖saddleF a u ρ τ - C0F ρ τ‖ ≤ Dpos u τ / a := by
  have ha0 : 0 < a := by linarith
  have hZ0 := Zf_pos τ
  have hP1 : 0 ≤ Real.exp (3 / 80 * u) * (Real.exp (7 / 4) / 2) *
      (3 / 2 * u * (Zf τ * Real.exp (-3 * τ ^ 2)) + 4 * π / 3 * (Zf τ ^ 3 * Real.exp (-3 * τ ^ 2))) := by
    have := Real.pi_pos; positivity
  have hP2 : 0 ≤ Real.exp (3 / 7 * u) * Real.exp (-(1 / 2) * τ ^ 2) := by positivity
  have hD : Real.exp (3 / 80 * u) * (Real.exp (-3 * τ ^ 2 + 7 / 4) / 2) * Hf u τ =
      Real.exp (3 / 80 * u) * (Real.exp (7 / 4) / 2) *
        (3 / 2 * u * (Zf τ * Real.exp (-3 * τ ^ 2)) + 4 * π / 3 * (Zf τ ^ 3 * Real.exp (-3 * τ ^ 2))) := by
    simp only [Hf, abs_of_nonneg hu]
    rw [show -3 * τ ^ 2 + 7 / 4 = 7 / 4 + -3 * τ ^ 2 by ring, Real.exp_add]; ring
  unfold Dpos
  rcases le_or_gt (Zf τ) (a / 40) with hZ | hZ
  · refine (norm_sub_C0F_le_inner ha hu hρ hZ).trans ?_
    rw [hD]; exact div_le_div_of_nonneg_right (by linarith) ha0.le
  · have := norm_sub_C0F_le_far ha hu hρ hZ
    rw [le_div_iff₀ ha0]; linarith

lemma integrable_Dpos (u : ℝ) : Integrable (Dpos u) := by
  have h3 : (0 : ℝ) < 3 := by norm_num
  have e : Dpos u = fun τ => Real.exp (3 / 80 * u) * (Real.exp (7 / 4) / 2) *
      (3 / 2 * u * (Zf τ ^ 1 * Real.exp (-3 * τ ^ 2)) + 4 * π / 3 * (Zf τ ^ 3 * Real.exp (-3 * τ ^ 2))) +
      Real.exp (3 / 7 * u) * Real.exp (-(1 / 2) * τ ^ 2) := by
    funext τ; simp only [Dpos, pow_one]
  rw [e]
  exact ((((integrable_Zpow 1 h3).const_mul _).add ((integrable_Zpow 3 h3).const_mul _)).const_mul _).add
    (integrable_gauss_half _)

/-- `∫ Dpos` in closed form through `ν₁, ν₃`. -/
theorem integral_Dpos (u : ℝ) : ∫ τ : ℝ, Dpos u τ = Real.exp (3 / 80 * u) * (Real.exp (7 / 4) / 2) *
    (3 / 2 * u * ν 1 + 4 * π / 3 * ν 3) + Real.exp (3 / 7 * u) * Real.sqrt (π / (1 / 2)) := by
  have h3 : (0 : ℝ) < 3 := by norm_num
  have e : Dpos u = fun τ => Real.exp (3 / 80 * u) * (Real.exp (7 / 4) / 2) *
      (3 / 2 * u * (Zf τ ^ 1 * Real.exp (-3 * τ ^ 2)) + 4 * π / 3 * (Zf τ ^ 3 * Real.exp (-3 * τ ^ 2))) +
      Real.exp (3 / 7 * u) * Real.exp (-(1 / 2) * τ ^ 2) := by
    funext τ; simp only [Dpos, pow_one]
  rw [e, integral_add, integral_const_mul, integral_add, integral_const_mul, integral_const_mul,
    integral_const_mul, integral_gaussian]
  · rfl
  all_goals first
    | exact (integrable_Zpow _ h3).const_mul _
    | exact ((((integrable_Zpow 1 h3).const_mul _).add ((integrable_Zpow 3 h3).const_mul _)).const_mul _)
    | exact integrable_gauss_half _
    | exact ((integrable_Zpow 1 h3).const_mul _).add ((integrable_Zpow 3 h3).const_mul _)
    | exact integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)

/-- `∫ Dpos ≤ 0.2 · 9^u` for `u ≥ 100`. -/
theorem integral_Dpos_le {u : ℝ} (hu : 100 ≤ u) :
    ∫ τ : ℝ, Dpos u τ ≤ 0.2 * Real.exp (Real.log 9 * u) := by
  rw [integral_Dpos]
  have hu0 : 0 ≤ u := by linarith
  have h1 := ν1_le
  have h3 := ν3_le
  have hν1 := ν_nonneg 1
  have hν3 := ν_nonneg 3
  have he := exp74_le
  have hs := sqrt_two_pi_le
  have hpi := Real.pi_lt_d4
  have hEu : u ≤ Real.exp u := le_exp_self' u
  have hE1 : 1 ≤ Real.exp u := Real.one_le_exp hu0
  -- the bracket
  have hbr : Real.exp (7 / 4) / 2 * (3 / 2 * u * ν 1 + 4 * π / 3 * ν 3) ≤ 13 * Real.exp u := by
    have hb1 : 3 / 2 * u * ν 1 ≤ 3 / 2 * u * 0.8451 := by nlinarith
    have hb3 : 4 * π / 3 * ν 3 ≤ 4 * 3.1416 / 3 * 0.745 := by
      have : 4 * π / 3 ≤ 4 * 3.1416 / 3 := by linarith
      exact mul_le_mul this h3 hν3 (by norm_num)
    have hb0 : 0 ≤ 3 / 2 * u * ν 1 + 4 * π / 3 * ν 3 := by have := Real.pi_pos; positivity
    have hexp0 := (Real.exp_pos (7 / 4)).le
    calc Real.exp (7 / 4) / 2 * (3 / 2 * u * ν 1 + 4 * π / 3 * ν 3)
        ≤ 5.755 / 2 * (3 / 2 * u * 0.8451 + 4 * 3.1416 / 3 * 0.745) := by
          apply mul_le_mul (by linarith) (by linarith) hb0 (by norm_num)
      _ ≤ 13 * Real.exp u := by nlinarith
  have hA : Real.exp (3 / 80 * u) * (Real.exp (7 / 4) / 2) * (3 / 2 * u * ν 1 + 4 * π / 3 * ν 3) ≤
      13 * Real.exp (83 / 80 * u) := by
    have e : Real.exp (83 / 80 * u) = Real.exp (3 / 80 * u) * Real.exp u := by
      rw [← Real.exp_add]; congr 1; ring
    rw [e]
    nlinarith [mul_le_mul_of_nonneg_left hbr (Real.exp_pos (3 / 80 * u)).le]
  have hB : Real.exp (3 / 7 * u) * Real.sqrt (π / (1 / 2)) ≤ 3 * Real.exp (83 / 80 * u) := by
    have : Real.exp (3 / 7 * u) ≤ Real.exp (83 / 80 * u) := Real.exp_le_exp.2 (by nlinarith)
    calc Real.exp (3 / 7 * u) * Real.sqrt (π / (1 / 2)) ≤ Real.exp (83 / 80 * u) * 3 :=
          mul_le_mul this hs (Real.sqrt_nonneg _) (Real.exp_pos _).le
      _ = _ := by ring
  -- 9^u ≥ 80 e^{83u/80}
  have hl := Real.log_two_gt_d9
  have h98 : Real.log 8 ≤ Real.log 9 := Real.log_le_log (by norm_num) (by norm_num)
  have h8 : Real.log 8 = 3 * Real.log 2 := by
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; norm_num
  have hy : 2.079 * u ≤ Real.log 9 * u := by nlinarith
  have h9 : 80 * Real.exp (83 / 80 * u) ≤ Real.exp (Real.log 9 * u) := by
    have hg : 80 ≤ Real.exp (2.079 * u - 83 / 80 * u) := by
      have := Real.add_one_le_exp (2.079 * u - 83 / 80 * u); linarith
    calc 80 * Real.exp (83 / 80 * u) ≤ Real.exp (2.079 * u - 83 / 80 * u) * Real.exp (83 / 80 * u) :=
          mul_le_mul_of_nonneg_right hg (Real.exp_pos _).le
      _ = Real.exp (2.079 * u) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ _ := Real.exp_le_exp.2 hy
  linarith

/-- **`u ≥ 100`**: `‖Q_⌊a⌋(u)‖ ≤ 1/2 + 0.2·9^u/a ≤ 1/2 + ariasB'(a, u)` for `a ≥ 69000`. -/
theorem norm_Qr_pos {T' : ℝ} (hT : 0 < T') (ha : 69000 ≤ aOf T') {u : ℝ} (hu : 100 ≤ u) :
    ‖Qr ⌊aOf T'⌋₊ T' u‖ ≤ 1 / 2 + ariasB' (aOf T') u := by
  set a := aOf T' with hadef
  set ρ := rhoOf ⌊a⌋₊ a with hρdef
  have ha0 : 0 < a := by linarith
  have hu0 : 0 ≤ u := by linarith
  have hρ : |ρ| ≤ 1 := abs_rhoOf_floor_le (a := a) (by linarith)
  have hρI : ρ ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [neg_abs_le ρ], by linarith [le_abs_self ρ]⟩
  have hC : Integrable (C0F ρ) := by
    have := C1.integrable_G 0 ρ
    have e : C1.G 0 ρ = C0F ρ := by funext τ; simp [C1.G]
    rwa [e] at this
  have hS := integrable_saddleF (u := u) ha hρ
  have hdiff : Qr ⌊a⌋₊ T' u - C0int ρ = cexp (π / 8 * I) * ∫ τ : ℝ, (saddleF a u ρ τ - C0F ρ τ) := by
    rw [Qr_saddle hT, ← hadef, ← hρdef, integral_sub hS hC]
    unfold C0int; ring
  have hbound : ‖Qr ⌊a⌋₊ T' u - C0int ρ‖ ≤ (∫ τ : ℝ, Dpos u τ) / a := by
    rw [hdiff, norm_mul, norm_phase8, one_mul]
    calc ‖∫ τ : ℝ, (saddleF a u ρ τ - C0F ρ τ)‖ ≤ ∫ τ : ℝ, Dpos u τ / a :=
          norm_integral_le_of_norm_le ((integrable_Dpos u).div_const _)
            (Eventually.of_forall (norm_sub_C0F_le ha hu0 hρ))
      _ = _ := integral_div _ _
  have hK : (∫ τ : ℝ, Dpos u τ) / a ≤ 0.2 * Real.exp (Real.log 9 * u) / a :=
    div_le_div_of_nonneg_right (integral_Dpos_le hu) ha0.le
  have hB := ariasB'_ge ha u
  have hB' : 0.2 * Real.exp (Real.log 9 * u) / a ≤
      (0.2 * Real.exp (Real.log 9 * u) + 0.1 * Real.exp (-Real.log 2 * u)) / a :=
    div_le_div_of_nonneg_right (by have := Real.exp_pos (-Real.log 2 * u); linarith) ha0.le
  have h0 := norm_C0int_le hρI
  have e : Qr ⌊a⌋₊ T' u = C0int ρ + (Qr ⌊a⌋₊ T' u - C0int ρ) := by ring
  rw [e]
  exact (norm_add_le _ _).trans (by linarith)

/-! ### Assembly: `AriasNorm` -/

section Chain

open DeBruijnNewman DbnConverse.HeatFlow.Normalizer DbnConverse.HeatFlow.Perturb DbnConverse.HeatFlow.Assembly
  DbnConverse.HeatFlow.PointBounds DbnConverse.HeatFlow.Certificate

/-- `AriasNorm` restricted to `|u| > 100`. -/
def AriasNormLarge : Prop :=
  ∀ T' : ℝ, 0 < T' → 69000 ≤ aOf T' → ∀ u : ℝ, 100 < |u| → ‖Qr ⌊aOf T'⌋₊ T' u‖ ≤ 1 / 2 + ariasB' (aOf T') u

/-- **D4d-9 R6: `AriasNormLarge` holds** (no hypotheses). -/
theorem ariasNormLarge : AriasNormLarge := fun _ hT ha u hu => by
  rcases le_or_gt 0 u with h | h
  · rw [abs_of_nonneg h] at hu; exact norm_Qr_pos hT ha hu.le
  · rw [abs_of_neg h] at hu; exact norm_Qr_neg hT ha (by linarith)

/-- **D4d-9: `AriasNorm` holds** (no hypotheses): R5's `ariasNormSmall` on `|u| ≤ 100`, R6 beyond. -/
theorem ariasNorm : AriasNorm := fun T' hT ha u => by
  rcases le_or_gt |u| 100 with h | h
  · exact ariasNormSmall T' hT ha u h
  · exact ariasNormLarge T' hT ha u h

/-- **`ApproxDisk X` from the Riemann–Siegel formula and its residue expansion alone**
(R0 `approxDisk_of_ariasNorm` with `AriasNorm` discharged). -/
theorem approxDisk_of_rs (hRS : RSFormula) (hRes : RSResidues) : ApproxDisk X :=
  approxDisk_of_ariasNorm hRS hRes ariasNorm

/-- D4c-5c's `Λ ≤ 0.13963` with `ApproxDisk X` replaced by `RSFormula` and `RSResidues`. -/
theorem deBruijnNewmanConstant_le_heatFlow_of_rs {b : ℝ} (hb1 : 1 / 2 ≤ b) (hb2 : b ≤ 7 / 8)
    (hb : DbnConverse.ZetaZeroFreeRight b) (hhead : LogDeriv.HeadLemma X)
    (hRS : RSFormula) (hRes : RSResidues)
    (hs : Rows.RowScalarsAll) (hk : ∀ i < 24, LogDeriv.TopSimpleAttain i) :
    deBruijnNewmanConstant ≤ ((13963 / 100000 : ℝ) : EReal) :=
  deBruijnNewmanConstant_le_heatFlow_of_ariasNorm hb1 hb2 hb hhead hRS hRes ariasNorm hs hk

end Chain

end DbnConverse.HeatFlow.NormLarge
