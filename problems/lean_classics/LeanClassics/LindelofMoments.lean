import LeanClassics.ConvexityLeft
import Zeta23.FromPNTPlus.ResidueCalcOnRectangles

/-!
# The Lindelöf hypothesis is equivalent to the moment bounds `∫₀ᵀ |ζ(1/2 + it)|^{2k} dt ≪ T^{1+ε}`

`lindelof_iff_moments`: the Lindelöf hypothesis `|ζ(1/2 + it)| ≪_ε |t|^ε` (for `|t| ≥ 3`) holds if
and only if for every integer `k ≥ 1` and every `ε > 0` there is `C` with
`∫₀ᵀ |ζ(1/2 + it)|^{2k} dt ≤ C T^{1+ε}` for all `T ≥ 1`.

`zeta_half_bound_of_moment`: one moment is enough for a pointwise exponent: if
`∫₀ᵀ |ζ(1/2 + it)|^{2k} dt ≪_ε T^{1+ε}` for one `k ≥ 1`, then `|ζ(1/2 + it)| ≪_ε |t|^{1/(2k) + ε}`,
i.e. `μ(1/2) ≤ 1/(2k)`.

Proof. The forward direction integrates the pointwise bound. For the converse, fix
`s₀ = 1/2 + δ + it₀` with `0 < δ ≤ 1/2` and `t₀ ≥ 8`. Cauchy's formula on the rectangle
`[1/2, 2] × [t₀/2, 3t₀/2]` (zeta23/PNT+'s `ResidueTheoremOnRectangleWithSimplePole'`), applied to
`G(s) = ζ(s)^n e^{(s − s₀)²}`, `n = 2k`, gives `ζ(s₀)^n = (1/2πi) ∮ G(s)/(s − s₀) ds`. On the left side
`|G(s)/(s − s₀)| ≤ (2/δ)|ζ(1/2 + it)|^n`, whose integral is at most `(2/δ) C (2t₀)^{1+ε}` by the
hypothesis; on the right side `|ζ(2 + it)| ≤ ζ(2)`; on the horizontal sides the Gaussian factor
`e^{−t₀²/4}` beats `|ζ|^n ≪ t₀^n` (`RHLindelof.norm_zeta_le_lin`). So `|ζ(1/2 + δ + it)| ≪ t^{(1+ε)/n}`.
Lindelöf's convexity theorem (`Convexity.convexity_of_F_lines`) between `σ = 0`, where
`|ζ(it)| ≪ |t|^{1/2} log|t|` (`Lindelof.F_line_bounds`), and `σ = 1/2 + δ` then gives the exponent
`(δ + (1+ε)/n)/(1 + 2δ) + ε ≤ δ + (1+ε)/n + ε` at `σ = 1/2`.
-/

open Complex Real Set Filter Topology
open scoped Interval

noncomputable section

namespace LeanClassics.LindelofMoments

/-! ### Cauchy's formula on a rectangle -/

/-- **Cauchy's integral formula on a rectangle**, from the residue theorem with a simple pole. -/
lemma cauchy_rect {G : ℂ → ℂ} {z w p : ℂ} (hzw : z.re ≤ w.re) (hzw' : z.im ≤ w.im)
    (hp : Rectangle z w ∈ 𝓝 p) (hG : DifferentiableOn ℂ G (Rectangle z w)) :
    RectangleIntegral' (fun s => G s / (s - p)) z w = G p := by
  apply ResidueTheoremOnRectangleWithSimplePole' hzw hzw' hp
  · intro s hs
    have hsp : s - p ≠ 0 := sub_ne_zero.mpr hs.2
    exact ((hG s hs.1).mono sdiff_subset).div
      (differentiableWithinAt_id.sub (differentiableWithinAt_const _)) hsp
  · have hd : HasDerivAt G (deriv G p) p := (hG.differentiableAt hp).hasDerivAt
    have ht := hasDerivAt_iff_tendsto_slope.mp hd
    refine (ht.isBigO_one ℂ).congr_left fun s => ?_
    simp only [Pi.sub_apply]
    rw [slope_def_field, sub_div]

/-! ### Pointwise bounds on the sides -/

lemma norm_gauss (x y a b : ℝ) :
    ‖cexp (((x : ℂ) + y * I - ((a : ℂ) + b * I)) ^ 2)‖ = Real.exp ((x - a) ^ 2 - (y - b) ^ 2) := by
  rw [Complex.norm_exp]
  congr 1
  simp [sq]

lemma norm_f (n : ℕ) (x y a b : ℝ) :
    ‖riemannZeta ((x : ℂ) + y * I) ^ n * cexp (((x : ℂ) + y * I - ((a : ℂ) + b * I)) ^ 2)
        / ((x : ℂ) + y * I - ((a : ℂ) + b * I))‖
      = ‖riemannZeta ((x : ℂ) + y * I)‖ ^ n * Real.exp ((x - a) ^ 2 - (y - b) ^ 2)
        / ‖(x : ℂ) + y * I - ((a : ℂ) + b * I)‖ := by
  rw [norm_div, norm_mul, norm_pow, norm_gauss]

lemma re_le_norm (x y a b : ℝ) : |x - a| ≤ ‖(x : ℂ) + y * I - ((a : ℂ) + b * I)‖ := by
  have := Complex.abs_re_le_norm ((x : ℂ) + y * I - ((a : ℂ) + b * I))
  simpa using this

lemma im_le_norm (x y a b : ℝ) : |y - b| ≤ ‖(x : ℂ) + y * I - ((a : ℂ) + b * I)‖ := by
  have := Complex.abs_im_le_norm ((x : ℂ) + y * I - ((a : ℂ) + b * I))
  simpa using this

/-- `(a t)^n e^{−t²/4} ≤ (4a)^n n!` for `t ≥ 1`. -/
lemma pow_mul_exp_le {a t : ℝ} (n : ℕ) (ha : 0 ≤ a) (ht : 1 ≤ t) :
    (a * t) ^ n * Real.exp (-(t ^ 2 / 4)) ≤ (4 * a) ^ n * n.factorial := by
  have h := Real.pow_div_factorial_le_exp (x := t ^ 2 / 4) (by positivity) n
  have hf : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
  rw [div_le_iff₀ hf] at h
  have hpos : 0 < Real.exp (t ^ 2 / 4) := Real.exp_pos _
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ hpos]
  have ht0 : 0 ≤ t := by linarith
  calc (a * t) ^ n = a ^ n * t ^ n := mul_pow _ _ _
    _ ≤ a ^ n * (t ^ 2) ^ n := by gcongr; nlinarith
    _ = (4 * a) ^ n * (t ^ 2 / 4) ^ n := by rw [mul_pow, div_pow]; field_simp
    _ ≤ (4 * a) ^ n * (Real.exp (t ^ 2 / 4) * n.factorial) := by gcongr
    _ = _ := by ring

lemma continuous_zeta_half : Continuous fun y : ℝ => riemannZeta (((1 / 2 : ℝ) : ℂ) + y * I) := by
  rw [continuous_iff_continuousAt]
  intro y
  have hne : (((1 / 2 : ℝ) : ℂ) + y * I) ≠ 1 := by
    intro h
    have := congrArg Complex.re h
    norm_num at this
  exact ContinuousAt.comp (g := riemannZeta) (differentiableAt_riemannZeta hne).continuousAt
    (by fun_prop : ContinuousAt (fun y : ℝ => ((1 / 2 : ℝ) : ℂ) + y * I) y)

/-! ### From a moment bound on `Re s = 1/2` to a pointwise bound on `Re s = 1/2 + δ` -/

/-- **A bound `∫₀ᵀ |ζ(1/2 + it)|^n dt ≤ C T^{1+e}` gives `|ζ(1/2 + δ + it)|^n ≪ t^{1+e}` for
`t ≥ 8`**, for each `0 < δ ≤ 1/2`. -/
theorem line_bound_of_moment {n : ℕ} {δ e C : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 2) (he : 0 ≤ e)
    (hmom : ∀ T : ℝ, 1 ≤ T →
      ∫ t in (0 : ℝ)..T, ‖riemannZeta (1 / 2 + t * I)‖ ^ n ≤ C * T ^ (1 + e)) :
    ∃ C' : ℝ, ∀ t₀ : ℝ, 8 ≤ t₀ →
      ‖riemannZeta (((1 / 2 + δ : ℝ) : ℂ) + t₀ * I)‖ ^ n ≤ C' * t₀ ^ (1 + e) := by
  obtain ⟨K, hK1, hK⟩ := RHLindelof.norm_zeta_le_lin
  set Z2 : ℝ := ∑' m : ℕ, 1 / ((m : ℝ) + 1) ^ (2 : ℝ) with hZ2
  have hZ0 : 0 ≤ Z2 := tsum_nonneg fun m => by positivity
  set CH : ℝ := Real.exp (9 / 4) * ((4 * (K * (3 / 2))) ^ n * n.factorial) with hCH
  set CV : ℝ := Z2 ^ n * Real.exp (9 / 4) with hCV
  refine ⟨3 * CH + CV + 3 / δ * |C| * 2 ^ (1 + e), fun t₀ ht₀ => ?_⟩
  set σ₀ : ℝ := 1 / 2 + δ with hσ₀
  set s₀ : ℂ := (σ₀ : ℂ) + t₀ * I with hs₀
  set G : ℂ → ℂ := fun s => riemannZeta s ^ n * cexp ((s - s₀) ^ 2) with hG
  set f : ℂ → ℂ := fun s => G s / (s - s₀) with hf
  set z : ℂ := ⟨1 / 2, t₀ / 2⟩ with hz
  set w : ℂ := ⟨2, 3 * t₀ / 2⟩ with hw
  have ht0 : 0 < t₀ := by linarith
  -- Cauchy's formula
  have hGd : DifferentiableOn ℂ G (Rectangle z w) := by
    intro s hs
    have him : t₀ / 2 ≤ s.im := by
      have := hs.2
      rw [Set.uIcc_of_le (show z.im ≤ w.im by simp [hz, hw]; linarith)] at this
      exact this.1
    have hne : s ≠ 1 := by
      intro h; rw [h] at him; simp at him; linarith
    exact (((differentiableAt_riemannZeta hne).pow n).mul (by fun_prop)).differentiableWithinAt
  have hp : Rectangle z w ∈ 𝓝 s₀ := by
    rw [rectangle_mem_nhds_iff, Set.uIoo_of_le (show z.re ≤ w.re by simp [hz, hw]; norm_num),
      Set.uIoo_of_le (show z.im ≤ w.im by simp [hz, hw]; linarith)]
    refine ⟨?_, ?_⟩ <;> simp [hs₀, hz, hw, hσ₀] <;> constructor <;> linarith
  have hC := cauchy_rect (show z.re ≤ w.re by simp [hz, hw]; norm_num)
    (show z.im ≤ w.im by simp [hz, hw]; linarith) hp hGd
  have hGs : G s₀ = riemannZeta s₀ ^ n := by simp [hG]
  rw [hGs] at hC
  have hnorm : ‖riemannZeta s₀‖ ^ n ≤ ‖RectangleIntegral f z w‖ := by
    rw [← norm_pow, ← hC, RectangleIntegral', norm_smul]
    have h2pi : ‖(1 : ℂ) / (2 * ↑π * I)‖ ≤ 1 := by
      rw [norm_div, norm_one, norm_mul, norm_mul, norm_I, mul_one]
      simp only [Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos Real.pi_pos]
      rw [div_le_one (by positivity)]
      nlinarith [Real.pi_gt_three]
    calc ‖(1 : ℂ) / (2 * ↑π * I)‖ * ‖RectangleIntegral f z w‖
        ≤ 1 * ‖RectangleIntegral f z w‖ := by gcongr
      _ = _ := one_mul _
  -- the sides
  have hfx : ∀ x y : ℝ, f (x + y * I) =
      riemannZeta ((x : ℂ) + y * I) ^ n * cexp (((x : ℂ) + y * I - ((σ₀ : ℂ) + t₀ * I)) ^ 2)
        / ((x : ℂ) + y * I - ((σ₀ : ℂ) + t₀ * I)) := fun x y => rfl
  have hσx : ∀ x : ℝ, x ∈ Set.uIcc (1 / 2 : ℝ) 2 → (x - σ₀) ^ 2 ≤ 9 / 4 := by
    intro x hx
    rw [Set.uIcc_of_le (by norm_num)] at hx
    nlinarith [hx.1, hx.2]
  have hhor : ∀ y : ℝ, |y - t₀| = t₀ / 2 → 4 ≤ y → y ≤ 3 * t₀ / 2 →
      ∀ x ∈ Ι (1 / 2 : ℝ) 2, ‖f (x + y * I)‖ ≤ CH := by
    intro y hy hy4 hy3 x hx
    have hx' : x ∈ Set.uIcc (1 / 2 : ℝ) 2 := Set.uIoc_subset_uIcc hx
    have hx1 : 1 / 2 ≤ x := by
      rw [Set.uIcc_of_le (by norm_num)] at hx'; exact hx'.1
    rw [hfx, norm_f]
    have hD : 1 ≤ ‖(x : ℂ) + y * I - ((σ₀ : ℂ) + t₀ * I)‖ :=
      le_trans (by linarith) (hy ▸ im_le_norm x y σ₀ t₀)
    have hA : 0 ≤ ‖riemannZeta ((x : ℂ) + y * I)‖ ^ n * Real.exp ((x - σ₀) ^ 2 - (y - t₀) ^ 2) := by
      positivity
    refine (div_le_self hA hD).trans ?_
    have hζ : ‖riemannZeta ((x : ℂ) + y * I)‖ ≤ K * (3 / 2) * t₀ := by
      have := hK ((x : ℂ) + y * I) (by simpa using hx1) (by simp; rw [abs_of_pos (by linarith)]; exact hy4)
      simp at this
      rw [abs_of_pos (by linarith)] at this
      nlinarith
    have hexp : Real.exp ((x - σ₀) ^ 2 - (y - t₀) ^ 2) ≤ Real.exp (9 / 4) * Real.exp (-(t₀ ^ 2 / 4)) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have h1 := hσx x hx'
      have h2 : (y - t₀) ^ 2 = (t₀ / 2) ^ 2 := by rw [← sq_abs, hy]
      nlinarith
    calc ‖riemannZeta ((x : ℂ) + y * I)‖ ^ n * Real.exp ((x - σ₀) ^ 2 - (y - t₀) ^ 2)
        ≤ (K * (3 / 2) * t₀) ^ n * (Real.exp (9 / 4) * Real.exp (-(t₀ ^ 2 / 4))) := by
          gcongr
      _ = Real.exp (9 / 4) * ((K * (3 / 2) * t₀) ^ n * Real.exp (-(t₀ ^ 2 / 4))) := by ring
      _ ≤ CH := by
          have := pow_mul_exp_le (a := K * (3 / 2)) (t := t₀) n (by positivity) (by linarith)
          rw [hCH]
          exact mul_le_mul_of_nonneg_left this (Real.exp_pos _).le
  have hright : ∀ y ∈ Ι (t₀ / 2) (3 * t₀ / 2), ‖f ((2 : ℝ) + y * I)‖ ≤ CV := by
    intro y _
    rw [hfx, norm_f]
    have hD : 1 ≤ ‖((2 : ℝ) : ℂ) + y * I - ((σ₀ : ℂ) + t₀ * I)‖ :=
      le_trans (by rw [abs_of_pos (by rw [hσ₀]; linarith)]; rw [hσ₀]; linarith) (re_le_norm 2 y σ₀ t₀)
    have hA : 0 ≤ ‖riemannZeta (((2 : ℝ) : ℂ) + y * I)‖ ^ n *
        Real.exp ((2 - σ₀) ^ 2 - (y - t₀) ^ 2) := by positivity
    refine (div_le_self hA hD).trans ?_
    have hζ : ‖riemannZeta (((2 : ℝ) : ℂ) + y * I)‖ ≤ Z2 :=
      RHLindelof.norm_zeta_le_of_re one_lt_two (by simp)
    have hexp : Real.exp ((2 - σ₀) ^ 2 - (y - t₀) ^ 2) ≤ Real.exp (9 / 4) := by
      apply Real.exp_le_exp.mpr
      have := hσx 2 (by rw [Set.uIcc_of_le (by norm_num)]; constructor <;> norm_num)
      nlinarith [sq_nonneg (y - t₀)]
    calc ‖riemannZeta (((2 : ℝ) : ℂ) + y * I)‖ ^ n * Real.exp ((2 - σ₀) ^ 2 - (y - t₀) ^ 2)
        ≤ Z2 ^ n * Real.exp (9 / 4) := by gcongr
      _ = CV := rfl
  have hleft : ∀ y : ℝ, ‖f ((1 / 2 : ℝ) + y * I)‖ ≤
      3 / δ * ‖riemannZeta (((1 / 2 : ℝ) : ℂ) + y * I)‖ ^ n := by
    intro y
    rw [hfx, norm_f]
    have hD : δ ≤ ‖((1 / 2 : ℝ) : ℂ) + y * I - ((σ₀ : ℂ) + t₀ * I)‖ :=
      le_trans (by rw [hσ₀, show (1 / 2 : ℝ) - (1 / 2 + δ) = -δ by ring, abs_neg,
        abs_of_pos hδ0]) (re_le_norm _ y σ₀ t₀)
    have hexp : Real.exp ((1 / 2 - σ₀) ^ 2 - (y - t₀) ^ 2) ≤ 3 := by
      refine le_trans (Real.exp_le_exp.mpr (show (1 / 2 - σ₀) ^ 2 - (y - t₀) ^ 2 ≤ 1 by
        rw [hσ₀]; nlinarith [sq_nonneg (y - t₀)])) ?_
      have := Real.exp_one_lt_d9; norm_num at this; linarith
    have hA : 0 ≤ ‖riemannZeta (((1 / 2 : ℝ) : ℂ) + y * I)‖ ^ n *
        Real.exp ((1 / 2 - σ₀) ^ 2 - (y - t₀) ^ 2) := by positivity
    calc ‖riemannZeta (((1 / 2 : ℝ) : ℂ) + y * I)‖ ^ n * Real.exp ((1 / 2 - σ₀) ^ 2 - (y - t₀) ^ 2)
          / ‖((1 / 2 : ℝ) : ℂ) + y * I - ((σ₀ : ℂ) + t₀ * I)‖
        ≤ ‖riemannZeta (((1 / 2 : ℝ) : ℂ) + y * I)‖ ^ n * Real.exp ((1 / 2 - σ₀) ^ 2 - (y - t₀) ^ 2)
          / δ := div_le_div_of_nonneg_left hA hδ0 hD
      _ ≤ ‖riemannZeta (((1 / 2 : ℝ) : ℂ) + y * I)‖ ^ n * 3 / δ := by gcongr
      _ = _ := by ring
  -- integrate
  have hg : Continuous fun y : ℝ => ‖riemannZeta (((1 / 2 : ℝ) : ℂ) + y * I)‖ ^ n :=
    (continuous_zeta_half.norm).pow n
  have hH1 : ‖HIntegral f z.re w.re z.im‖ ≤ CH * |(2 : ℝ) - 1 / 2| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun x hx =>
      hhor (t₀ / 2) (by rw [show t₀ / 2 - t₀ = -(t₀ / 2) by ring, abs_neg, abs_of_pos (by linarith)])
        (by linarith) (by linarith) x hx
  have hH2 : ‖HIntegral f z.re w.re w.im‖ ≤ CH * |(2 : ℝ) - 1 / 2| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun x hx =>
      hhor (3 * t₀ / 2) (by rw [show 3 * t₀ / 2 - t₀ = t₀ / 2 by ring, abs_of_pos (by linarith)])
        (by linarith) le_rfl x hx
  have hV2 : ‖VIntegral f w.re z.im w.im‖ ≤ CV * |3 * t₀ / 2 - t₀ / 2| := by
    rw [VIntegral, norm_smul, norm_I, one_mul]
    exact intervalIntegral.norm_integral_le_of_norm_le_const fun y hy => hright y hy
  have hV1 : ‖VIntegral f z.re z.im w.im‖ ≤ 3 / δ * (|C| * (2 * t₀) ^ (1 + e)) := by
    rw [VIntegral, norm_smul, norm_I, one_mul]
    have h1 : ‖∫ y in z.im..w.im, f (z.re + y * I)‖ ≤
        ∫ y in z.im..w.im, 3 / δ * ‖riemannZeta (((1 / 2 : ℝ) : ℂ) + y * I)‖ ^ n :=
      intervalIntegral.norm_integral_le_of_norm_le (μ := MeasureTheory.volume)
        (show z.im ≤ w.im by simp [hz, hw]; linarith)
        (Eventually.of_forall fun y _ => hleft y) ((continuous_const.mul hg).intervalIntegrable _ _)
    refine h1.trans ?_
    rw [intervalIntegral.integral_const_mul]
    gcongr
    have hmono : ∫ y in z.im..w.im, ‖riemannZeta (((1 / 2 : ℝ) : ℂ) + y * I)‖ ^ n ≤
        ∫ y in (0 : ℝ)..2 * t₀, ‖riemannZeta (((1 / 2 : ℝ) : ℂ) + y * I)‖ ^ n :=
      intervalIntegral.integral_mono_interval (by simp [hz]; linarith)
        (by simp [hz, hw]; linarith) (by simp [hw]; linarith)
        (Eventually.of_forall fun y => by positivity) (hg.intervalIntegrable _ _)
    refine hmono.trans ?_
    have := hmom (2 * t₀) (by linarith)
    simp only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat] at this ⊢
    refine this.trans ?_
    gcongr
    exact le_abs_self C
  -- assemble
  have hR : ‖RectangleIntegral f z w‖ ≤ ‖HIntegral f z.re w.re z.im‖ + ‖HIntegral f z.re w.re w.im‖
      + ‖VIntegral f w.re z.im w.im‖ + ‖VIntegral f z.re z.im w.im‖ := by
    rw [RectangleIntegral]
    have a1 := norm_sub_le (HIntegral f z.re w.re z.im - HIntegral f z.re w.re w.im
      + VIntegral f w.re z.im w.im) (VIntegral f z.re z.im w.im)
    have a2 := norm_add_le (HIntegral f z.re w.re z.im - HIntegral f z.re w.re w.im)
      (VIntegral f w.re z.im w.im)
    have a3 := norm_sub_le (HIntegral f z.re w.re z.im) (HIntegral f z.re w.re w.im)
    linarith
  have hte1 : 1 ≤ t₀ ^ (1 + e) := Real.one_le_rpow (by linarith) (by linarith)
  have hte : t₀ ≤ t₀ ^ (1 + e) := by
    conv_lhs => rw [← Real.rpow_one t₀]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  have h2t : (2 * t₀) ^ (1 + e) = 2 ^ (1 + e) * t₀ ^ (1 + e) :=
    Real.mul_rpow (by norm_num) ht0.le
  have hCH0 : 0 ≤ CH := by positivity
  have hCV0 : 0 ≤ CV := by positivity
  rw [abs_of_pos (by norm_num : (0 : ℝ) < 2 - 1 / 2),
    show 3 * t₀ / 2 - t₀ / 2 = t₀ by ring, abs_of_pos ht0] at *
  rw [h2t] at hV1
  have : ‖riemannZeta s₀‖ ^ n ≤ CH * (3 / 2) + CH * (3 / 2) + CV * t₀
      + 3 / δ * (|C| * (2 ^ (1 + e) * t₀ ^ (1 + e))) := by
    linarith
  refine this.trans ?_
  have h3 : 0 ≤ 3 / δ * |C| * 2 ^ (1 + e) := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hte hCV0, mul_le_mul_of_nonneg_left hte1 hCH0]

/-- `|ζ(σ − it)| = |ζ(σ + it)|`. -/
lemma norm_zeta_neg (σ t : ℝ) :
    ‖riemannZeta ((σ : ℂ) + (-t : ℝ) * I)‖ = ‖riemannZeta ((σ : ℂ) + t * I)‖ := by
  have h : (starRingEnd ℂ) ((σ : ℂ) + t * I) = (σ : ℂ) + (-t : ℝ) * I := by
    apply Complex.ext <;> simp
  rw [← h, riemannZeta_conj, Complex.norm_conj]

/-- **A moment bound `∫₀ᵀ |ζ(1/2 + it)|^{2k} dt ≤ C T^{1+e}` gives
`|ζ(1/2 + δ + it)| ≪ |t|^{(1+e)/(2k)}` for `|t| ≥ 3`**, for each `0 < δ < 1/2`. -/
theorem zeta_line_of_moment {k : ℕ} (hk : 0 < k) {δ e C : ℝ} (hδ0 : 0 < δ) (hδ : δ < 1 / 2)
    (he : 0 ≤ e)
    (hmom : ∀ T : ℝ, 1 ≤ T →
      ∫ t in (0 : ℝ)..T, ‖riemannZeta (1 / 2 + t * I)‖ ^ (2 * k) ≤ C * T ^ (1 + e)) :
    ∃ C'' : ℝ, ∀ t : ℝ, 3 ≤ |t| →
      ‖riemannZeta (((1 / 2 + δ : ℝ) : ℂ) + t * I)‖ ≤ C'' * |t| ^ ((1 + e) / (2 * k)) := by
  obtain ⟨C', hC'⟩ := line_bound_of_moment hδ0 hδ.le he hmom
  set σ₀ : ℝ := 1 / 2 + δ with hσ₀
  set n : ℕ := 2 * k with hn
  have hn0 : n ≠ 0 := by omega
  have hnpos : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn0
  have hC'0 : 0 ≤ C' := by
    have h := hC' 8 le_rfl
    have h8 : 0 < (8 : ℝ) ^ (1 + e) := by positivity
    by_contra hc
    have : C' * (8 : ℝ) ^ (1 + e) < 0 := mul_neg_of_neg_of_pos (lt_of_not_ge hc) h8
    linarith [pow_nonneg (norm_nonneg (riemannZeta ((σ₀ : ℂ) + (8 : ℝ) * I))) n]
  -- the compact range `3 ≤ |t| ≤ 8`
  have hcont : ContinuousOn (fun t : ℝ => riemannZeta ((σ₀ : ℂ) + t * I)) (Set.Icc (-8) 8) := by
    intro t _
    have hne : (σ₀ : ℂ) + t * I ≠ 1 := by
      intro h
      have := congrArg Complex.re h
      simp at this
      linarith
    exact ContinuousAt.continuousWithinAt (ContinuousAt.comp (g := riemannZeta)
      (f := fun y : ℝ => (σ₀ : ℂ) + y * I) (differentiableAt_riemannZeta hne).continuousAt
      (by fun_prop))
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (-8 : ℝ)) (b := 8)).exists_bound_of_continuousOn hcont
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 (by constructor <;> norm_num))
  set a : ℝ := (1 + e) / (2 * k) with ha
  have ha0 : 0 ≤ a := by positivity
  refine ⟨C' ^ (n⁻¹ : ℝ) + M, fun t ht => ?_⟩
  have ht1 : 1 ≤ |t| ^ a := Real.one_le_rpow (by linarith) ha0
  have hroot : 0 ≤ C' ^ (n⁻¹ : ℝ) := Real.rpow_nonneg hC'0 _
  -- the bound for `|t| ≥ 8`, from `t ≥ 8` by conjugation
  have hbig : ∀ u : ℝ, 8 ≤ u → ‖riemannZeta ((σ₀ : ℂ) + u * I)‖ ≤ C' ^ (n⁻¹ : ℝ) * u ^ a := by
    intro u hu
    have h := hC' u hu
    have hx := norm_nonneg (riemannZeta ((σ₀ : ℂ) + u * I))
    have h' := Real.rpow_le_rpow (pow_nonneg hx n) h (by positivity : (0 : ℝ) ≤ (n⁻¹ : ℝ))
    rw [Real.pow_rpow_inv_natCast hx hn0, Real.mul_rpow hC'0 (by positivity),
      ← Real.rpow_mul (by linarith)] at h'
    refine h'.trans (le_of_eq ?_)
    congr 2
    rw [ha, hn]; push_cast; ring
  rcases le_or_gt 8 |t| with h8 | h8
  · rcases le_or_gt 0 t with h0 | h0
    · rw [abs_of_nonneg h0] at h8 ⊢
      have := hbig t h8
      rw [add_mul]; linarith [mul_nonneg hM0 (Real.rpow_nonneg h0 a)]
    · rw [abs_of_neg h0] at h8 ⊢
      have := hbig (-t) h8
      rw [norm_zeta_neg] at this
      rw [add_mul]; linarith [mul_nonneg hM0 (Real.rpow_nonneg (show (0 : ℝ) ≤ -t by linarith) a)]
  · have hb := hM t ⟨by linarith [neg_abs_le t], by linarith [le_abs_self t]⟩
    rw [add_mul]
    nlinarith [mul_nonneg hroot (Real.rpow_nonneg (abs_nonneg t) a), mul_le_mul_of_nonneg_left ht1 hM0]

/-! ### Back to the critical line by convexity -/

/-- **One moment bound gives a pointwise exponent: if `∫₀ᵀ |ζ(1/2 + it)|^{2k} dt ≪_ε T^{1+ε}` for
one `k ≥ 1`, then `|ζ(1/2 + it)| ≪_ε |t|^{1/(2k) + ε}`**, i.e. `μ(1/2) ≤ 1/(2k)`. -/
theorem zeta_half_bound_of_moment {k : ℕ} (hk : 0 < k)
    (hmom : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ T : ℝ, 1 ≤ T →
      ∫ t in (0 : ℝ)..T, ‖riemannZeta (1 / 2 + t * I)‖ ^ (2 * k) ≤ C * T ^ (1 + ε))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, ∀ t : ℝ, 3 ≤ |t| →
      ‖riemannZeta (1 / 2 + t * I)‖ ≤ C * |t| ^ (1 / (2 * k) + ε) := by
  set η : ℝ := min ε 1 / 3 with hη
  have hη0 : 0 < η := by positivity
  have hη1 : η ≤ 1 / 3 := by have := min_le_right ε 1; rw [hη]; linarith
  have hηε : 3 * η ≤ ε := by have := min_le_left ε 1; rw [hη]; linarith
  set δ : ℝ := min η (1 / 4) with hδ
  have hδ0 : 0 < δ := lt_min hη0 (by norm_num)
  have hδη : δ ≤ η := min_le_left _ _
  have hδ4 : δ ≤ 1 / 4 := min_le_right _ _
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  set a : ℝ := (1 + η) / (2 * k) with ha
  have ha0 : 0 ≤ a := by positivity
  have ha1 : a ≤ 1 := by
    rw [ha, div_le_one (by positivity)]; linarith
  have hak : a ≤ 1 / (2 * k) + η := by
    rw [ha, add_div]
    have : η / (2 * k) ≤ η := div_le_self hη0.le (by linarith)
    linarith
  obtain ⟨C₀, hC₀⟩ := hmom η hη0
  obtain ⟨C₂, hC₂⟩ := zeta_line_of_moment hk hδ0 (by linarith) hη0.le hC₀
  obtain ⟨K₂, -, hF₂⟩ := Convexity.F_line_of_zeta (σ' := 1 / 2 + δ) (by linarith) (by linarith)
    ha0 (fun t ht => by simpa using hC₂ t ht)
  obtain ⟨K₁, hK₁, hF₁⟩ := Lindelof.F_line_bounds
  obtain ⟨C, hC⟩ := Convexity.convexity_of_F_lines (σ₁ := 0) (σ₂ := 1 / 2 + δ) (a₁ := 1 / 2)
    (a₂ := a) le_rfl (by linarith) (by linarith) (by norm_num) (by norm_num) ha0 ha1 hK₁
    (fun t => by
      have e0 : ((0 : ℝ) : ℂ) + t * I = t * I := by simp
      rw [e0, show (1 + 1 / 2 : ℝ) = 3 / 2 by norm_num]
      exact (hF₁ t).2)
    (fun t => by simpa using hF₂ t) hη0
  have hC0 : 0 ≤ C := by
    have h := hC 0 le_rfl (by linarith) 3 (by norm_num)
    have h3 : 0 < |(3 : ℝ)| ^ (1 / 2 + (a - 1 / 2) * (0 - 0) / (1 / 2 + δ - 0) + η) := by
      positivity
    by_contra hc
    have : C * |(3 : ℝ)| ^ (1 / 2 + (a - 1 / 2) * (0 - 0) / (1 / 2 + δ - 0) + η) < 0 :=
      mul_neg_of_neg_of_pos (lt_of_not_ge hc) h3
    linarith [norm_nonneg (riemannZeta ((0 : ℝ) + (3 : ℝ) * I))]
  refine ⟨C, fun t ht => ?_⟩
  have h := hC (1 / 2) (by norm_num) (by linarith) t ht
  have e2 : (((1 / 2 : ℝ)) : ℂ) + t * I = 1 / 2 + t * I := by push_cast; ring
  rw [e2] at h
  refine h.trans (mul_le_mul_of_nonneg_left ?_ hC0)
  apply Real.rpow_le_rpow_of_exponent_le (by linarith)
  -- the interpolated exponent at `σ = 1/2` is `(δ + a)/(1 + 2δ) ≤ δ + a`
  have e : 1 / 2 + (a - 1 / 2) * (1 / 2 - 0) / (1 / 2 + δ - 0) = (δ + a) / (1 + 2 * δ) := by
    have h1 : (1 / 2 + δ - 0) ≠ 0 := by linarith
    have h2 : (1 + 2 * δ) ≠ 0 := by linarith
    have h3 : (a - 1 / 2) * (1 / 2 - 0) / (1 / 2 + δ - 0) = (a - 1 / 2) / (1 + 2 * δ) := by
      rw [div_eq_div_iff h1 h2]; ring
    rw [h3, eq_div_iff h2, add_mul, div_mul_cancel₀ _ h2]
    ring
  rw [e]
  have : (δ + a) / (1 + 2 * δ) ≤ δ + a := div_le_self (by positivity) (by linarith)
  linarith

/-! ### The equivalence -/

/-- **The Lindelöf hypothesis gives every moment bound `∫₀ᵀ |ζ(1/2 + it)|^{2k} dt ≪_ε T^{1+ε}`.** -/
theorem moments_of_lindelof
    (hLH : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ t : ℝ, 3 ≤ |t| →
      ‖riemannZeta (1 / 2 + t * I)‖ ≤ C * |t| ^ ε)
    (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, ∀ T : ℝ, 1 ≤ T →
      ∫ t in (0 : ℝ)..T, ‖riemannZeta (1 / 2 + t * I)‖ ^ (2 * k) ≤ C * T ^ (1 + ε) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · refine ⟨1, fun T hT => ?_⟩
    simp only [mul_zero, pow_zero, intervalIntegral.integral_const, smul_eq_mul, mul_one, sub_zero,
      one_mul]
    calc T = T ^ (1 : ℝ) := (Real.rpow_one T).symm
      _ ≤ T ^ (1 + ε) := Real.rpow_le_rpow_of_exponent_le hT (by linarith)
  have hk1 : (0 : ℝ) < 2 * k := by positivity
  set b : ℝ := ε / (2 * k) with hb
  have hb0 : 0 < b := by positivity
  obtain ⟨C₁, hC₁⟩ := hLH b hb0
  have hC₁0 : 0 ≤ C₁ := by
    have h := hC₁ 3 (by norm_num)
    have h3 : 0 < |(3 : ℝ)| ^ b := by positivity
    exact (mul_nonneg_iff_of_pos_right h3).mp ((norm_nonneg _).trans h)
  have hcont : Continuous fun t : ℝ => riemannZeta (1 / 2 + t * I) := by
    have e : (fun t : ℝ => riemannZeta (1 / 2 + t * I)) =
        fun t : ℝ => riemannZeta (((1 / 2 : ℝ) : ℂ) + t * I) := by
      funext t; push_cast; ring_nf
    rw [e]; exact continuous_zeta_half
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 3)).exists_bound_of_continuousOn
    hcont.continuousOn
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 (by constructor <;> norm_num))
  set B : ℝ := max M C₁ with hB
  have hB0 : 0 ≤ B := le_max_of_le_left hM0
  refine ⟨B ^ (2 * k), fun T hT => ?_⟩
  have hTb : 1 ≤ T ^ b := Real.one_le_rpow hT hb0.le
  have hpt : ∀ t ∈ Ι (0 : ℝ) T, ‖riemannZeta (1 / 2 + t * I)‖ ≤ B * T ^ b := by
    intro t ht
    rw [Set.uIoc_of_le (by linarith)] at ht
    rcases le_or_gt t 3 with h3 | h3
    · have := hM t ⟨ht.1.le, h3⟩
      have : M ≤ B * T ^ b := by nlinarith [le_max_left M C₁]
      linarith
    · have h := hC₁ t (by rw [abs_of_pos (by linarith)]; linarith)
      rw [abs_of_pos (by linarith)] at h
      refine h.trans ?_
      have : t ^ b ≤ T ^ b := Real.rpow_le_rpow (by linarith) ht.2 hb0.le
      have := le_max_right M C₁
      nlinarith [Real.rpow_nonneg (show (0 : ℝ) ≤ t by linarith) b]
  have hpt' : ∀ t ∈ Ι (0 : ℝ) T, ‖‖riemannZeta (1 / 2 + t * I)‖ ^ (2 * k)‖ ≤ B ^ (2 * k) * T ^ ε := by
    intro t ht
    rw [Real.norm_of_nonneg (by positivity)]
    calc ‖riemannZeta (1 / 2 + t * I)‖ ^ (2 * k) ≤ (B * T ^ b) ^ (2 * k) := by
          gcongr; exact hpt t ht
      _ = B ^ (2 * k) * T ^ ε := by
          rw [mul_pow, ← Real.rpow_natCast (T ^ b), ← Real.rpow_mul (by linarith), hb]
          congr 2
          push_cast
          field_simp
  have h := intervalIntegral.norm_integral_le_of_norm_le_const hpt'
  rw [Real.norm_eq_abs, sub_zero, abs_of_pos (show (0 : ℝ) < T by linarith)] at h
  refine (le_abs_self _).trans (h.trans (le_of_eq ?_))
  rw [Real.rpow_add (by linarith), Real.rpow_one]
  ring

/-- **The Lindelöf hypothesis `|ζ(1/2 + it)| ≪_ε |t|^ε` is equivalent to the moment bounds
`∫₀ᵀ |ζ(1/2 + it)|^{2k} dt ≪_ε T^{1+ε}` for every `k ≥ 1`.** -/
theorem lindelof_iff_moments :
    (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ t : ℝ, 3 ≤ |t| →
      ‖riemannZeta (1 / 2 + t * I)‖ ≤ C * |t| ^ ε) ↔
    (∀ k : ℕ, 0 < k → ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ T : ℝ, 1 ≤ T →
      ∫ t in (0 : ℝ)..T, ‖riemannZeta (1 / 2 + t * I)‖ ^ (2 * k) ≤ C * T ^ (1 + ε)) := by
  refine ⟨fun hLH k _ ε hε => moments_of_lindelof hLH k hε, fun hmom ε hε => ?_⟩
  set k : ℕ := ⌈2 / ε⌉₊ + 1 with hk
  have hk0 : 0 < k := Nat.succ_pos _
  have hkε : 2 / ε ≤ k := by
    rw [hk]; push_cast; linarith [Nat.le_ceil (2 / ε)]
  obtain ⟨C, hC⟩ := zeta_half_bound_of_moment hk0 (hmom k hk0) (ε := ε / 2) (by positivity)
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk0
  have h2k : 1 / (2 * (k : ℝ)) ≤ ε / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    rw [div_le_iff₀ hε] at hkε
    nlinarith
  have hC0 : 0 ≤ C := by
    have h := hC 3 (by norm_num)
    have h3 : 0 < |(3 : ℝ)| ^ (1 / (2 * (k : ℝ)) + ε / 2) := by positivity
    by_contra hc
    have : C * |(3 : ℝ)| ^ (1 / (2 * (k : ℝ)) + ε / 2) < 0 := mul_neg_of_neg_of_pos (lt_of_not_ge hc) h3
    linarith [norm_nonneg (riemannZeta (1 / 2 + (3 : ℝ) * I))]
  refine ⟨C, fun t ht => (hC t ht).trans (mul_le_mul_of_nonneg_left ?_ hC0)⟩
  exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)

end LeanClassics.LindelofMoments
