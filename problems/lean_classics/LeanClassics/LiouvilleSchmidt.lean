import LeanClassics.LiouvilleOmegaMinus

/-!
# `L(N) = Ω₋(√N)`

`liouville_omega_minus_sqrt`: for some `c > 0`, Liouville's summatory function
`L(N) = ∑_{n ≤ N} λ(n)` is below `−c √N` for infinitely many `N`. Unconditional.
`liouville_omega_minus_sqrt_of_lt` gives every real `c` with `c · (−Re ζ(1/2)) < 1`
(`Re ζ(1/2) < 0`, `RealZeros`). This extends `LiouvilleOmegaMinus` to `θ = 1/2`.

Proof, as in `LiouvilleOmegaMinus` with `θ = 1/2`. Suppose `b(n) = c √n + L(n) ≥ 0` for all
`n ≥ N₀`. Its Landau step needs only `θ ≤ 1/2`, so the abscissa of `b` is at most `3/2`, and for
real `s ∈ (1/2, 1)`
  `(2s − 1) s h(s) L(b, s + 1) = k(s)`,
  `k(s) = (s − 1)h(2s) − (2s − 1)h(s)(s L(P, s + 1) + E(s)) + 2c s h(s) h(s + 1/2)`,
using `(2s − 1) ζ(s + 1/2) = 2 h(s + 1/2)`. Now `k` is continuous at `1/2` with
`k(1/2) = −1/2 + c h(1/2)` and `h(1/2) = −ζ(1/2)/2`, so `Re k(s) < 0` near `1/2` when
`c · (−Re ζ(1/2)) < 1`, while the left side has nonnegative real part.
-/

open Complex Filter Topology LSeries
open ArithmeticFunction (liouville)

noncomputable section

namespace LeanClassics.LiouvilleSchmidt

open LeanClassics.LiouvilleLSeries (Lr_eq_icc)
open LeanClassics.Polya (E E_differentiableOn)
open LeanClassics.PsiOmegaPM (hzθ_at)
open LeanClassics.LiouvilleOmegaMinus (b P B P_differentiable abscissa_B_le Φ Φ_eq_zero hE_at
  hζ2_at hh_at re_rhs_nonneg)

variable (θ c : ℝ) (N₀ : ℕ)

lemma Φ_analyticOn (hθ : θ ≤ 1 / 2) {t : ℝ} (ht : 3 / 2 ≤ t)
    (habs : abscissaOfAbsConv (B θ c N₀) ≤ t) :
    AnalyticOnNhd ℂ (Φ θ c N₀) {w : ℂ | t < w.re} := by
  have hU : IsOpen {w : ℂ | t < w.re} := isOpen_lt continuous_const Complex.continuous_re
  refine DifferentiableOn.analyticOnNhd (fun w hw => ?_) hU
  have hw : t < w.re := hw
  have hB : DifferentiableAt ℂ (LSeries (B θ c N₀)) w :=
    (LSeries_hasDerivAt (habs.trans_lt (by exact_mod_cast hw))).differentiableAt
  have hL : DifferentiableAt ℂ (fun w => LSeries (P θ c N₀) w + LSeries (B θ c N₀) w -
      c * riemannZeta (w - θ)) w :=
    ((P_differentiable θ c N₀ w).add hB).sub ((hzθ_at θ (by linarith)).const_mul _)
  exact ((hL.mul (differentiableAt_id.sub_const 1)).mul (hh_at w) |>.add
    ((hE_at (by linarith)).mul (hh_at w)) |>.sub
      ((hζ2_at (by linarith)).mul (differentiableAt_id.sub_const 2))).differentiableWithinAt

lemma Φ_eqOn_zero (hθ : θ ≤ 1 / 2) {t : ℝ} (ht : 3 / 2 ≤ t)
    (habs : abscissaOfAbsConv (B θ c N₀) ≤ t) :
    Set.EqOn (Φ θ c N₀) 0 {w : ℂ | t < w.re} := by
  set z₀ : ℂ := ((max t 2 + 1 : ℝ) : ℂ)
  have hz₀ : z₀ ∈ {w : ℂ | t < w.re} := by
    simp only [Set.mem_ofPred_eq, z₀, ofReal_re]; linarith [le_max_left t 2]
  refine (Φ_analyticOn θ c N₀ hθ ht habs).eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (convex_halfSpace_re_gt _).isPreconnected hz₀ ?_
  have : {w : ℂ | 2 < w.re} ∈ 𝓝 z₀ :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (by simp only [Set.mem_ofPred_eq, z₀, ofReal_re]; linarith [le_max_right t 2])
  filter_upwards [this] with w hw using Φ_eq_zero θ c N₀ (by linarith) hw

/-! ### Landau's theorem forces the abscissa down to 3/2 -/

lemma abscissa_B_le_three_halves (hθ : θ ≤ 1 / 2) (hb : ∀ n, 0 ≤ b θ c N₀ n) :
    abscissaOfAbsConv (B θ c N₀) ≤ (3 / 2 : ℝ) := by
  by_contra hlt
  push Not at hlt
  have hle := abscissa_B_le θ c N₀ (by linarith)
  obtain ⟨wc, hwc⟩ : ∃ wc : ℝ, abscissaOfAbsConv (B θ c N₀) = wc := by
    induction h : abscissaOfAbsConv (B θ c N₀) with
    | coe x => exact ⟨x, rfl⟩
    | bot => rw [h] at hlt; exact absurd hlt (not_lt.mpr bot_le)
    | top => rw [h] at hle; exact absurd hle (by simp)
  rw [hwc] at hlt hle
  have hwc1 : 3 / 2 < wc := by exact_mod_cast hlt
  have hwc2 : wc ≤ 2 := EReal.coe_le_coe_iff.mp hle
  have hΦ := Φ_eqOn_zero θ c N₀ hθ hwc1.le (le_of_eq hwc)
  have hh0 : riemannZeta₁ ((wc : ℂ) - 1) ≠ 0 := by
    have := Polya.riemannZeta₁_ne_zero_of_real (x := wc - 1) (by linarith) (by linarith)
    simpa using this
  have hcont : ContinuousAt (fun w : ℂ => riemannZeta₁ (w - 1)) (wc : ℂ) :=
    (differentiable_riemannZeta₁.continuous.comp (continuous_id.sub continuous_const)).continuousAt
  obtain ⟨r₁, hr₁, hball₁⟩ := Metric.eventually_nhds_iff.mp (hcont.eventually_ne hh0)
  set r : ℝ := min r₁ (wc - 3 / 2) with hr
  have hr0 : 0 < r := lt_min hr₁ (by linarith)
  have hball : ∀ w ∈ Metric.ball (wc : ℂ) r, riemannZeta₁ (w - 1) ≠ 0 ∧ 3 / 2 < w.re := by
    intro w hw
    rw [Metric.mem_ball] at hw
    refine ⟨hball₁ (lt_of_lt_of_le hw (min_le_left _ _)), ?_⟩
    have h1 := Complex.abs_re_le_norm (w - wc)
    rw [← dist_eq] at h1
    simp only [sub_re, ofReal_re] at h1
    have h2 := neg_abs_le (w.re - wc)
    have h3 : dist w wc < wc - 3 / 2 := lt_of_lt_of_le hw (min_le_right _ _)
    linarith
  set H : ℂ → ℂ := fun w => (riemannZeta (2 * (w - 1)) * (w - 2) -
    E (w - 1) * riemannZeta₁ (w - 1)) / ((w - 1) * riemannZeta₁ (w - 1)) -
      LSeries (P θ c N₀) w + c * riemannZeta (w - θ) with hH
  have hHdiff : ∀ w ∈ Metric.ball (wc : ℂ) r, DifferentiableAt ℂ H w := by
    intro w hw
    obtain ⟨hhw, hre⟩ := hball w hw
    have hw1 : w - 1 ≠ 0 := fun h => by
      have := congrArg Complex.re h; simp at this; linarith
    exact ((((hζ2_at hre).mul (differentiableAt_id.sub_const 2)).sub
      ((hE_at (by linarith)).mul (hh_at w))).div
      ((differentiableAt_id.sub_const 1).mul (hh_at w)) (mul_ne_zero hw1 hhw)).sub
      (P_differentiable θ c N₀ w) |>.add ((hzθ_at θ (by linarith)).const_mul c)
  have hagree : ∀ w ∈ Metric.ball (wc : ℂ) r, wc < w.re → LSeries (B θ c N₀) w = H w := by
    intro w hw hre
    obtain ⟨hhw, hre'⟩ := hball w hw
    have hw1 : w - 1 ≠ 0 := fun h => by
      have := congrArg Complex.re h; simp at this; linarith
    have h0 := hΦ (show w ∈ {w : ℂ | wc < w.re} from hre)
    simp only [Φ, Pi.zero_apply] at h0
    have hden : (w - 1) * riemannZeta₁ (w - 1) ≠ 0 := mul_ne_zero hw1 hhw
    rw [hH]
    simp only
    linear_combination (norm := skip) (1 / ((w - 1) * riemannZeta₁ (w - 1))) * h0
    field_simp
    ring
  set G : ℂ → ℂ := fun w => if wc < w.re then LSeries (B θ c N₀) w else H w with hG
  have hHalf : IsOpen {w : ℂ | wc < w.re} := isOpen_lt continuous_const Complex.continuous_re
  have hGdiff : DifferentiableOn ℂ G ({w : ℂ | wc < w.re} ∪ Metric.ball (wc : ℂ) r) := by
    rintro w (hw | hw)
    · have hev : G =ᶠ[𝓝 w] LSeries (B θ c N₀) := by
        filter_upwards [hHalf.mem_nhds hw] with z hz
        simp only [hG, if_pos (show wc < z.re from hz)]
      have hL : DifferentiableAt ℂ (LSeries (B θ c N₀)) w :=
        (LSeries_hasDerivAt (by rw [hwc]; exact_mod_cast (show wc < w.re from hw))).differentiableAt
      exact (hL.congr_of_eventuallyEq hev).differentiableWithinAt
    · have hev : G =ᶠ[𝓝 w] H := by
        filter_upwards [Metric.isOpen_ball.mem_nhds hw] with z hz
        simp only [hG]
        split_ifs with hre
        · exact hagree z hz hre
        · rfl
      exact ((hHdiff w hw).congr_of_eventuallyEq hev).differentiableWithinAt
  have hGL : Set.EqOn G (LSeries (B θ c N₀)) {w : ℂ | wc < w.re} := fun w hw => by
    simp only [hG, if_pos (show wc < w.re from hw)]
  exact LandauNonneg.landau_nonneg (a := b θ c N₀) hb hwc hr0 hGdiff hGL

/-! ### The sign at `s = 1/2` -/

/-- `k(s) = (s − 1)h(2s) − (2s − 1)h(s)(s L(P, s + 1) + E(s)) + 2c s h(s) h(s + 1/2)`. -/
def k (s : ℂ) : ℂ :=
  (s - 1) * riemannZeta₁ (2 * s) - (2 * s - 1) * riemannZeta₁ s *
    (s * LSeries (P (1 / 2) c N₀) (s + 1) + E s) +
      2 * c * s * riemannZeta₁ s * riemannZeta₁ (s + 1 / 2)

lemma k_continuousAt : ContinuousAt (k c N₀) (1 / 2) := by
  have hP : DifferentiableAt ℂ (fun s => LSeries (P (1 / 2) c N₀) (s + 1)) (1 / 2) :=
    (P_differentiable (1 / 2) c N₀ _).comp (f := fun s : ℂ => s + 1) (1 / 2)
      (differentiableAt_id.add_const (1 : ℂ))
  have hE : DifferentiableAt ℂ E (1 / 2) :=
    E_differentiableOn.differentiableAt
      ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num))
  have h2 : DifferentiableAt ℂ (fun s : ℂ => riemannZeta₁ (2 * s)) (1 / 2) :=
    (differentiable_riemannZeta₁ _).comp (1 / 2) (differentiableAt_id.const_mul 2)
  have h3 : DifferentiableAt ℂ (fun s : ℂ => riemannZeta₁ (s + 1 / 2)) (1 / 2) :=
    (differentiable_riemannZeta₁ _).comp (1 / 2) (differentiableAt_id.add_const _)
  exact ((((differentiableAt_id.sub_const 1).mul h2).sub
    ((((differentiableAt_id.const_mul 2).sub_const 1).mul (differentiable_riemannZeta₁ _)).mul
      ((differentiableAt_id.mul hP).add hE))).add
    ((((differentiableAt_const _).mul differentiableAt_id).mul
      (differentiable_riemannZeta₁ _)).mul h3)).continuousAt

lemma k_half : k c N₀ (1 / 2) = -1 / 2 + c * riemannZeta₁ (1 / 2) := by
  simp only [k, show (2 : ℂ) * (1 / 2) = 1 by norm_num, show (1 / 2 : ℂ) + 1 / 2 = 1 by norm_num,
    riemannZeta₁_one]
  ring

lemma re_k_half : (k c N₀ (1 / 2)).re = -1 / 2 + c * -(riemannZeta (1 / 2)).re / 2 := by
  rw [k_half, ZetaContinuation.riemannZeta₁_eq (by norm_num)]
  simp [Complex.mul_re]
  ring

lemma k_eq (hb : ∀ n, 0 ≤ b (1 / 2) c N₀ n) {s : ℝ} (hs : 1 / 2 < s) :
    k c N₀ s = (2 * s - 1) * s * riemannZeta₁ s * LSeries (B (1 / 2) c N₀) (s + 1) := by
  have habs := abscissa_B_le_three_halves (1 / 2) c N₀ le_rfl hb
  have h0 := Φ_eqOn_zero (1 / 2) c N₀ le_rfl le_rfl habs
    (show ((s : ℂ) + 1) ∈ {w : ℂ | 3 / 2 < w.re} by simp; linarith)
  simp only [Φ, Pi.zero_apply, add_sub_cancel_right, show (s : ℂ) + 1 - 2 = s - 1 by ring] at h0
  have h2s : 2 * (s : ℂ) ≠ 1 := fun h => by
    have := congrArg Complex.re h; simp at this; linarith
  have e2 : riemannZeta₁ (2 * s) = (2 * s - 1) * riemannZeta (2 * s) :=
    ZetaContinuation.riemannZeta₁_eq h2s
  have hsh : (s : ℂ) + 1 / 2 ≠ 1 := fun h => by
    have := congrArg Complex.re h; simp at this; linarith
  have eh : riemannZeta₁ (s + 1 / 2) = (s + 1 / 2 - 1) * riemannZeta (s + 1 / 2) :=
    ZetaContinuation.riemannZeta₁_eq hsh
  have ez : (s : ℂ) + 1 - ((1 / 2 : ℝ) : ℂ) = s + 1 / 2 := by push_cast; ring
  rw [ez] at h0
  rw [k, e2]
  linear_combination (1 - 2 * (s : ℂ)) * h0 + 2 * c * s * riemannZeta₁ s * eh

/-! ### The theorems -/

/-- **`L(N) ≥ −c √N` cannot hold for all large `N`** when `c · (−Re ζ(1/2)) < 1`. -/
theorem not_eventually_bound {c : ℝ} {N₀ : ℕ} (hc : c * -(riemannZeta (1 / 2)).re < 1)
    (h : ∀ n, N₀ ≤ n →
      0 ≤ c * (n : ℝ) ^ (1 / 2 : ℝ) + ∑ k ∈ Finset.Icc 1 n, (liouville k : ℝ)) :
    False := by
  have hb : ∀ n, 0 ≤ b (1 / 2) c N₀ n := by
    intro n
    simp only [b]
    split_ifs with hn
    · exact le_rfl
    · rw [← Lr_eq_icc]; exact h n (not_lt.mp hn)
  have hev : ∀ᶠ z in 𝓝 (1 / 2 : ℂ), (k c N₀ z).re < 0 := by
    have hc' := (Complex.continuous_re.continuousAt.comp (k_continuousAt c N₀))
    have hlt : (k c N₀ (1 / 2)).re < 0 := by rw [re_k_half]; linarith
    exact hc'.eventually (gt_mem_nhds hlt)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hev
  set s : ℝ := 1 / 2 + min (δ / 2) (1 / 4) with hs
  have hm0 : 0 < min (δ / 2) (1 / 4) := lt_min (by linarith) (by norm_num)
  have hs12 : 1 / 2 < s := by linarith
  have hs1 : s < 1 := by linarith [min_le_right (δ / 2) (1 / 4)]
  have hdist : dist (s : ℂ) (1 / 2) < δ := by
    rw [dist_eq, show (s : ℂ) - 1 / 2 = ((min (δ / 2) (1 / 4) : ℝ) : ℂ) by rw [hs]; push_cast; ring,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hm0]
    linarith [min_le_left (δ / 2) (1 / 4)]
  have h1 := hball hdist
  rw [k_eq c N₀ hb hs12] at h1
  linarith [re_rhs_nonneg (1 / 2) c N₀ hb hs12 hs1]

/-- **`L(N) < −c √N` for infinitely many `N`**, for every real `c` with `c · (−Re ζ(1/2)) < 1`. -/
theorem liouville_omega_minus_sqrt_of_lt {c : ℝ} (hc : c * -(riemannZeta (1 / 2)).re < 1) :
    ∃ᶠ n : ℕ in atTop,
      ∑ k ∈ Finset.Icc 1 n, (liouville k : ℝ) < -(c * (n : ℝ) ^ (1 / 2 : ℝ)) := by
  rw [Nat.frequently_atTop_iff_infinite]
  intro hfin
  obtain ⟨N₀, hN₀⟩ := hfin.bddAbove
  refine not_eventually_bound (c := c) (N₀ := N₀ + 1) hc fun n hn => ?_
  have : ¬ ∑ k ∈ Finset.Icc 1 n, (liouville k : ℝ) < -(c * (n : ℝ) ^ (1 / 2 : ℝ)) :=
    fun hlt => by
      have := hN₀ (show n ∈ {n : ℕ | ∑ k ∈ Finset.Icc 1 n, (liouville k : ℝ) <
        -(c * (n : ℝ) ^ (1 / 2 : ℝ))} from hlt)
      omega
  linarith [not_lt.mp this]

/-- **`L(N) = Ω₋(√N)`**: for some `c > 0`, `L(N) < −c √N` for infinitely many `N`. -/
theorem liouville_omega_minus_sqrt : ∃ c : ℝ, 0 < c ∧ ∃ᶠ n : ℕ in atTop,
    ∑ k ∈ Finset.Icc 1 n, (liouville k : ℝ) < -(c * (n : ℝ) ^ (1 / 2 : ℝ)) := by
  have hζ : (riemannZeta ((1 / 2 : ℝ) : ℂ)).re < 0 :=
    RealZeros.riemannZeta_re_neg_of_mem_Ioo (by norm_num) (by norm_num)
  have hζ' : 0 < -(riemannZeta (1 / 2)).re := by
    have : ((1 / 2 : ℝ) : ℂ) = 1 / 2 := by push_cast; ring
    rw [this] at hζ
    linarith
  refine ⟨1 / (2 * -(riemannZeta (1 / 2)).re), by positivity,
    liouville_omega_minus_sqrt_of_lt ?_⟩
  rw [div_mul_eq_mul_div, one_mul, div_lt_one (by positivity)]
  linarith

end LeanClassics.LiouvilleSchmidt
