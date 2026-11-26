import LeanClassics.Polya
import LeanClassics.PsiOmegaPM

/-!
# `L(N) < −c N^θ` infinitely often, for every `θ < 1/2` and every `c`

`liouville_omega_minus`: for `θ < 1/2` and every real `c`, Liouville's summatory function
`L(N) = ∑_{n ≤ N} λ(n)` is below `−c N^θ` for infinitely many `N`. Unconditional. The stronger
`L(N) = Ω₋(√N)` is not proved here.

Proof. Suppose `b(n) = c n^θ + L(n) ≥ 0` for all `n ≥ N₀`, and let `b(n) = 0` for `n < N₀`. Then
`L(L, w) = L(P, w) + L(b, w) − c ζ(w − θ)` with `P` finitely supported, and with
`h = riemannZeta₁ = (s − 1)ζ(s)` the function of `Polya`,
  `Φ(w) = L(L, w)(w − 1)h(w − 1) + E(w − 1)h(w − 1) − ζ(2w − 2)(w − 2)`,
vanishes on `Re w > 2` and is holomorphic where `L(b, ·)` converges absolutely and `Re w > 3/2`.
As in `Polya`, Landau's theorem (`LandauNonneg`) puts the abscissa of `b` at most `3/2`, so `Φ = 0`
on `Re w > 3/2`. Multiplying by `2s − 1` (`s = w − 1`) gives, for real `s ∈ (1/2, 1)`,
  `(2s − 1) s h(s) L(b, s + 1) = k(s)`,
  `k(s) = (s − 1)h(2s) − (2s − 1)h(s)(s (L(P, s + 1) − c ζ(s + 1 − θ)) + E(s))`.
`k` is continuous at `1/2` with `k(1/2) = −h(1)/2 = −1/2`, so `Re k(s) < 0` for `s` near `1/2`. But
`L(b, s + 1) ≥ 0` (`b ≥ 0`), `(2s − 1)s(s − 1) < 0` and `Re ζ(s) < 0` (`RealZeros`), so the left
side has nonnegative real part.
-/

open Complex Filter Topology LSeries
open ArithmeticFunction (liouville)

noncomputable section

namespace LeanClassics.LiouvilleOmegaMinus

open LeanClassics.LiouvilleLSeries (Lr Lc abs_Lr_le norm_Lc Lr_eq_icc)
open LeanClassics.Polya (Lc_eq E E_eq E_differentiableOn LSeriesSummable_Lc)
open LeanClassics.PsiOmegaPM (Q LSeriesSummable_Q LSeries_Q hzθ_at)

variable (θ c : ℝ) (N₀ : ℕ)

/-- `b(n) = c n^θ + L(n)` for `n ≥ N₀`, else 0. -/
def b (n : ℕ) : ℝ := if n < N₀ then 0 else c * (n : ℝ) ^ θ + Lr n

/-- The finitely supported correction. -/
def P (n : ℕ) : ℂ := if n < N₀ then Lc n + c * Q θ n else 0

/-- `b` as a complex sequence. -/
def B (n : ℕ) : ℂ := (b θ c N₀ n : ℂ)

lemma Lc_split : Lc = P θ c N₀ + B θ c N₀ - (c : ℂ) • Q θ := by
  funext n
  have hQ : ((n : ℝ) ^ θ : ℝ) = Q θ n := by
    rw [Q, Complex.ofReal_cpow (Nat.cast_nonneg n)]; push_cast; rfl
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, P, B, b]
  split_ifs
  · push_cast; ring
  · rw [Lc_eq, zero_add]; push_cast; rw [hQ]; ring

lemma LSeriesSummable_P (w : ℂ) : LSeriesSummable (P θ c N₀) w := by
  refine summable_of_ne_finset_zero (s := Finset.range N₀) fun n hn => ?_
  rw [Finset.mem_range, not_lt] at hn
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  rw [term_of_ne_zero hn0]
  simp [P, not_lt.mpr hn]

lemma abscissa_P : abscissaOfAbsConv (P θ c N₀) = ⊥ := by
  refine le_bot_iff.mp (abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable' fun y _ => ?_)
  exact LSeriesSummable_P θ c N₀ y

lemma P_differentiable : Differentiable ℂ (LSeries (P θ c N₀)) := fun w =>
  (LSeries_hasDerivAt (by rw [abscissa_P]; exact EReal.bot_lt_coe _)).differentiableAt

lemma LSeriesSummable_B (hθ1 : θ ≤ 1) {w : ℂ} (hw : 2 < w.re) :
    LSeriesSummable (B θ c N₀) w :=
  LSeriesSummable_of_le_const_mul_rpow (x := 2) hw
    ⟨|c| + 1, fun n hn => by
      rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one]
      simp only [B, b, Complex.norm_real, Real.norm_eq_abs]
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hn
      have hpow : (n : ℝ) ^ θ ≤ n := by
        calc (n : ℝ) ^ θ ≤ (n : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hn1 hθ1
          _ = n := Real.rpow_one _
      have hp0 : 0 ≤ (n : ℝ) ^ θ := Real.rpow_nonneg (Nat.cast_nonneg n) _
      split_ifs
      · simp only [abs_zero]; positivity
      · refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_of_nonneg hp0, add_mul, one_mul]
        exact add_le_add (mul_le_mul_of_nonneg_left hpow (abs_nonneg _)) (abs_Lr_le n)⟩

lemma abscissa_B_le (hθ1 : θ ≤ 1) : abscissaOfAbsConv (B θ c N₀) ≤ ((2 : ℝ) : EReal) :=
  abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable fun y hy =>
    LSeriesSummable_B θ c N₀ hθ1 (by simpa using hy)

lemma LSeries_Lc (hθ : θ < 1) {w : ℂ} (hw : 2 < w.re) :
    LSeries Lc w = LSeries (P θ c N₀) w + LSeries (B θ c N₀) w - c * riemannZeta (w - θ) := by
  have hQ := LSeriesSummable_Q θ (w := w) (by linarith)
  rw [Lc_split θ c N₀, LSeries_sub ((LSeriesSummable_P θ c N₀ w).add
    (LSeriesSummable_B θ c N₀ hθ.le hw)) (hQ.smul _),
    LSeries_add (LSeriesSummable_P θ c N₀ w) (LSeriesSummable_B θ c N₀ hθ.le hw),
    LSeries_smul, LSeries_Q θ (by linarith)]

/-! ### The function Φ -/

/-- `Φ(w) = L(L, w)(w − 1)h(w − 1) + E(w − 1)h(w − 1) − ζ(2w − 2)(w − 2)`, with
`L(L, w) = L(P, w) + L(B, w) − c ζ(w − θ)`. -/
def Φ (w : ℂ) : ℂ :=
  (LSeries (P θ c N₀) w + LSeries (B θ c N₀) w - c * riemannZeta (w - θ)) * (w - 1) *
      riemannZeta₁ (w - 1) +
    E (w - 1) * riemannZeta₁ (w - 1) - riemannZeta (2 * (w - 1)) * (w - 2)

lemma Φ_eq_zero (hθ : θ < 1) {w : ℂ} (hw : 2 < w.re) : Φ θ c N₀ w = 0 := by
  set s := w - 1 with hs
  have hs1 : 1 < s.re := by simp [hs]; linarith
  have hsne : s ≠ 1 := by rintro h; rw [h] at hs1; simp at hs1
  have hζ : riemannZeta s ≠ 0 := riemannZeta_ne_zero_of_one_lt_re hs1
  have hw' : w = s + 1 := by rw [hs]; ring
  rw [Φ, ← LSeries_Lc θ c N₀ hθ hw, ← hs, ZetaContinuation.riemannZeta₁_eq hsne, E_eq hs1, hw',
    show s + 1 - 2 = s - 1 by ring]
  field_simp
  ring

lemma hE_at {w : ℂ} (hw : 1 < w.re) : DifferentiableAt ℂ (fun w : ℂ => E (w - 1)) w := by
  have : DifferentiableAt ℂ E (w - 1) :=
    E_differentiableOn.differentiableAt
      ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds
        (show 0 < (w - 1).re by simp; linarith))
  exact this.comp w (differentiableAt_id.sub_const 1)

lemma hζ2_at {w : ℂ} (hw : 3 / 2 < w.re) :
    DifferentiableAt ℂ (fun w : ℂ => riemannZeta (2 * (w - 1))) w := by
  have hne : 2 * (w - 1) ≠ 1 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  exact (differentiableAt_riemannZeta hne).comp w ((differentiableAt_id.sub_const 1).const_mul 2)

lemma hh_at (w : ℂ) : DifferentiableAt ℂ (fun w : ℂ => riemannZeta₁ (w - 1)) w :=
  (differentiable_riemannZeta₁ _).comp w (differentiableAt_id.sub_const 1)

lemma Φ_analyticOn (hθ : θ < 1 / 2) {t : ℝ} (ht : 3 / 2 ≤ t)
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

lemma Φ_eqOn_zero (hθ : θ < 1 / 2) {t : ℝ} (ht : 3 / 2 ≤ t)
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

lemma abscissa_B_le_three_halves (hθ : θ < 1 / 2) (hb : ∀ n, 0 ≤ b θ c N₀ n) :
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

/-- `k(s) = (s − 1)h(2s) − (2s − 1)h(s)(s (L(P, s + 1) − c ζ(s + 1 − θ)) + E(s))`. -/
def k (s : ℂ) : ℂ :=
  (s - 1) * riemannZeta₁ (2 * s) - (2 * s - 1) * riemannZeta₁ s *
    (s * (LSeries (P θ c N₀) (s + 1) - c * riemannZeta (s + 1 - θ)) + E s)

lemma k_continuousAt (hθ : θ < 1 / 2) : ContinuousAt (k θ c N₀) (1 / 2) := by
  have hs : 1 + θ < ((1 / 2 : ℂ) + 1).re := by norm_num; linarith
  have hZ : DifferentiableAt ℂ (fun s : ℂ => riemannZeta (s + 1 - θ)) (1 / 2) :=
    (hzθ_at θ hs).comp (f := fun s : ℂ => s + 1) (1 / 2) (differentiableAt_id.add_const (1 : ℂ))
  have hP : DifferentiableAt ℂ (fun s => LSeries (P θ c N₀) (s + 1)) (1 / 2) :=
    (P_differentiable θ c N₀ _).comp (f := fun s : ℂ => s + 1) (1 / 2)
      (differentiableAt_id.add_const (1 : ℂ))
  have hE : DifferentiableAt ℂ E (1 / 2) :=
    E_differentiableOn.differentiableAt
      ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num))
  have h2 : DifferentiableAt ℂ (fun s : ℂ => riemannZeta₁ (2 * s)) (1 / 2) :=
    (differentiable_riemannZeta₁ _).comp (1 / 2) (differentiableAt_id.const_mul 2)
  exact (((differentiableAt_id.sub_const 1).mul h2).sub
    ((((differentiableAt_id.const_mul 2).sub_const 1).mul (differentiable_riemannZeta₁ _)).mul
      ((differentiableAt_id.mul (hP.sub (hZ.const_mul c))).add hE))).continuousAt

lemma k_half : k θ c N₀ (1 / 2) = -1 / 2 := by
  simp only [k, show (2 : ℂ) * (1 / 2) = 1 by norm_num, riemannZeta₁_one]
  ring

lemma k_eq (hθ : θ < 1 / 2) (hb : ∀ n, 0 ≤ b θ c N₀ n) {s : ℝ} (hs : 1 / 2 < s) :
    k θ c N₀ s = (2 * s - 1) * s * riemannZeta₁ s * LSeries (B θ c N₀) (s + 1) := by
  have habs := abscissa_B_le_three_halves θ c N₀ hθ hb
  have h0 := Φ_eqOn_zero θ c N₀ hθ le_rfl habs
    (show ((s : ℂ) + 1) ∈ {w : ℂ | 3 / 2 < w.re} by simp; linarith)
  simp only [Φ, Pi.zero_apply, add_sub_cancel_right, show (s : ℂ) + 1 - 2 = s - 1 by ring] at h0
  have h2s : 2 * (s : ℂ) ≠ 1 := fun h => by
    have := congrArg Complex.re h; simp at this; linarith
  have e2 : riemannZeta₁ (2 * s) = (2 * s - 1) * riemannZeta (2 * s) :=
    ZetaContinuation.riemannZeta₁_eq h2s
  rw [k, e2]
  linear_combination (1 - 2 * (s : ℂ)) * h0

lemma re_rhs_nonneg (hb : ∀ n, 0 ≤ b θ c N₀ n) {s : ℝ} (hs : 1 / 2 < s) (hs1 : s < 1) :
    0 ≤ ((2 * s - 1) * s * riemannZeta₁ s * LSeries (B θ c N₀) (s + 1) : ℂ).re := by
  have hs1' : (s : ℂ) ≠ 1 := fun h => by
    have := congrArg Complex.re h; simp at this; linarith
  have hL : LSeries (B θ c N₀) ((s + 1 : ℝ) : ℂ) =
      ((∑' n, if n = 0 then 0 else b θ c N₀ n * (n : ℝ) ^ (-(s + 1)) : ℝ) : ℂ) :=
    LandauNonneg.LSeries_ofReal (b θ c N₀) (s + 1)
  set Y : ℝ := ∑' n, if n = 0 then 0 else b θ c N₀ n * (n : ℝ) ^ (-(s + 1)) with hY
  have hY0 : 0 ≤ Y := tsum_nonneg fun n => by
    split_ifs
    · exact le_rfl
    · exact mul_nonneg (hb n) (Real.rpow_nonneg (Nat.cast_nonneg n) _)
  push_cast at hL
  rw [hL, ZetaContinuation.riemannZeta₁_eq hs1']
  have e : (2 * (s : ℂ) - 1) * s * ((s - 1) * riemannZeta s) * Y =
      (((2 * s - 1) * s * (s - 1) * Y : ℝ) : ℂ) * riemannZeta s := by push_cast; ring
  rw [e, Complex.re_ofReal_mul]
  have hζ := RealZeros.riemannZeta_re_neg_of_mem_Ioo (σ := s) (by linarith) hs1
  have hr : (2 * s - 1) * s * (s - 1) * Y ≤ 0 := by
    have h1 : 0 < (2 * s - 1) * s := by nlinarith
    have h2 : (2 * s - 1) * s * (s - 1) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos h1.le (by linarith)
    exact mul_nonpos_of_nonpos_of_nonneg h2 hY0
  nlinarith

/-! ### The theorems -/

/-- **`L(N) ≥ −c N^θ` cannot hold for all large `N`**, for any `θ < 1/2` and any `c`. -/
theorem not_eventually_bound {θ c : ℝ} {N₀ : ℕ} (hθ : θ < 1 / 2)
    (h : ∀ n, N₀ ≤ n → 0 ≤ c * (n : ℝ) ^ θ + ∑ k ∈ Finset.Icc 1 n, (liouville k : ℝ)) :
    False := by
  have hb : ∀ n, 0 ≤ b θ c N₀ n := by
    intro n
    simp only [b]
    split_ifs with hn
    · exact le_rfl
    · rw [← Lr_eq_icc]; exact h n (not_lt.mp hn)
  have hev : ∀ᶠ z in 𝓝 (1 / 2 : ℂ), (k θ c N₀ z).re < 0 := by
    have hc := (Complex.continuous_re.continuousAt.comp (k_continuousAt θ c N₀ hθ))
    have hlt : (k θ c N₀ (1 / 2)).re < 0 := by rw [k_half]; norm_num
    exact hc.eventually (gt_mem_nhds hlt)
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
  rw [k_eq θ c N₀ hθ hb hs12] at h1
  linarith [re_rhs_nonneg θ c N₀ hb hs12 hs1]

/-- **`L(N) < −c N^θ` for infinitely many `N`**, for every `θ < 1/2` and every real `c`. -/
theorem liouville_omega_minus {θ : ℝ} (hθ : θ < 1 / 2) (c : ℝ) :
    ∃ᶠ n : ℕ in atTop, ∑ k ∈ Finset.Icc 1 n, (liouville k : ℝ) < -(c * (n : ℝ) ^ θ) := by
  rw [Nat.frequently_atTop_iff_infinite]
  intro hfin
  obtain ⟨N₀, hN₀⟩ := hfin.bddAbove
  refine not_eventually_bound (c := c) (N₀ := N₀ + 1) hθ fun n hn => ?_
  have : ¬ ∑ k ∈ Finset.Icc 1 n, (liouville k : ℝ) < -(c * (n : ℝ) ^ θ) := fun hlt => by
    have := hN₀ (show n ∈ {n : ℕ | ∑ k ∈ Finset.Icc 1 n, (liouville k : ℝ) < -(c * (n : ℝ) ^ θ)}
      from hlt); omega
  linarith [not_lt.mp this]

end LeanClassics.LiouvilleOmegaMinus
