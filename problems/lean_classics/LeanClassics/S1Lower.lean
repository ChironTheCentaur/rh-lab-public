import LeanClassics.S1Blaschke
import LeanClassics.S1Fubini

/-!
# Littlewood's `S₁(T)`: `∫_{1/2}^{2} log ‖ζ(σ + iT)‖ dσ = O(log T)`

Upper bound: `‖ζ(σ + iT)‖ ≤ (20/3)(T + 3)` (zeta23's `zeta_growth_right_at`).

Lower bound: apply `log_norm_ge_of_blaschke` to `g(w) = ζ(2 + iT + 1.9 w)/ζ(2 + iT)` with
`r' = 0.79 < r = 0.84 < R = 0.95` (the segment `[1/2, 2] + iT` is `‖w‖ ≤ 1.5/1.9 < 0.79`), with
`‖g‖ ≤ 20(T + 6)` on `‖w‖ ≤ R` and the number of zeros `≤ log(20(T + 6))/log(R/r)` (`ZerosBound`).
Each zero contributes `∫ log|σ − p| dσ ≥ −2` for a point `p ∈ [1/2, 2]`.
-/

open Complex Real Set MeasureTheory Filter Metric ComplexConjugate
open Zeta23.RvM

noncomputable section

namespace LeanClassics.S1

lemma mul_log_sub_ge {t : ℝ} (ht : 0 ≤ t) : -1 ≤ t * Real.log t - t := by
  rcases ht.eq_or_lt with rfl | ht
  · simp
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr ht)
  rw [Real.log_inv] at h
  have h2 : t * (-Real.log t) ≤ t * (t⁻¹ - 1) := mul_le_mul_of_nonneg_left h ht.le
  rw [mul_sub, mul_inv_cancel₀ ht.ne'] at h2
  linarith

/-- `∫_{1/2}^{2} log |σ − p| dσ ≥ −2` for `p ∈ [1/2, 2]`. -/
lemma integral_log_sub_ge {p : ℝ} (hp : p ∈ Icc (1 / 2 : ℝ) 2) :
    -2 ≤ ∫ σ in (1 / 2 : ℝ)..2, Real.log (σ - p) := by
  rw [intervalIntegral.integral_comp_sub_right (fun x => Real.log x) p, integral_log]
  have hu : 0 ≤ 2 - p := by linarith [hp.2]
  have hv : 0 ≤ p - 1 / 2 := by linarith [hp.1]
  have e : (1 / 2 : ℝ) - p = -(p - 1 / 2) := by ring
  rw [e, Real.log_neg_eq_log]
  have h1 := mul_log_sub_ge hu
  have h2 := mul_log_sub_ge hv
  have e2 : -(p - 1 / 2) * Real.log (p - 1 / 2) = -((p - 1 / 2) * Real.log (p - 1 / 2)) := by ring
  rw [e2]
  linarith

lemma intervalIntegrable_log_sub (p a b : ℝ) :
    IntervalIntegrable (fun σ : ℝ => Real.log (σ - p)) volume a b :=
  (intervalIntegral.intervalIntegrable_log' (a := a - p) (b := b - p)).comp_sub_right p
    |>.mono_set (by simp)

/-- The projection of `b` onto `[lo, hi]` is at least as close to every point of `[lo, hi]`. -/
lemma abs_sub_proj_le {lo hi σ b : ℝ} (hlh : lo ≤ hi) (hσ : σ ∈ Icc lo hi) :
    |σ - max lo (min b hi)| ≤ |σ - b| := by
  obtain ⟨h1, h2⟩ := hσ
  rcases le_total b hi with hb | hb
  · rw [min_eq_left hb]
    rcases le_total lo b with hb' | hb'
    · rw [max_eq_right hb']
    · rw [max_eq_left hb', abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
      linarith
  · rw [min_eq_right hb, max_eq_right hlh, abs_of_nonpos (by linarith),
      abs_of_nonpos (by linarith)]
    linarith

lemma proj_mem {lo hi : ℝ} (hlh : lo ≤ hi) (b : ℝ) : max lo (min b hi) ∈ Icc lo hi :=
  ⟨le_max_left _ _, max_le hlh (min_le_right _ _)⟩

/-- Upper bound for `log ‖ζ‖` on the segment. -/
lemma log_norm_zeta_le {σ T : ℝ} (hσ : 1 / 2 ≤ σ) (hT : 2 ≤ T) :
    Real.log ‖riemannZeta (σ + T * I)‖ ≤ Real.log (20 / 3 * (T + 3)) := by
  set s : ℂ := σ + T * I with hs
  have hre : (0.15 : ℝ) ≤ s.re := by simp [hs]; linarith
  have him : s.im = T := by simp [hs]
  have h1 : 1 ≤ ‖s - 1‖ := by
    have := Complex.abs_im_le_norm (s - 1)
    rw [sub_im, him, one_im, sub_zero, abs_of_pos (by linarith)] at this
    linarith
  have hb := zeta_growth_right_at s hre h1
  rw [Real.rpow_one, him, abs_of_pos (by linarith)] at hb
  rcases eq_or_ne (riemannZeta s) 0 with h0 | h0
  · rw [h0, norm_zero, Real.log_zero]
    exact Real.log_nonneg (by nlinarith)
  · exact Real.log_le_log (norm_pos_iff.mpr h0) hb

/-- The constant of `log_norm_ge_of_blaschke` at `r' = 0.79`, `r = 0.84`. -/
def Kc : ℝ := 2 * 0.79 / (0.84 - 0.79)

/-- **Pointwise lower bound.** For `T ≥ 4` there are finitely many points `p ρ ∈ [1/2, 2]` with
weights `m ρ` of total mass `≤ log(20(T + 6))/log(0.95/0.84)` such that, off those points and the
zeros, `log ‖ζ(σ + iT)‖ ≥ ∑ m ρ (log |σ − p ρ| − log 3.8) − (Kc (log(20(T + 6)) + 1) + log 3)`. -/
theorem lower_pointwise {T : ℝ} (hT : 4 ≤ T) :
    ∃ (Z : Finset ℂ) (m : ℂ → ℕ) (p : ℂ → ℝ),
      (∑ ρ ∈ Z, (m ρ : ℝ)) ≤ Real.log (20 * (T + 6)) / Real.log (0.95 / 0.84) ∧
      (∀ ρ ∈ Z, p ρ ∈ Icc (1 / 2 : ℝ) 2) ∧
      ∀ σ ∈ Icc (1 / 2 : ℝ) 2, riemannZeta (σ + T * I) ≠ 0 → (∀ ρ ∈ Z, σ ≠ p ρ) →
        ∑ ρ ∈ Z, (m ρ : ℝ) * (Real.log (σ - p ρ) - Real.log 3.8)
          - (Kc * (Real.log (20 * (T + 6)) + 1) + Real.log 3)
          ≤ Real.log ‖riemannZeta (σ + T * I)‖ := by
  set r' : ℝ := 0.79 with hr'
  set r : ℝ := 0.84 with hr
  set R : ℝ := 0.95 with hR
  set c₀ : ℂ := 2 + T * I with hc₀
  set κ : ℂ := ((19 / 10 : ℝ) : ℂ) with hκ
  have hκ0 : κ ≠ 0 := by simp [hκ]
  have hnormκ : ‖κ‖ = 1.9 := by simp [hκ]; norm_num
  have hζc₀ : (1 / 3 : ℝ) ≤ ‖riemannZeta c₀‖ := by simpa [hc₀] using zeta_lower_bound_two T
  have hζc₀ne : riemannZeta c₀ ≠ 0 := by
    intro h; rw [h, norm_zero] at hζc₀; norm_num at hζc₀
  set u : ℂ := (riemannZeta c₀)⁻¹ with hu
  have hu0 : u ≠ 0 := inv_ne_zero hζc₀ne
  set g : ℂ → ℂ := gfun c₀ κ u with hg
  have hc₀1 : |T| ≤ ‖c₀ - 1‖ := by
    have : (c₀ - 1).im = T := by simp [hc₀]
    rw [← this]; exact Complex.abs_im_le_norm _
  have hTabs : |T| = T := abs_of_pos (by linarith)
  have hdist : ∀ z : ℂ, ‖z‖ ≤ 1 → T - 1.9 * ‖z‖ ≤ ‖c₀ + κ * z - 1‖ := by
    intro z hz
    have h1 : ‖c₀ - 1‖ - ‖κ * z‖ ≤ ‖c₀ + κ * z - 1‖ := by
      have := norm_sub_norm_le (c₀ - 1) (-(κ * z))
      rw [norm_neg] at this
      have e : c₀ - 1 - -(κ * z) = c₀ + κ * z - 1 := by ring
      rw [e] at this; linarith
    rw [norm_mul, hnormκ] at h1; linarith
  have hne1 : ∀ z : ℂ, ‖z‖ ≤ 1 → c₀ + κ * z ≠ 1 := by
    intro z hz h
    have := hdist z hz
    rw [h, sub_self, norm_zero] at this
    nlinarith
  have hfAnalytic : AnalyticOnNhd ℂ g (closedBall (0 : ℂ) 1) := by
    intro z hz
    rw [mem_closedBall, dist_zero_right] at hz
    exact gfun_analyticAt (hne1 z hz)
  have hg0 : g 0 = 1 := by simp [hg, gfun, hu, hζc₀ne]
  have hfin : (SetOfZeros 1 g).Finite := by
    have hK := riemannZeta_zeros_finite_of_isCompact (isCompact_closedBall c₀ (1.9 : ℝ))
    refine (hK.image fun ρ => (ρ - c₀) / κ).subset ?_
    rintro z ⟨hz, hgz⟩
    refine ⟨c₀ + κ * z, ⟨?_, hne1 z hz, ?_⟩, ?_⟩
    · rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_mul, hnormκ]
      nlinarith [norm_nonneg z]
    · simpa [hg, gfun, hu0] using hgz
    · show (c₀ + κ * z - c₀) / κ = z
      rw [add_sub_cancel_left, mul_div_cancel_left₀ _ hκ0]
  set B : ℝ := 20 * (T + 6) with hB
  have hfz : ∀ z : ℂ, ‖z‖ ≤ R → ‖g z‖ ≤ B := by
    intro z hz
    have hz1 : ‖z‖ ≤ 1 := hz.trans (by norm_num [hR])
    set s : ℂ := c₀ + κ * z with hs
    have hsre : (0.15 : ℝ) ≤ s.re := by
      have : s.re = 2 + 1.9 * z.re := by norm_num [hs, hc₀, hκ]
      rw [this]
      obtain ⟨h1, -⟩ := abs_le.mp ((abs_re_le_norm z).trans hz)
      rw [hR] at h1; nlinarith
    have hs1 : 1 ≤ ‖s - 1‖ := by have := hdist z hz1; rw [hR] at hz; nlinarith
    have hsim : |s.im| + 3 ≤ T + 6 := by
      have : s.im = T + 1.9 * z.im := by norm_num [hs, hc₀, hκ]
      rw [this]
      have hzi := (abs_im_le_norm z).trans hz; rw [hR] at hzi
      have h1 := abs_add_le T (1.9 * z.im)
      have h2 : |1.9 * z.im| ≤ 1.9 * 0.95 := by
        rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 1.9)]; nlinarith
      rw [hTabs] at h1
      linarith
    have h1 := zeta_growth_right_at s hsre hs1
    rw [Real.rpow_one] at h1
    have hnu : ‖u‖ ≤ 3 := by
      rw [hu, norm_inv]; rw [inv_le_comm₀ (by positivity) (by norm_num)]; linarith
    calc ‖g z‖ = ‖riemannZeta s‖ * ‖u‖ := by simp [hg, gfun, hs]
      _ ≤ (20 / 3 * (T + 6)) * 3 := by
          apply mul_le_mul (h1.trans (by nlinarith)) hnu (norm_nonneg _)
          positivity
      _ = B := by rw [hB]; ring
  have hZB := ZerosBound (B := B) (r := r) (R := R) (by norm_num [hr]) (by norm_num [hr])
    (by norm_num [hr, hR]) (by norm_num [hR]) hfAnalytic hg0 hfin hfz
  set Z := (finiteSetOfZeros_mono (by norm_num [hr] : r < 1) hfin).toFinset with hZ
  refine ⟨Z, analyticOrderNatAt g, fun ρ => max (1 / 2) (min (2 + 1.9 * ρ.re) 2), ?_, ?_, ?_⟩
  · have := hZB
    rw [one_div_mul_eq_div] at this
    exact_mod_cast this
  · intro ρ _; exact proj_mem (by norm_num) _
  intro σ hσ hzσ hσp
  -- the point w = (σ − 2)/1.9
  set w : ℂ := (((σ - 2) / 1.9 : ℝ) : ℂ) with hw
  have hwn : ‖w‖ ≤ r' := by
    rw [hw, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos (by norm_num : (0:ℝ) < 1.9),
      div_le_iff₀ (by norm_num), abs_le]
    obtain ⟨h1, h2⟩ := hσ
    constructor <;> nlinarith
  have hcw : c₀ + κ * w = σ + T * I := by
    rw [hc₀, hκ, hw]; push_cast; ring
  have hgw : g w = riemannZeta (σ + T * I) * u := by simp only [hg, gfun, hcw]
  have hgw0 : g w ≠ 0 := by rw [hgw]; exact mul_ne_zero hzσ hu0
  have hL := log_norm_ge_of_blaschke (r' := r') (r := r) (R := R) (by norm_num [hr'])
    (by norm_num [hr', hr]) (by norm_num [hr, hR]) (by norm_num [hR]) hfAnalytic hg0 hfin hfz
    hwn hgw0
  -- log ‖g w‖ = log ‖ζ(σ + iT)‖ + log ‖u‖, and log ‖u‖ ≤ log 3
  have hlogg : Real.log ‖g w‖ = Real.log ‖riemannZeta (σ + T * I)‖ + Real.log ‖u‖ := by
    rw [hgw, norm_mul, Real.log_mul (norm_ne_zero_iff.mpr hzσ) (norm_ne_zero_iff.mpr hu0)]
  have hlogu : Real.log ‖u‖ ≤ Real.log 3 := by
    apply Real.log_le_log (norm_pos_iff.mpr hu0)
    rw [hu, norm_inv]; rw [inv_le_comm₀ (by positivity) (by norm_num)]; linarith
  -- each zero term
  have hterm : ∀ ρ ∈ Z, (analyticOrderNatAt g ρ : ℝ) *
      (Real.log (σ - max (1 / 2) (min (2 + 1.9 * ρ.re) 2)) - Real.log 3.8) ≤
      (analyticOrderNatAt g ρ : ℝ) * (Real.log ‖w - ρ‖ - Real.log 2) := by
    intro ρ hρ
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    set q := max (1 / 2) (min (2 + 1.9 * ρ.re) 2) with hq
    have hσq : σ - q ≠ 0 := sub_ne_zero.mpr (hσp ρ hρ)
    have hproj : |σ - q| ≤ |σ - (2 + 1.9 * ρ.re)| := abs_sub_proj_le (by norm_num) hσ
    have hre : |σ - (2 + 1.9 * ρ.re)| ≤ 1.9 * ‖w - ρ‖ := by
      have e : σ - (2 + 1.9 * ρ.re) = (κ * (w - ρ)).re := by
        rw [hκ, Complex.re_ofReal_mul, sub_re, hw, Complex.ofReal_re]; ring
      rw [e]
      refine (abs_re_le_norm _).trans ?_
      rw [norm_mul, hnormκ]
    have hpos : 0 < |σ - q| := abs_pos.mpr hσq
    have h1 : Real.log (σ - q) ≤ Real.log (1.9 * ‖w - ρ‖) := by
      rw [← Real.log_abs]
      exact Real.log_le_log hpos (hproj.trans hre)
    have hwρ : 0 < ‖w - ρ‖ := by
      have : 0 < 1.9 * ‖w - ρ‖ := hpos.trans_le (hproj.trans hre)
      linarith
    rw [Real.log_mul (by norm_num) hwρ.ne'] at h1
    have h38 : Real.log 3.8 = Real.log 1.9 + Real.log 2 := by
      rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
    rw [h38]
    linarith
  have hsum := Finset.sum_le_sum hterm
  have hK : 2 * (Real.log B + 1) * r' / (r - r') = Kc * (Real.log (20 * (T + 6)) + 1) := by
    rw [hB, Kc, hr', hr]; ring
  have hL' : ∑ ρ ∈ Z, (analyticOrderNatAt g ρ : ℝ) * (Real.log ‖w - ρ‖ - Real.log 2)
      - Kc * (Real.log (20 * (T + 6)) + 1) ≤ Real.log ‖g w‖ := by
    rw [← hK]; exact hL
  linarith

/-- Integrating the pointwise lower bound. -/
lemma integral_lower_ge {Z : Finset ℂ} {m : ℂ → ℕ} {p : ℂ → ℝ}
    (hp : ∀ ρ ∈ Z, p ρ ∈ Icc (1 / 2 : ℝ) 2) (D : ℝ) :
    IntervalIntegrable (fun σ : ℝ => ∑ ρ ∈ Z, (m ρ : ℝ) * (Real.log (σ - p ρ) - Real.log 3.8) - D)
      volume (1 / 2) 2 ∧
    -(2 + 3 / 2 * Real.log 3.8) * (∑ ρ ∈ Z, (m ρ : ℝ)) - 3 / 2 * D ≤
      ∫ σ in (1 / 2 : ℝ)..2, (∑ ρ ∈ Z, (m ρ : ℝ) * (Real.log (σ - p ρ) - Real.log 3.8) - D) := by
  have hi : ∀ ρ ∈ Z, IntervalIntegrable
      (fun σ : ℝ => (m ρ : ℝ) * (Real.log (σ - p ρ) - Real.log 3.8)) volume (1 / 2) 2 :=
    fun ρ _ => ((intervalIntegrable_log_sub _ _ _).sub intervalIntegrable_const).const_mul _
  have hsum : IntervalIntegrable
      (fun σ : ℝ => ∑ ρ ∈ Z, (m ρ : ℝ) * (Real.log (σ - p ρ) - Real.log 3.8)) volume (1 / 2) 2 := by
    simpa only [Finset.sum_fn] using IntervalIntegrable.sum Z hi
  refine ⟨hsum.sub intervalIntegrable_const, ?_⟩
  rw [intervalIntegral.integral_sub hsum intervalIntegrable_const,
    intervalIntegral.integral_finset_sum hi, intervalIntegral.integral_const, smul_eq_mul]
  have hterm : ∀ ρ ∈ Z, (m ρ : ℝ) * (-(2 + 3 / 2 * Real.log 3.8)) ≤
      ∫ σ in (1 / 2 : ℝ)..2, (m ρ : ℝ) * (Real.log (σ - p ρ) - Real.log 3.8) := by
    intro ρ hρ
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub (intervalIntegrable_log_sub _ _ _) intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    have := integral_log_sub_ge (hp ρ hρ)
    linarith
  have h1 := Finset.sum_le_sum hterm
  rw [← Finset.sum_mul] at h1
  have e : (2 : ℝ) - 1 / 2 = 3 / 2 := by norm_num
  rw [e]
  linarith

lemma continuous_zeta_horizontal {T : ℝ} (hT : T ≠ 0) :
    Continuous (fun σ : ℝ => riemannZeta (σ + T * I)) := by
  rw [continuous_iff_continuousAt]
  intro σ
  have hs1 : (σ : ℂ) + T * I ≠ 1 := by
    intro h; have := congrArg Complex.im h; simp at this; exact hT this
  exact ContinuousAt.comp (g := riemannZeta) (f := fun σ : ℝ => (σ : ℂ) + T * I) (x := σ)
    (differentiableAt_riemannZeta hs1).continuousAt (by fun_prop)

/-- The zeros on the horizontal segment `[1/2, 2] + iT` have finitely many real parts. -/
lemma finite_zeros_horizontal (T : ℝ) :
    {σ : ℝ | σ ∈ Icc (1 / 2 : ℝ) 2 ∧ (σ : ℂ) + T * I ≠ 1 ∧ riemannZeta (σ + T * I) = 0}.Finite := by
  have hK : IsCompact (Icc (1 / 2 : ℝ) 2 ×ℂ Icc T T) := isCompact_Icc.reProdIm isCompact_Icc
  refine ((riemannZeta_zeros_finite_of_isCompact hK).image Complex.re).subset ?_
  rintro σ ⟨hσ, h1, h0⟩
  refine ⟨σ + T * I, ⟨?_, h1, h0⟩, by simp⟩
  rw [mem_reProdIm]; simpa using hσ

/-- **`∫_{1/2}^{2} log ‖ζ(σ + iT)‖ dσ = O(log T)`**, with integrability. -/
theorem integral_log_norm_zeta_bound : ∃ C : ℝ, ∀ T : ℝ, 26 ≤ T →
    IntervalIntegrable (fun σ : ℝ => Real.log ‖riemannZeta (σ + T * I)‖) volume (1 / 2) 2 ∧
    |∫ σ in (1 / 2 : ℝ)..2, Real.log ‖riemannZeta (σ + T * I)‖| ≤ C * Real.log T := by
  set cR : ℝ := Real.log (0.95 / 0.84) with hcR
  have hcR0 : 0 < cR := Real.log_pos (by norm_num)
  have hl38 : 0 < Real.log 3.8 := Real.log_pos (by norm_num)
  have hl3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hKc : 0 < Kc := by norm_num [Kc]
  set C₁ : ℝ := (2 + 3 / 2 * Real.log 3.8) * 2 / cR + 3 / 2 * Kc * 2 + 3 / 2 * (Kc + Real.log 3)
    with hC₁
  refine ⟨max C₁ 3, fun T hT => ?_⟩
  have hT0 : T ≠ 0 := by linarith
  have hlogT : 1 ≤ Real.log T := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) (by have := Real.exp_one_lt_d9; linarith)
  have hlogB : Real.log (20 * (T + 6)) ≤ 2 * Real.log T := by
    rw [← Real.log_rpow (by linarith), Real.rpow_two]
    exact Real.log_le_log (by positivity) (by nlinarith)
  have hlogU : Real.log (20 / 3 * (T + 3)) ≤ 2 * Real.log T := by
    rw [← Real.log_rpow (by linarith), Real.rpow_two]
    exact Real.log_le_log (by positivity) (by nlinarith)
  obtain ⟨Z, m, p, hN, hp, hpt⟩ := lower_pointwise (T := T) (by linarith)
  set D : ℝ := Kc * (Real.log (20 * (T + 6)) + 1) + Real.log 3 with hD
  obtain ⟨hLint, hLge⟩ := integral_lower_ge (m := m) hp D
  set f : ℝ → ℝ := fun σ => Real.log ‖riemannZeta (σ + T * I)‖ with hf
  -- the a.e. lower bound
  set E : Set ℝ := (p '' (Z : Set ℂ)) ∪
    {σ : ℝ | σ ∈ Icc (1 / 2 : ℝ) 2 ∧ (σ : ℂ) + T * I ≠ 1 ∧ riemannZeta (σ + T * I) = 0} with hE
  have hEfin : E.Finite := ((Z.finite_toSet).image p).union (finite_zeros_horizontal T)
  have hne1 : ∀ σ : ℝ, (σ : ℂ) + T * I ≠ 1 := by
    intro σ h; have := congrArg Complex.im h; simp at this; exact hT0 this
  have hae : ∀ᵐ σ ∂(volume.restrict (Icc (1 / 2 : ℝ) 2)),
      (∑ ρ ∈ Z, (m ρ : ℝ) * (Real.log (σ - p ρ) - Real.log 3.8) - D) ≤ f σ := by
    filter_upwards [ae_restrict_mem measurableSet_Icc,
      ae_restrict_of_ae (compl_mem_ae_iff.mpr (hEfin.measure_zero volume))] with σ hσ hσE
    refine hpt σ hσ (fun h0 => hσE (Or.inr ⟨hσ, hne1 σ, h0⟩)) (fun ρ hρ h => hσE (Or.inl ?_))
    exact ⟨ρ, hρ, h.symm⟩
  have hup : ∀ᵐ σ ∂(volume.restrict (Icc (1 / 2 : ℝ) 2)), f σ ≤ Real.log (20 / 3 * (T + 3)) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with σ hσ
    exact log_norm_zeta_le hσ.1 (by linarith)
  have hmeas : AEStronglyMeasurable f (volume.restrict (Icc (1 / 2 : ℝ) 2)) :=
    (Real.measurable_log.comp (continuous_zeta_horizontal hT0).norm.measurable).aestronglyMeasurable
  have hfint : IntervalIntegrable f volume (1 / 2) 2 := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)]
    exact integrable_of_le_of_le hmeas hae hup
      ((intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)).mp hLint)
      (integrable_const _)
  refine ⟨hfint, ?_⟩
  have hlo := intervalIntegral.integral_mono_ae_restrict (by norm_num) hLint hfint hae
  have hhi := intervalIntegral.integral_mono_ae_restrict (by norm_num) hfint
    (intervalIntegrable_const (c := Real.log (20 / 3 * (T + 3)))) hup
  rw [intervalIntegral.integral_const, smul_eq_mul] at hhi
  have hNle : (∑ ρ ∈ Z, (m ρ : ℝ)) ≤ 2 * Real.log T / cR :=
    hN.trans (div_le_div_of_nonneg_right hlogB hcR0.le)
  have hN0 : 0 ≤ ∑ ρ ∈ Z, (m ρ : ℝ) := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  rw [abs_le]
  constructor
  · -- lower
    have h1 : (2 + 3 / 2 * Real.log 3.8) * (∑ ρ ∈ Z, (m ρ : ℝ)) ≤
        (2 + 3 / 2 * Real.log 3.8) * (2 * Real.log T / cR) :=
      mul_le_mul_of_nonneg_left hNle (by positivity)
    have h2 : D ≤ Kc * (2 * Real.log T) + (Kc + Real.log 3) * Real.log T := by
      rw [hD]; nlinarith
    have h3 : C₁ * Real.log T ≤ max C₁ 3 * Real.log T :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)
    have e : C₁ * Real.log T = (2 + 3 / 2 * Real.log 3.8) * (2 * Real.log T / cR)
        + 3 / 2 * (Kc * (2 * Real.log T) + (Kc + Real.log 3) * Real.log T) := by
      rw [hC₁]; field_simp; ring
    nlinarith
  · -- upper
    have h3 : 3 * Real.log T ≤ max C₁ 3 * Real.log T :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith)
    have e : (2 : ℝ) - 1 / 2 = 3 / 2 := by norm_num
    rw [e] at hhi
    linarith

end LeanClassics.S1
