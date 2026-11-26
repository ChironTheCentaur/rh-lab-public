import Littlewood.Linear
import Littlewood.ZeroFree

/-!
# Littlewood's lemma (log form)

`Littlewood.littlewood`: if `f` is analytic on a neighbourhood of `R = [a, b] × [c, d]` and has no
zero on the boundary of `R`, then

  lhs f a b c d = 2π · ∑ᶠ ρ, (divisor f R ρ) · (Re ρ − a),

the sum running over the zeros of `f` in `R`, counted with multiplicity (Mathlib's
`MeromorphicOn.divisor`).
-/

open Complex Set MeasureTheory intervalIntegral Metric Topology Filter

open scoped Interval

namespace Littlewood

/-- `z` lies on the boundary of the rectangle `[a, b] × [c, d]`. -/
def OnEdge (a b c d : ℝ) (z : ℂ) : Prop :=
  z ∈ Icc a b ×ℂ Icc c d ∧ (z.re = a ∨ z.re = b ∨ z.im = c ∨ z.im = d)

/-- `f` is analytic and zero-free at every boundary point of the rectangle. -/
def EdgeGood (f : ℂ → ℂ) (a b c d : ℝ) : Prop :=
  ∀ z, OnEdge a b c d z → AnalyticAt ℂ f z ∧ f z ≠ 0

variable {a b c d : ℝ}

lemma onEdge_left (hab : a ≤ b) (hcd : c ≤ d) {t : ℝ} (ht : t ∈ [[c, d]]) :
    OnEdge a b c d ((a : ℂ) + t * I) := by
  rw [uIcc_of_le hcd] at ht; simp [OnEdge, mem_reProdIm, hab, ht]

lemma onEdge_right (hab : a ≤ b) (hcd : c ≤ d) {t : ℝ} (ht : t ∈ [[c, d]]) :
    OnEdge a b c d ((b : ℂ) + t * I) := by
  rw [uIcc_of_le hcd] at ht; simp [OnEdge, mem_reProdIm, hab, ht]

lemma onEdge_bot (hab : a ≤ b) (hcd : c ≤ d) {x : ℝ} (hx : x ∈ [[a, b]]) :
    OnEdge a b c d ((x : ℂ) + c * I) := by
  rw [uIcc_of_le hab] at hx; simp [OnEdge, mem_reProdIm, hcd, hx]

lemma onEdge_top (hab : a ≤ b) (hcd : c ≤ d) {x : ℝ} (hx : x ∈ [[a, b]]) :
    OnEdge a b c d ((x : ℂ) + d * I) := by
  rw [uIcc_of_le hab] at hx; simp [OnEdge, mem_reProdIm, hcd, hx]

lemma continuousAt_log_norm {f : ℂ → ℂ} {z : ℂ} (hf : AnalyticAt ℂ f z) (h0 : f z ≠ 0) :
    ContinuousAt (fun w => Real.log ‖f w‖) z :=
  hf.continuousAt.norm.log (norm_ne_zero_iff.2 h0)

lemma continuousAt_logDeriv {f : ℂ → ℂ} {z : ℂ} (hf : AnalyticAt ℂ f z) (h0 : f z ≠ 0) :
    ContinuousAt (logDeriv f) z := by
  have : logDeriv f = fun w => deriv f w / f w := rfl
  rw [this]
  exact hf.deriv.continuousAt.div hf.continuousAt h0

/-- Interval integral of a weighted finite linear combination, given continuity of each piece. -/
lemma integral_lin {ι : Type*} (S : Finset ι) (n : ι → ℝ) {u v : ℝ} (w : ℝ → ℝ)
    (hw : Continuous w) (Φ : ι → ℝ → ℝ) (Φ₀ Ψ : ℝ → ℝ)
    (hΦ : ∀ i ∈ S, ContinuousOn (Φ i) [[u, v]]) (hΦ₀ : ContinuousOn Φ₀ [[u, v]])
    (h : ∀ t ∈ [[u, v]], Ψ t = ∑ i ∈ S, n i * Φ i t + Φ₀ t) :
    ∫ t in u..v, w t * Ψ t = ∑ i ∈ S, n i * (∫ t in u..v, w t * Φ i t) + ∫ t in u..v, w t * Φ₀ t := by
  rw [integral_congr (g := fun t => ∑ i ∈ S, n i * (w t * Φ i t) + w t * Φ₀ t) (fun t ht => by
    simp only [h t ht, mul_add, Finset.mul_sum]; congr 1; exact Finset.sum_congr rfl fun i _ => by ring)]
  rw [intervalIntegral.integral_add, intervalIntegral.integral_finsetSum]
  · simp_rw [intervalIntegral.integral_const_mul]
  · intro i hi
    exact ((hw.continuousOn.mul (hΦ i hi)).intervalIntegrable).const_mul _
  · have := IntervalIntegrable.sum (μ := volume) (a := u) (b := v) S
      (f := fun i x => n i * (w x * Φ i x)) fun i hi =>
        ((hw.continuousOn.mul (hΦ i hi)).intervalIntegrable).const_mul _
    convert this using 1
    ext x; simp [Finset.sum_apply]
  · exact (hw.continuousOn.mul hΦ₀).intervalIntegrable

/-- `lhs` is linear in `(log ‖f‖, logDeriv f)` along the boundary. -/
theorem lhs_lin {ι : Type*} (S : Finset ι) (n : ι → ℝ) (F : ι → ℂ → ℂ) (g f : ℂ → ℂ)
    (hab : a ≤ b) (hcd : c ≤ d)
    (hF : ∀ i ∈ S, EdgeGood (F i) a b c d) (hg : EdgeGood g a b c d)
    (hlog : ∀ z, OnEdge a b c d z → Real.log ‖f z‖ = ∑ i ∈ S, n i * Real.log ‖F i z‖ + Real.log ‖g z‖)
    (hld : ∀ z, OnEdge a b c d z → logDeriv f z = ∑ i ∈ S, (n i : ℂ) * logDeriv (F i) z + logDeriv g z) :
    lhs f a b c d = ∑ i ∈ S, n i * lhs (F i) a b c d + lhs g a b c d := by
  -- continuity of the pieces along each edge
  have cL : ∀ (h : ℂ → ℂ), EdgeGood h a b c d → ∀ (γ : ℝ → ℂ), Continuous γ → ∀ (u v : ℝ),
      (∀ t ∈ [[u, v]], OnEdge a b c d (γ t)) → ContinuousOn (fun t => Real.log ‖h (γ t)‖) [[u, v]] :=
    fun h hh γ hγ u v hγe t ht => ((continuousAt_log_norm (hh _ (hγe t ht)).1
      (hh _ (hγe t ht)).2).comp hγ.continuousAt).continuousWithinAt
  have cD : ∀ (h : ℂ → ℂ), EdgeGood h a b c d → ∀ (γ : ℝ → ℂ), Continuous γ → ∀ (u v : ℝ),
      (∀ t ∈ [[u, v]], OnEdge a b c d (γ t)) → ContinuousOn (fun t => logDeriv h (γ t)) [[u, v]] :=
    fun h hh γ hγ u v hγe t ht => ((continuousAt_logDeriv (hh _ (hγe t ht)).1
      (hh _ (hγe t ht)).2).comp hγ.continuousAt).continuousWithinAt
  have hre : ∀ z, OnEdge a b c d z →
      (logDeriv f z).re = ∑ i ∈ S, n i * (logDeriv (F i) z).re + (logDeriv g z).re := by
    intro z hz; rw [hld z hz]; simp [Complex.re_sum]
  have him : ∀ z, OnEdge a b c d z →
      (logDeriv f z).im = ∑ i ∈ S, n i * (logDeriv (F i) z).im + (logDeriv g z).im := by
    intro z hz; rw [hld z hz]; simp [Complex.im_sum]
  have g1 : Continuous fun _ : ℝ => (1 : ℝ) := continuous_const
  have gx : Continuous fun x : ℝ => x - a := by fun_prop
  have eL := fun t (ht : t ∈ [[c, d]]) => onEdge_left (a := a) (b := b) hab hcd ht
  have eR := fun t (ht : t ∈ [[c, d]]) => onEdge_right (a := a) (b := b) hab hcd ht
  have eB := fun x (hx : x ∈ [[a, b]]) => onEdge_bot (c := c) (d := d) hab hcd hx
  have eT := fun x (hx : x ∈ [[a, b]]) => onEdge_top (c := c) (d := d) hab hcd hx
  have cγL : Continuous fun t : ℝ => (a : ℂ) + t * I := by fun_prop
  have cγR : Continuous fun t : ℝ => (b : ℂ) + t * I := by fun_prop
  have cγB : Continuous fun x : ℝ => (x : ℂ) + c * I := by fun_prop
  have cγT : Continuous fun x : ℝ => (x : ℂ) + d * I := by fun_prop
  have i1 := integral_lin S n (u := c) (v := d) _ g1 (fun i t => Real.log ‖F i (a + t * I)‖)
    (fun t => Real.log ‖g (a + t * I)‖) (fun t => Real.log ‖f (a + t * I)‖)
    (fun i hi => cL _ (hF i hi) _ cγL c d eL) (cL _ hg _ cγL c d eL) (fun t ht => hlog _ (eL t ht))
  have i2 := integral_lin S n (u := c) (v := d) _ g1 (fun i t => Real.log ‖F i (b + t * I)‖)
    (fun t => Real.log ‖g (b + t * I)‖) (fun t => Real.log ‖f (b + t * I)‖)
    (fun i hi => cL _ (hF i hi) _ cγR c d eR) (cL _ hg _ cγR c d eR) (fun t ht => hlog _ (eR t ht))
  have i3 := integral_lin S n (u := c) (v := d) _ g1 (fun i t => (logDeriv (F i) (b + t * I)).re)
    (fun t => (logDeriv g (b + t * I)).re) (fun t => (logDeriv f (b + t * I)).re)
    (fun i hi => continuous_re.comp_continuousOn (cD _ (hF i hi) _ cγR c d eR))
    (continuous_re.comp_continuousOn (cD _ hg _ cγR c d eR)) (fun t ht => hre _ (eR t ht))
  have i4 := integral_lin S n (u := a) (v := b) _ gx (fun i x => (logDeriv (F i) (x + d * I)).im)
    (fun x => (logDeriv g (x + d * I)).im) (fun x => (logDeriv f (x + d * I)).im)
    (fun i hi => continuous_im.comp_continuousOn (cD _ (hF i hi) _ cγT a b eT))
    (continuous_im.comp_continuousOn (cD _ hg _ cγT a b eT)) (fun x hx => him _ (eT x hx))
  have i5 := integral_lin S n (u := a) (v := b) _ gx (fun i x => (logDeriv (F i) (x + c * I)).im)
    (fun x => (logDeriv g (x + c * I)).im) (fun x => (logDeriv f (x + c * I)).im)
    (fun i hi => continuous_im.comp_continuousOn (cD _ (hF i hi) _ cγB a b eB))
    (continuous_im.comp_continuousOn (cD _ hg _ cγB a b eB)) (fun x hx => him _ (eB x hx))
  simp only [one_mul] at i1 i2 i3
  have hsum : ∑ i ∈ S, n i * lhs (F i) a b c d =
      ∑ i ∈ S, n i * (∫ t in c..d, Real.log ‖F i (a + t * I)‖)
      - ∑ i ∈ S, n i * (∫ t in c..d, Real.log ‖F i (b + t * I)‖)
      + (b - a) * ∑ i ∈ S, n i * (∫ t in c..d, (logDeriv (F i) (b + t * I)).re)
      - ∑ i ∈ S, n i * (∫ x in a..b, (x - a) * (logDeriv (F i) (x + d * I)).im)
      + ∑ i ∈ S, n i * (∫ x in a..b, (x - a) * (logDeriv (F i) (x + c * I)).im) := by
    simp only [lhs, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hsum]
  simp only [lhs, i1, i2, i3, i4, i5]
  ring

end Littlewood
