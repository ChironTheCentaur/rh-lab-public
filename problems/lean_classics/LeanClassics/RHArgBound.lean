import LeanClassics.RHLogBound

/-!
# Under RH, `log ζ` varies by `O((log t)^{2 − 2σ + ε})` from `2 + it` to `σ + it`

`log_variation_of_riemannHypothesis`: under RH, for `1/2 < σ < 1` and `ε > 0` there are `C` and `T`
such that for every `t ≥ T` there is a continuous `L : [σ, 2] → ℂ` with `exp (L u) = ζ(u + it)`
and `|L σ − L 2| ≤ C (log t)^{2 − 2σ + ε}`. Any two continuous logarithms of `u ↦ ζ(u + it)` on
`[σ, 2]` differ by a constant (a standard fact, not proved here), so `L σ − L 2` does not depend
on the choice of `L`; its imaginary
part is the change of `arg ζ` along the segment, so with `|arg ζ(2 + it)| ≤ π` this is the bound on
`arg ζ(σ + it)` (defined by continuous variation from `2 + it`) that complements
`RHLogBound.zeta_exp_bound_of_riemannHypothesis` (the bound on `log |ζ|`), as in Titchmarsh,
*The Theory of the Riemann Zeta-Function*, §14.2.
`log_variation_uniform` is the same bound uniformly for `σ₀ ≤ σ ≤ 1`, any `σ₀ > 1/2`.

Proof. `RHLogBound`'s logarithm `J` of `B(z) = ζ(σ₁ + it + z)` (`J(0) = 0`, `J' = B'/B`) satisfies
`B = B(0) e^J` on its disc (`B e^{−J}` has derivative zero), so `L u = J(u − σ₁) + log B(0)` is a
continuous logarithm on `[σ, 2]`. Then `|L σ − L 2| ≤ |J(σ − σ₁)| + |J(2 − σ₁)| ≤ a^{1−θ} b^θ + a`
by three circles and the inner Borel–Carathéodory bound, and the constants are those of
`zeta_exp_bound_of_riemannHypothesis`.
-/

open Complex Real Set Filter Topology

noncomputable section

namespace LeanClassics.RHArgBound

open LeanClassics.RHLindelof (zeta_ne_zero_of_RH norm_zeta_le_of_re norm_zeta_sub_one_le
  norm_zeta_ge bc_bound three_circles)
open LeanClassics.RHLogBound (theta_le)

/-- The general bound: centre `σ₁ + it`, radii `r₁ = σ₁ − 1 − η`, `r₂ = σ₁ − σ`,
`r₃ = σ₁ − 1/2 − η`. -/
lemma log_variation_general (hRH : RiemannHypothesis) {σ₁ η σ : ℝ} (hσ₁ : 2 ≤ σ₁) (hη0 : 0 < η)
    (hη : η ≤ 1 / 4) (hσlo : 1 / 2 + η ≤ σ) (hσhi : σ ≤ 1 + η)
    {K : ℝ} (hK : 1 ≤ K)
    (hKb : ∀ s : ℂ, 1 / 2 ≤ s.re → 4 ≤ |s.im| → ‖riemannZeta s‖ ≤ K * |s.im|)
    {t : ℝ} (ht : σ₁ + 4 ≤ t) :
    let M₁ := Real.log (3 * ((∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ (1 + η / 2)) + 1))
    let a := 4 * M₁ * (σ₁ - 1 - η) / η
    let b := 4 * (σ₁ - 1 / 2 - η) * Real.log (6 * K * t) / η
    let θ := (Real.log (σ₁ - σ) - Real.log (σ₁ - 1 - η)) /
      (Real.log (σ₁ - 1 / 2 - η) - Real.log (σ₁ - 1 - η))
    ∃ L : ℝ → ℂ, ContinuousOn L (Icc σ 2) ∧
      (∀ u ∈ Icc σ 2, Complex.exp (L u) = riemannZeta ((u : ℂ) + t * I)) ∧
      ‖L σ - L 2‖ ≤ a ^ (1 - θ) * b ^ θ + a := by
  intro M₁ a b θ
  set c : ℂ := σ₁ + t * I with hc
  set B : ℂ → ℂ := fun z => riemannZeta (c + z) with hB
  set R : ℝ := σ₁ - 1 / 2 - η / 4 with hR
  have hre : ∀ z : ℂ, (c + z).re = σ₁ + z.re := fun z => by simp [hc]
  have him : ∀ z : ℂ, (c + z).im = t + z.im := fun z => by simp [hc]
  have hzre : ∀ z : ℂ, -‖z‖ ≤ z.re := fun z => by
    linarith [neg_abs_le z.re, Complex.abs_re_le_norm z]
  have hzim : ∀ z : ℂ, |z.im| ≤ ‖z‖ := Complex.abs_im_le_norm
  have hne1 : ∀ z : ℂ, ‖z‖ ≤ σ₁ → c + z ≠ 1 := by
    intro z hz h
    have h' := congrArg Complex.im h
    rw [him] at h'
    simp only [Complex.one_im] at h'
    have := (abs_le.mp ((hzim z).trans hz)).1
    linarith
  have hBan : AnalyticOnNhd ℂ B (Metric.closedBall 0 R) := by
    intro z hz
    have hzR : ‖z‖ ≤ R := mem_closedBall_zero_iff.mp hz
    have hU : {w : ℂ | c + w ≠ 1} ∈ 𝓝 z :=
      (isOpen_ne_fun (continuous_const.add continuous_id) continuous_const).mem_nhds
        (hne1 z (by linarith))
    refine DifferentiableOn.analyticAt (s := {w : ℂ | c + w ≠ 1}) (fun w hw => ?_) hU
    exact ((differentiableAt_riemannZeta hw).comp w
      ((differentiableAt_const c).add differentiableAt_id)).differentiableWithinAt
  have hBne : ∀ z ∈ Metric.closedBall (0 : ℂ) R, B z ≠ 0 := by
    intro z hz
    have hzR : ‖z‖ ≤ R := mem_closedBall_zero_iff.mp hz
    refine zeta_ne_zero_of_RH hRH ?_ (hne1 z (by linarith))
    rw [hre]; linarith [hzre z]
  obtain ⟨J, hJan, hJ0, hJder, hJre⟩ := LogOfAnalyticFunction (r := σ₁ - 1 / 2 - η / 2)
    (by linarith) (by linarith) hBan hBne
  have hJd : DifferentiableOn ℂ J (Metric.ball 0 R) := hJan.differentiableOn
  have hB0re : (2 : ℝ) ≤ (c + 0).re := by rw [hre]; simp; linarith
  have hB0lo : 1 / 3 ≤ ‖B 0‖ := norm_zeta_ge hB0re
  have hB0hi : ‖B 0‖ ≤ 2 := by
    have h1 := norm_zeta_sub_one_le hB0re
    have hpi : Real.pi ^ 2 < 10 := by nlinarith [Real.pi_lt_d2, Real.pi_pos]
    have h2 := norm_le_norm_sub_add (B 0) 1
    rw [norm_one] at h2
    have : ‖B 0 - 1‖ ≤ Real.pi ^ 2 / 6 - 1 := h1
    linarith
  have hReJ : ∀ z ∈ Metric.ball (0 : ℂ) R, ∀ U : ℝ, 0 < U → ‖B z‖ ≤ U →
      (J z).re ≤ Real.log (3 * U) := by
    intro z hz U hU hBz
    rw [← hJre z hz]
    have hBz0 : 0 < ‖B z‖ := norm_pos_iff.mpr (hBne z (Metric.ball_subset_closedBall hz))
    have hB00 : 0 < ‖B 0‖ := by linarith
    rw [← Real.log_div hBz0.ne' hB00.ne']
    apply Real.log_le_log (div_pos hBz0 hB00)
    rw [div_le_iff₀ hB00]
    nlinarith [mul_le_mul_of_nonneg_left hB0lo (by linarith : (0 : ℝ) ≤ 3 * U)]
  -- inner circle
  set Zη : ℝ := ∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ (1 + η / 2) with hZη
  have hZη0 : 0 ≤ Zη := tsum_nonneg fun n => by positivity
  have hM₁pos : 0 < M₁ := Real.log_pos (by linarith)
  have hmaps₁ : ∀ w ∈ Metric.ball (0 : ℂ) (σ₁ - 1 - η / 2), (J w).re ≤ M₁ := by
    intro w hw
    have hw' : ‖w‖ < σ₁ - 1 - η / 2 := mem_ball_zero_iff.mp hw
    refine hReJ w (Metric.ball_subset_ball (by linarith) hw) (Zη + 1) (by linarith) ?_
    exact (norm_zeta_le_of_re (σ₀ := 1 + η / 2) (s := c + w) (by linarith)
      (by rw [hre]; linarith [hzre w])).trans (le_add_of_nonneg_right zero_le_one)
  have hinner : ∀ z : ℂ, ‖z‖ ≤ σ₁ - 1 - η → ‖J z‖ ≤ a := by
    intro z hz
    have := bc_bound (J := J) (R := σ₁ - 1 - η / 2) (r := σ₁ - 1 - η) hM₁pos
      (hJd.mono (Metric.ball_subset_ball (by linarith))) hmaps₁ hJ0 (by linarith) (by linarith) hz
    have e : 2 * M₁ * (σ₁ - 1 - η) / (σ₁ - 1 - η / 2 - (σ₁ - 1 - η)) = a := by
      rw [show σ₁ - 1 - η / 2 - (σ₁ - 1 - η) = η / 2 by ring]; simp only [a]; field_simp; ring
    linarith
  -- outer circle
  set M₃ : ℝ := Real.log (6 * K * t) with hM₃
  have hM₃pos : 0 < M₃ := Real.log_pos (by nlinarith)
  have hmaps₃ : ∀ w ∈ Metric.ball (0 : ℂ) (σ₁ - 1 / 2 - η / 2), (J w).re ≤ M₃ := by
    intro w hw
    have hw' : ‖w‖ < σ₁ - 1 / 2 - η / 2 := mem_ball_zero_iff.mp hw
    have h6 : 6 * K * t = 3 * (2 * K * t) := by ring
    rw [hM₃, h6]
    have ht0 : 0 < t := by linarith
    refine hReJ w (Metric.ball_subset_ball (by linarith) hw) _ (by positivity) ?_
    have hi := abs_le.mp ((hzim w).trans hw'.le)
    have hsim : 4 ≤ |(c + w).im| := by rw [him, abs_of_pos (by linarith)]; linarith
    refine (hKb (c + w) (by rw [hre]; linarith [hzre w]) hsim).trans ?_
    rw [him, abs_of_pos (by linarith)]
    nlinarith [mul_le_mul_of_nonneg_left (show w.im ≤ t by linarith) (by linarith : (0 : ℝ) ≤ K)]
  have houter : ∀ z : ℂ, ‖z‖ ≤ σ₁ - 1 / 2 - η → ‖J z‖ ≤ b := by
    intro z hz
    have := bc_bound (J := J) (R := σ₁ - 1 / 2 - η / 2) (r := σ₁ - 1 / 2 - η) hM₃pos
      (hJd.mono (Metric.ball_subset_ball (by linarith))) hmaps₃ hJ0 (by linarith) (by linarith) hz
    have e : 2 * M₃ * (σ₁ - 1 / 2 - η) / (σ₁ - 1 / 2 - η / 2 - (σ₁ - 1 / 2 - η)) = b := by
      rw [show σ₁ - 1 / 2 - η / 2 - (σ₁ - 1 / 2 - η) = η / 2 by ring]
      simp only [b, hM₃]; field_simp; ring
    linarith
  -- `B = B(0) e^J` on `|z| < r₄ = σ₁ − 1/2 − η/2`
  set r₄ : ℝ := σ₁ - 1 / 2 - η / 2 with hr₄
  have hexpJ : ∀ z ∈ Metric.ball (0 : ℂ) r₄, B z = B 0 * Complex.exp (J z) := by
    have hBd : DifferentiableOn ℂ B (Metric.ball 0 r₄) := fun z hz =>
      (hBan z (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith) hz))
        ).differentiableAt.differentiableWithinAt
    have hJd4 : DifferentiableOn ℂ J (Metric.ball 0 r₄) :=
      hJd.mono (Metric.ball_subset_ball (by linarith))
    have hfd : DifferentiableOn ℂ (fun z => B z * Complex.exp (-J z)) (Metric.ball 0 r₄) :=
      hBd.mul (hJd4.neg.cexp)
    have hf' : (Metric.ball (0 : ℂ) r₄).EqOn (deriv fun z => B z * Complex.exp (-J z)) 0 := by
      intro z hz
      have hB1 : HasDerivAt B (deriv B z) z :=
        (hBd.differentiableAt (Metric.isOpen_ball.mem_nhds hz)).hasDerivAt
      have hJ1 : HasDerivAt J (deriv J z) z :=
        (hJd4.differentiableAt (Metric.isOpen_ball.mem_nhds hz)).hasDerivAt
      have hd : HasDerivAt (fun z => B z * Complex.exp (-J z))
          (deriv B z * Complex.exp (-J z) + B z * (Complex.exp (-J z) * -deriv J z)) z :=
        hB1.mul hJ1.neg.cexp
      rw [hd.deriv, hJder z (Metric.ball_subset_closedBall hz)]
      have hBz : B z ≠ 0 := hBne z (Metric.closedBall_subset_closedBall (by linarith)
        (Metric.ball_subset_closedBall hz))
      simp only [Pi.zero_apply]
      field_simp
      ring
    intro z hz
    have h := Metric.isOpen_ball.is_const_of_deriv_eq_zero (convex_ball (0 : ℂ) r₄).isPreconnected
      hfd hf' hz (Metric.mem_ball_self (by linarith))
    simp only [hJ0, neg_zero, Complex.exp_zero, mul_one] at h
    calc B z = B z * Complex.exp (-J z) * Complex.exp (J z) := by
          rw [mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
      _ = B 0 * Complex.exp (J z) := by rw [h]
  -- the logarithm along the segment
  have hseg : ∀ u : ℝ, u ≤ σ₁ → ‖((u : ℂ) - σ₁)‖ = σ₁ - u := by
    intro u hu
    rw [show (u : ℂ) - σ₁ = ((u - σ₁ : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonpos (by linarith)]
    ring
  have hsegb : ∀ u ∈ Icc σ 2, (u : ℂ) - σ₁ ∈ Metric.ball (0 : ℂ) r₄ := by
    intro u hu
    rw [mem_ball_zero_iff, hseg u (by linarith [hu.2])]
    linarith [hu.1]
  refine ⟨fun u => J ((u : ℂ) - σ₁) + Complex.log (B 0), ?_, ?_, ?_⟩
  · refine ContinuousOn.add ?_ continuousOn_const
    refine (hJd.continuousOn.mono (Metric.ball_subset_ball (show r₄ ≤ R by linarith))).comp
      (by fun_prop) ?_
    intro u hu
    exact hsegb u hu
  · intro u hu
    have hB0 : B 0 ≠ 0 := hBne 0 (Metric.mem_closedBall_self (by linarith))
    simp only
    rw [Complex.exp_add, Complex.exp_log hB0, mul_comm, ← hexpJ _ (hsegb u hu)]
    simp only [hB, hc]
    congr 1
    ring
  · simp only [add_sub_add_right_eq_sub]
    have h2 : ‖J ((2 : ℝ) - σ₁ : ℂ)‖ ≤ a := by
      refine hinner _ ?_
      have := hseg 2 hσ₁
      push_cast at this ⊢
      rw [this]; linarith
    have hσz : (σ : ℂ) - σ₁ = -(((σ₁ - σ : ℝ)) : ℂ) := by push_cast; ring
    have hr2 : ‖(σ : ℂ) - σ₁‖ = σ₁ - σ := hseg σ (by linarith)
    have h3c := three_circles (J := J) (R := R) (r₁ := σ₁ - 1 - η) (r₂ := σ₁ - σ)
      (r₃ := σ₁ - 1 / 2 - η) (a := a) (b := b) (by linarith) (by linarith) (by linarith)
      (by linarith) (by linarith) hJd (fun z hz => hinner z hz.le) (fun z hz => houter z hz.le) hr2
    calc ‖J ((σ : ℂ) - σ₁) - J ((2 : ℝ) - σ₁ : ℂ)‖
        ≤ ‖J ((σ : ℂ) - σ₁)‖ + ‖J ((2 : ℝ) - σ₁ : ℂ)‖ := norm_sub_le _ _
      _ ≤ a ^ (1 - θ) * b ^ θ + a := add_le_add h3c h2

set_option maxHeartbeats 800000 in
/-- **Under RH, the continuous variation of `log ζ(u + it)` from `u = 2` to `u = σ` is
`O((log t)^{2 − 2σ + ε})`, uniformly for `σ₀ ≤ σ ≤ 1`**, any `σ₀ > 1/2`, `ε > 0`. -/
theorem log_variation_uniform (hRH : RiemannHypothesis) {σ₀ : ℝ} (hσ₀ : 1 / 2 < σ₀) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ C T : ℝ, ∀ σ : ℝ, σ₀ ≤ σ → σ ≤ 1 → ∀ t : ℝ, T ≤ t →
      ∃ L : ℝ → ℂ, ContinuousOn L (Icc σ 2) ∧
        (∀ u ∈ Icc σ 2, Complex.exp (L u) = riemannZeta ((u : ℂ) + t * I)) ∧
        ‖L σ - L 2‖ ≤ C * Real.log t ^ (2 - 2 * σ + ε) := by
  set η : ℝ := min (min (ε / 8) (σ₀ - 1 / 2)) (1 / 4) with hη
  have hη0 : 0 < η := lt_min (lt_min (by linarith) (by linarith)) (by norm_num)
  have hη1 : η ≤ ε / 8 := (min_le_left _ _).trans (min_le_left _ _)
  have hη2 : η ≤ σ₀ - 1 / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hη3 : η ≤ 1 / 4 := min_le_right _ _
  set x : ℝ := 1 + 1 / ε with hx
  have hx1 : 1 ≤ x := by
    have : 0 < 1 / ε := by positivity
    linarith
  have hxε : 1 / ε ≤ x := by linarith
  set σ₁ : ℝ := 1 + η + x with hσ₁
  have hσ₁2 : 2 ≤ σ₁ := by linarith
  have hr1 : σ₁ - 1 - η = x := by rw [hσ₁]; ring
  obtain ⟨K, hK, hKb⟩ := RHLindelof.norm_zeta_le_lin
  -- constants
  set M₁ := Real.log (3 * ((∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ (1 + η / 2)) + 1)) with hM₁
  have hZ0 : 0 ≤ ∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ (1 + η / 2) := tsum_nonneg fun n => by positivity
  have hM₁0 : 0 ≤ M₁ := (Real.log_pos (by linarith)).le
  set a := 4 * M₁ * (σ₁ - 1 - η) / η with ha
  have ha0 : 0 ≤ a := by rw [ha, hr1]; positivity
  set D := 8 * (σ₁ - 1 / 2 - η) / η with hD
  have hD0 : 0 ≤ D := by
    rw [hD]
    have : 0 < σ₁ - 1 / 2 - η := by linarith
    positivity
  set C₀ := max 1 a * max 1 D with hC₀
  refine ⟨C₀ + a, max (σ₁ + 4) (max (Real.exp 1) (6 * K)), fun σ hσ hσ1 t ht => ?_⟩
  have hσlo : 1 / 2 + η ≤ σ := by linarith
  have hσhi : σ ≤ 1 + η := by linarith
  set θ' : ℝ := 2 - 2 * σ + ε with hθ'
  set θ : ℝ := (Real.log (σ₁ - σ) - Real.log (σ₁ - 1 - η)) /
      (Real.log (σ₁ - 1 / 2 - η) - Real.log (σ₁ - 1 - η)) with hθ
  have hlt13 : Real.log (σ₁ - 1 - η) < Real.log (σ₁ - 1 / 2 - η) :=
    Real.log_lt_log (by linarith) (by linarith)
  have hl12 := Real.log_le_log (show 0 < σ₁ - 1 - η by linarith)
    (show σ₁ - 1 - η ≤ σ₁ - σ by linarith)
  have hθ0 : 0 ≤ θ := div_nonneg (by linarith) (by linarith)
  have hθ1 : θ ≤ 1 := by
    rw [hθ, div_le_one (by linarith)]
    linarith [Real.log_le_log (show 0 < σ₁ - σ by linarith)
      (show σ₁ - σ ≤ σ₁ - 1 / 2 - η by linarith)]
  have hθθ' : θ ≤ θ' := by
    have h := theta_le (x := x) (η := η) (σ := σ) (by linarith) hσhi
    have e1 : x + (1 + η - σ) = σ₁ - σ := by rw [hσ₁]; ring
    have e2 : x + 1 / 2 = σ₁ - 1 / 2 - η := by rw [hσ₁]; ring
    rw [e1, e2, ← hr1] at h
    refine h.trans ?_
    rw [hr1]
    have h3 : (1 + η - σ) / x ≤ ε / 2 := by
      rw [div_le_iff₀ (by linarith)]
      have : 1 ≤ ε * x := by
        have := mul_le_mul_of_nonneg_left hxε hε.le
        rwa [mul_one_div_cancel hε.ne'] at this
      nlinarith
    linarith
  have ht4 : σ₁ + 4 ≤ t := (le_max_left _ _).trans ht
  have hte : Real.exp 1 ≤ t := ((le_max_left _ _).trans (le_max_right _ _)).trans ht
  have htK : 6 * K ≤ t := ((le_max_right _ _).trans (le_max_right _ _)).trans ht
  have ht0 : 0 < t := by linarith
  have hlog1 : 1 ≤ Real.log t := by
    rw [Real.le_log_iff_exp_le ht0]; exact hte
  have hL : Real.log (6 * K * t) ≤ 2 * Real.log t := by
    rw [show 2 * Real.log t = Real.log (t * t) by
      rw [Real.log_mul (by linarith) (by linarith)]; ring]
    exact Real.log_le_log (by positivity) (by nlinarith)
  have hL0 : 0 ≤ Real.log (6 * K * t) := Real.log_nonneg (by nlinarith)
  have hmain := log_variation_general hRH hσ₁2 hη0 hη3 hσlo hσhi hK hKb ht4
  simp only at hmain
  set b := 4 * (σ₁ - 1 / 2 - η) * Real.log (6 * K * t) / η with hb
  have hb0 : 0 ≤ b := by
    rw [hb]
    have : 0 < σ₁ - 1 / 2 - η := by linarith
    positivity
  have hbD : b ≤ D * Real.log t := by
    rw [hb, hD]
    have : 0 < σ₁ - 1 / 2 - η := by linarith
    rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hη0]
    have h := mul_le_mul_of_nonneg_left hL (show 0 ≤ 4 * (σ₁ - 1 / 2 - η) by linarith)
    linarith
  have hA : a ^ (1 - θ) ≤ max 1 a := by
    rcases le_or_gt a 1 with h | h
    · exact (Real.rpow_le_one ha0 h (by linarith)).trans (le_max_left _ _)
    · calc a ^ (1 - θ) ≤ a ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le h.le (by linarith)
        _ = a := Real.rpow_one a
        _ ≤ max 1 a := le_max_right _ _
  have hB : b ^ θ ≤ max 1 D * Real.log t ^ θ' := by
    calc b ^ θ ≤ (D * Real.log t) ^ θ := Real.rpow_le_rpow hb0 hbD hθ0
      _ = D ^ θ * Real.log t ^ θ := Real.mul_rpow hD0 (by linarith)
      _ ≤ max 1 D * Real.log t ^ θ' := by
          gcongr
          · rcases le_or_gt D 1 with h | h
            · exact (Real.rpow_le_one hD0 h hθ0).trans (le_max_left _ _)
            · calc D ^ θ ≤ D ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le h.le hθ1
                _ = D := Real.rpow_one D
                _ ≤ max 1 D := le_max_right _ _
  have hP : 1 ≤ Real.log t ^ θ' := Real.one_le_rpow hlog1 (by linarith)
  have hE : a ^ (1 - θ) * b ^ θ ≤ C₀ * Real.log t ^ θ' := by
    rw [hC₀, mul_assoc]
    exact mul_le_mul hA hB (by positivity) (by positivity)
  obtain ⟨L, hLc, hLe, hLb⟩ := hmain
  refine ⟨L, hLc, hLe, hLb.trans ?_⟩
  have haP : a ≤ a * Real.log t ^ θ' := le_mul_of_one_le_right ha0 hP
  calc a ^ (1 - θ) * b ^ θ + a ≤ C₀ * Real.log t ^ θ' + a * Real.log t ^ θ' := add_le_add hE haP
    _ = (C₀ + a) * Real.log t ^ θ' := by ring

/-- **Under RH, for `1/2 < σ < 1` and `ε > 0`, the continuous variation of `log ζ(u + it)` from
`u = 2` to `u = σ` is `O((log t)^{2 − 2σ + ε})`.** -/
theorem log_variation_of_riemannHypothesis (hRH : RiemannHypothesis) {σ : ℝ} (hσ : 1 / 2 < σ)
    (hσ1 : σ < 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ C T : ℝ, ∀ t : ℝ, T ≤ t →
      ∃ L : ℝ → ℂ, ContinuousOn L (Icc σ 2) ∧
        (∀ u ∈ Icc σ 2, Complex.exp (L u) = riemannZeta ((u : ℂ) + t * I)) ∧
        ‖L σ - L 2‖ ≤ C * Real.log t ^ (2 - 2 * σ + ε) := by
  obtain ⟨C, T, h⟩ := log_variation_uniform hRH hσ hε
  exact ⟨C, T, fun t ht => h σ le_rfl hσ1.le t ht⟩

end LeanClassics.RHArgBound
