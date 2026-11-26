/-
Littlewood (1924): the gaps between consecutive ordinates of zeta zeros tend to zero. For every
δ > 0 and all large T, ζ has a zero ρ with 0 < Re ρ < 1 and T < Im ρ ≤ T + δ
(Titchmarsh, *The Theory of the Riemann Zeta-Function*, §9.12, without Littlewood's rate
A / log log log T).

Proof. Suppose ζ has no zero in the strip with |Im ρ − T| ≤ δ. Then every disc of radius δ centred
at σ + iT (σ ≥ 1/2) is zero-free, so ζ(σ + iT + z) has a holomorphic logarithm J there with
J(0) = 0 and Re J = log|ζ(σ + iT + z)| − log|ζ(σ + iT)| (PNT+'s `LogOfAnalyticFunction`).
* One step (`disc_step`): if |log|ζ|| ≤ m on the disc of radius δ/4 and log|ζ| ≤ U on the disc of
  radius δ, Borel–Carathéodory gives |J| ≤ 4m at radius δ/8 and |J| ≤ 6(U + m) at radius 3δ/4, and
  Hadamard's three circles gives |J| ≤ (4m)^{1−θ}(6(U + m))^θ at radius δ/2, θ = log 4 / log 6.
* The chain (`chain`): with U = 3 log T (convexity bound) the step maps m = ε log T to
  m' = (ε + (4ε)^{1−θ}(6(3 + ε))^θ) log T, which is small with ε. Starting at σ = 3 (where
  |log|ζ|| ≤ log 3) and moving the centre left by at most δ/4 per step, after ⌈10/δ⌉ steps the
  centre is 1/2 + iT and |J| ≤ (δ/8) log T on the disc of radius δ/2 for large T.
* The Γ-side: on the critical line Re Λ'/Λ = 0 (Λ(1 − s̄) = conj Λ(s)), so
  d/dt Im J(i(t − T)) = Re ζ'/ζ(1/2 + it) = −Re Γℝ'/Γℝ(1/2 + it) = −π μ(t), and Stirling
  (zeta23's `mu_stirling`) gives μ(t) ≥ (1/2π) log t − O(1). By the mean value theorem Im J changes
  by about (δ/2) log T across the segment |t − T| ≤ δ/2, while |J| ≤ (δ/8) log T at both ends.
-/
import LeanClassics.RHLindelof
import Zeta23.RvM.GammaSide
import Zeta23.RvM.Fold
import Zeta23.GammaFacts.StirlingVert

open Complex Real Set Filter Topology

noncomputable section

namespace LeanClassics.ZeroGaps

/-! ### Interpolation exponents -/

/-- The three-circles exponent for radii δ/8, δ/2, 3δ/4. -/
def θ₀ : ℝ := Real.log 4 / Real.log 6

lemma theta0_nonneg : 0 ≤ θ₀ :=
  div_nonneg (Real.log_nonneg (by norm_num)) (Real.log_nonneg (by norm_num))

lemma theta0_lt_one : θ₀ < 1 := by
  rw [θ₀, div_lt_one (Real.log_pos (by norm_num))]
  exact Real.log_lt_log (by norm_num) (by norm_num)

lemma interp_eq {a b θ : ℝ} (ha : 0 < a) (hb : 0 ≤ b) :
    a ^ (1 - θ) * b ^ θ = a * (b / a) ^ θ := by
  rw [Real.rpow_sub ha, Real.rpow_one, Real.div_rpow hb ha.le]
  have : 0 < a ^ θ := Real.rpow_pos_of_pos ha θ
  field_simp

lemma interp_mono {a b θ₁ θ₂ : ℝ} (ha : 0 < a) (hab : a ≤ b) (h12 : θ₁ ≤ θ₂) :
    a ^ (1 - θ₁) * b ^ θ₁ ≤ a ^ (1 - θ₂) * b ^ θ₂ := by
  rw [interp_eq ha (by linarith), interp_eq ha (by linarith)]
  have h1 : 1 ≤ b / a := by rw [le_div_iff₀ ha]; linarith
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le h1 h12) ha.le

lemma interp_scale {x y L θ : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hL : 0 < L) :
    (x * L) ^ (1 - θ) * (y * L) ^ θ = x ^ (1 - θ) * y ^ θ * L := by
  rw [Real.mul_rpow hx hL.le, Real.mul_rpow hy hL.le]
  have : L ^ (1 - θ) * L ^ θ = L := by
    rw [← Real.rpow_add hL]; simp
  calc x ^ (1 - θ) * L ^ (1 - θ) * (y ^ θ * L ^ θ)
      = x ^ (1 - θ) * y ^ θ * (L ^ (1 - θ) * L ^ θ) := by ring
    _ = _ := by rw [this]

lemma step_scale {ε L : ℝ} (hε : 0 ≤ ε) (hL : 0 < L) :
    (4 * (ε * L)) ^ (1 - θ₀) * (6 * (3 * L + ε * L)) ^ θ₀ =
      (4 * ε) ^ (1 - θ₀) * (6 * (3 + ε)) ^ θ₀ * L := by
  rw [← interp_scale (by linarith) (by linarith) hL]
  congr 2 <;> ring

/-- The step map ε ↦ ε + (4ε)^{1−θ}(6(3 + ε))^θ is small for small ε. -/
lemma exists_eps {ε' : ℝ} (hε' : 0 < ε') :
    ∃ ε : ℝ, 0 < ε ∧ ε + (4 * ε) ^ (1 - θ₀) * (6 * (3 + ε)) ^ θ₀ ≤ ε' := by
  set g : ℝ → ℝ := fun ε => ε + (4 * ε) ^ (1 - θ₀) * (6 * (3 + ε)) ^ θ₀ with hg
  have hpos : 0 < 1 - θ₀ := by linarith [theta0_lt_one]
  have hc : ContinuousAt g 0 := by
    refine continuousAt_id.add (ContinuousAt.mul ?_ ?_)
    · exact (Real.continuousAt_rpow_const _ _ (Or.inr hpos.le)).comp
        (continuousAt_const.mul continuousAt_id)
    · exact (Real.continuousAt_rpow_const _ _ (Or.inl (by norm_num))).comp
        (continuousAt_const.mul (continuousAt_const.add continuousAt_id))
  have hg0 : g 0 = 0 := by
    simp only [hg, mul_zero, add_zero, zero_add]
    rw [Real.zero_rpow hpos.ne']; ring
  have hev : ∀ᶠ ε in 𝓝 (0 : ℝ), g ε < ε' :=
    hc.eventually (eventually_lt_nhds (by rw [hg0]; exact hε'))
  obtain ⟨ε, hε, hεpos⟩ := ((eventually_nhdsWithin_of_eventually_nhds hev).and
    (eventually_mem_nhdsWithin (s := Set.Ioi (0 : ℝ)))).exists
  exact ⟨ε, hεpos, hε.le⟩

/-! ### One step of the chain -/

lemma disc_step {B : ℂ → ℂ} {δ m U : ℝ} (hδ : 0 < δ) (hm : 0 < m) (hU : 0 ≤ U)
    (hB : AnalyticOnNhd ℂ B (Metric.closedBall 0 δ))
    (hne : ∀ z ∈ Metric.closedBall (0 : ℂ) δ, B z ≠ 0)
    (hup : ∀ z ∈ Metric.ball (0 : ℂ) δ, Real.log ‖B z‖ ≤ U)
    (hin : ∀ z : ℂ, ‖z‖ ≤ δ / 4 → |Real.log ‖B z‖| ≤ m) :
    ∃ J : ℂ → ℂ, AnalyticOnNhd ℂ J (Metric.ball 0 δ) ∧
      (∀ z ∈ Metric.closedBall (0 : ℂ) (δ / 2), deriv J z = deriv B z / B z) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) δ, Real.log ‖B z‖ - Real.log ‖B 0‖ = (J z).re) ∧
      ∀ z : ℂ, ‖z‖ ≤ δ / 2 → ‖J z‖ ≤ (4 * m) ^ (1 - θ₀) * (6 * (U + m)) ^ θ₀ := by
  obtain ⟨J, hJan, hJ0, hJd, hJre⟩ :=
    LogOfAnalyticFunction (r := δ / 2) (by linarith) (by linarith) hB hne
  refine ⟨J, hJan, hJd, hJre, fun z hz => ?_⟩
  have hJdiff : DifferentiableOn ℂ J (Metric.ball 0 δ) := hJan.differentiableOn
  have hB0 : |Real.log ‖B 0‖| ≤ m := hin 0 (by rw [norm_zero]; linarith)
  have hB0' := abs_le.mp hB0
  have hreO : ∀ w ∈ Metric.ball (0 : ℂ) δ, (J w).re ≤ U + m := by
    intro w hw
    rw [← hJre w hw]
    linarith [hup w hw]
  have hout : ∀ w : ℂ, ‖w‖ ≤ 3 * δ / 4 → ‖J w‖ ≤ 6 * (U + m) := by
    intro w hw
    have := RHLindelof.bc_bound (J := J) (R := δ) (r := 3 * δ / 4) (by linarith) hJdiff hreO hJ0
      (by linarith) (by linarith) hw
    have e : 2 * (U + m) * (3 * δ / 4) / (δ - 3 * δ / 4) = 6 * (U + m) := by
      field_simp; ring
    linarith
  have hreI : ∀ w ∈ Metric.ball (0 : ℂ) (δ / 4), (J w).re ≤ 2 * m := by
    intro w hw
    have hw' : ‖w‖ < δ / 4 := mem_ball_zero_iff.mp hw
    rw [← hJre w (Metric.ball_subset_ball (by linarith) hw)]
    linarith [(abs_le.mp (hin w hw'.le)).2]
  have hinn : ∀ w : ℂ, ‖w‖ ≤ δ / 8 → ‖J w‖ ≤ 4 * m := by
    intro w hw
    have := RHLindelof.bc_bound (J := J) (R := δ / 4) (r := δ / 8) (by linarith)
      (hJdiff.mono (Metric.ball_subset_ball (by linarith))) hreI hJ0 (by linarith) (by linarith) hw
    have e : 2 * (2 * m) * (δ / 8) / (δ / 4 - δ / 8) = 4 * m := by
      field_simp; ring
    linarith
  have hab : 4 * m ≤ 6 * (U + m) := by linarith
  have h4m : 0 < 4 * m := by linarith
  rcases le_or_gt ‖z‖ (δ / 8) with h | h
  · calc ‖J z‖ ≤ 4 * m := hinn z h
      _ = (4 * m) ^ (1 - (0 : ℝ)) * (6 * (U + m)) ^ (0 : ℝ) := by simp
      _ ≤ _ := interp_mono h4m hab theta0_nonneg
  · have h3 := RHLindelof.three_circles (J := J) (R := δ) (r₁ := δ / 8) (r₂ := ‖z‖)
      (r₃ := 3 * δ / 4) (a := 4 * m) (b := 6 * (U + m)) (by linarith) h.le (by linarith)
      (by linarith) (by linarith) hJdiff (fun w hw => hinn w hw.le) (fun w hw => hout w hw.le) rfl
    refine h3.trans (interp_mono h4m hab ?_)
    have hd : Real.log (3 * δ / 4) - Real.log (δ / 8) = Real.log 6 := by
      rw [← Real.log_div (by positivity) (by positivity)]
      congr 1; field_simp; norm_num
    have hn : Real.log (δ / 2) - Real.log (δ / 8) = Real.log 4 := by
      rw [← Real.log_div (by positivity) (by positivity)]
      congr 1; field_simp; norm_num
    rw [hd, θ₀]
    apply div_le_div_of_nonneg_right _ (Real.log_nonneg (by norm_num))
    rw [← hn]
    have := Real.log_le_log (by linarith) hz
    linarith

/-! ### Bounds for ζ -/

/-- No zero of ζ in the critical strip with |Im ρ − T| ≤ δ. -/
def NoZeroNear (T δ : ℝ) : Prop :=
  ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → δ < |ρ.im - T|

lemma zeta_ne_zero_near {T δ : ℝ} (hH : NoZeroNear T δ) {s : ℂ} (hre : 0 < s.re)
    (him : |s.im - T| ≤ δ) : riemannZeta s ≠ 0 := by
  intro hz
  rcases lt_or_ge s.re 1 with h | h
  · have := hH s hz hre h; linarith
  · exact riemannZeta_ne_zero_of_one_le_re h hz

/-- log|ζ(s)| ≤ 3 log T for Re s ≥ 1/4, |Im s − T| ≤ 1 and T large. -/
lemma upper_bound : ∃ T₁ : ℝ, 5 ≤ T₁ ∧ ∀ T : ℝ, T₁ ≤ T → ∀ s : ℂ, 1 / 4 ≤ s.re →
    |s.im - T| ≤ 1 → Real.log ‖riemannZeta s‖ ≤ 3 * Real.log T := by
  obtain ⟨C, hC⟩ := Lindelof.riemannZeta_convexity_bound
  obtain ⟨K, hK1, hK⟩ := RHLindelof.norm_zeta_le_lin
  refine ⟨max 5 (4 * (|C| + K)), le_max_left _ _, fun T hT s hs1 hs2 => ?_⟩
  have hT5 : 5 ≤ T := (le_max_left _ _).trans hT
  have hTA : 4 * (|C| + K) ≤ T := (le_max_right _ _).trans hT
  have him := abs_le.mp hs2
  have ht4 : 4 ≤ |s.im| := by rw [abs_of_pos (by linarith)]; linarith
  have habs : |s.im| = s.im := abs_of_pos (by linarith)
  have hbound : ‖riemannZeta s‖ ≤ T ^ 3 := by
    rcases le_or_gt (1 / 2) s.re with h | h
    · have := hK s h ht4
      rw [habs] at this
      have hC0 : 0 ≤ |C| := abs_nonneg C
      have h1 : K * s.im ≤ T * T := by nlinarith
      have h2 : T * T ≤ T ^ 3 := by nlinarith
      linarith
    · have hs : (s.re : ℂ) + s.im * I = s := Complex.re_add_im s
      have h1 := hC s.re s.im (by linarith) (by linarith) (by linarith)
      rw [hs, habs] at h1
      have hpos : 0 < s.im := by linarith
      have hr : s.im ^ ((1 - s.re) / 2) ≤ s.im := by
        calc s.im ^ ((1 - s.re) / 2) ≤ s.im ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
          _ = s.im := Real.rpow_one _
      have hl : Real.log s.im ≤ s.im :=
        (Real.log_le_sub_one_of_pos hpos).trans (by linarith)
      have hl0 : 0 ≤ Real.log s.im := Real.log_nonneg (by linarith)
      have hr0 : 0 ≤ s.im ^ ((1 - s.re) / 2) := Real.rpow_nonneg hpos.le _
      have h2 : C * s.im ^ ((1 - s.re) / 2) * Real.log s.im ≤ |C| * s.im * s.im := by
        calc C * s.im ^ ((1 - s.re) / 2) * Real.log s.im
            ≤ |C| * (s.im ^ ((1 - s.re) / 2) * Real.log s.im) := by
              rw [mul_assoc]; exact le_abs_self C |>.trans_eq rfl |> fun h =>
                mul_le_mul_of_nonneg_right h (mul_nonneg hr0 hl0)
          _ ≤ |C| * (s.im * s.im) :=
              mul_le_mul_of_nonneg_left (mul_le_mul hr hl hl0 hpos.le) (abs_nonneg C)
          _ = |C| * s.im * s.im := by ring
      have hK0 : 0 ≤ K := by linarith
      have h3 : s.im * s.im ≤ 4 * T ^ 2 := by nlinarith
      have h4 : |C| * (s.im * s.im) ≤ (T / 4) * (4 * T ^ 2) :=
        mul_le_mul (by linarith) h3 (by positivity) (by linarith)
      have h5 : |C| * s.im * s.im = |C| * (s.im * s.im) := by ring
      nlinarith
  rcases eq_or_lt_of_le (norm_nonneg (riemannZeta s)) with h0 | h0
  · rw [← h0, Real.log_zero]
    exact mul_nonneg (by norm_num) (Real.log_nonneg (by linarith))
  · calc Real.log ‖riemannZeta s‖ ≤ Real.log (T ^ 3) := Real.log_le_log h0 hbound
      _ = 3 * Real.log T := by rw [Real.log_pow]; norm_num

/-- |log|ζ(s)|| ≤ log 3 for Re s ≥ 2. -/
lemma abs_log_norm_zeta_le {s : ℂ} (hs : 2 ≤ s.re) : |Real.log ‖riemannZeta s‖| ≤ Real.log 3 := by
  have hlo := RHLindelof.norm_zeta_ge hs
  have h1 := RHLindelof.norm_zeta_sub_one_le hs
  have hpi : Real.pi ^ 2 < 12 := by nlinarith [Real.pi_lt_d2, Real.pi_pos]
  have h2 := norm_le_norm_sub_add (riemannZeta s) 1
  rw [norm_one] at h2
  have hhi : ‖riemannZeta s‖ ≤ 3 := by linarith
  have hpos : 0 < ‖riemannZeta s‖ := by linarith
  rw [abs_le]
  constructor
  · have := Real.log_le_log (by norm_num) hlo
    rw [one_div, Real.log_inv] at this
    linarith
  · exact Real.log_le_log hpos hhi

/-- One step of the chain for ζ, at the centre σ + iT. -/
lemma zeta_disc {δ σ T m : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 4) (hσ : 1 / 2 ≤ σ) (hT : 2 ≤ T)
    (hupb : ∀ s : ℂ, 1 / 4 ≤ s.re → |s.im - T| ≤ 1 → Real.log ‖riemannZeta s‖ ≤ 3 * Real.log T)
    (hH : NoZeroNear T δ) (hm : 0 < m)
    (hin : ∀ z : ℂ, ‖z‖ ≤ δ / 4 → |Real.log ‖riemannZeta ((σ : ℂ) + T * I + z)‖| ≤ m) :
    ∃ J : ℂ → ℂ, AnalyticOnNhd ℂ J (Metric.ball 0 δ) ∧
      (∀ z ∈ Metric.closedBall (0 : ℂ) (δ / 2),
        deriv J z = deriv riemannZeta ((σ : ℂ) + T * I + z) / riemannZeta ((σ : ℂ) + T * I + z)) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) δ, Real.log ‖riemannZeta ((σ : ℂ) + T * I + z)‖ -
        Real.log ‖riemannZeta ((σ : ℂ) + T * I)‖ = (J z).re) ∧
      ∀ z : ℂ, ‖z‖ ≤ δ / 2 →
        ‖J z‖ ≤ (4 * m) ^ (1 - θ₀) * (6 * (3 * Real.log T + m)) ^ θ₀ := by
  set c : ℂ := (σ : ℂ) + T * I with hc
  have hre : ∀ z : ℂ, (c + z).re = σ + z.re := fun z => by simp [hc]
  have him : ∀ z : ℂ, (c + z).im = T + z.im := fun z => by simp [hc]
  have hzre : ∀ z : ℂ, -‖z‖ ≤ z.re := fun z => by
    linarith [neg_abs_le z.re, Complex.abs_re_le_norm z]
  have hzim : ∀ z : ℂ, |z.im| ≤ ‖z‖ := Complex.abs_im_le_norm
  have hne1 : ∀ z : ℂ, ‖z‖ ≤ 1 → c + z ≠ 1 := by
    intro z hz h
    have h' := congrArg Complex.im h
    rw [him] at h'
    simp only [Complex.one_im] at h'
    have := (abs_le.mp ((hzim z).trans hz)).1
    linarith
  have hBan : AnalyticOnNhd ℂ (fun z => riemannZeta (c + z)) (Metric.closedBall 0 δ) := by
    intro z hz
    have hzR : ‖z‖ ≤ δ := mem_closedBall_zero_iff.mp hz
    have hU : {w : ℂ | c + w ≠ 1} ∈ 𝓝 z :=
      (isOpen_ne_fun (continuous_const.add continuous_id) continuous_const).mem_nhds
        (hne1 z (by linarith))
    refine DifferentiableOn.analyticAt (s := {w : ℂ | c + w ≠ 1}) (fun w hw => ?_) hU
    exact ((differentiableAt_riemannZeta hw).comp w
      ((differentiableAt_const c).add differentiableAt_id)).differentiableWithinAt
  have hBne : ∀ z ∈ Metric.closedBall (0 : ℂ) δ, riemannZeta (c + z) ≠ 0 := by
    intro z hz
    have hzR : ‖z‖ ≤ δ := mem_closedBall_zero_iff.mp hz
    refine zeta_ne_zero_near hH ?_ ?_
    · rw [hre]; linarith [hzre z]
    · rw [him]; simpa using (hzim z).trans hzR
  have hup : ∀ z ∈ Metric.ball (0 : ℂ) δ, Real.log ‖riemannZeta (c + z)‖ ≤ 3 * Real.log T := by
    intro z hz
    have hzR : ‖z‖ < δ := mem_ball_zero_iff.mp hz
    refine hupb _ ?_ ?_
    · rw [hre]; linarith [hzre z]
    · rw [him]; simp only [add_sub_cancel_left]; linarith [hzim z]
  obtain ⟨J, hJan, hJd, hJre, hJb⟩ := disc_step (B := fun z => riemannZeta (c + z)) hδ0 hm
    (mul_nonneg (by norm_num) (Real.log_nonneg (by linarith))) hBan hBne hup hin
  refine ⟨J, hJan, fun z hz => ?_, fun z hz => ?_, hJb⟩
  · rw [hJd z hz, deriv_comp_const_add]
  · have := hJre z hz
    simpa using this

/-! ### The chain from σ = 3 to σ = 1/2 -/

/-- Number of steps. -/
def nSteps (δ : ℝ) : ℕ := ⌈10 / δ⌉₊

/-- Step length 5/(2K) ≤ δ/4. -/
def stepLen (δ : ℝ) : ℝ := 5 / (2 * nSteps δ)

/-- Centre of the k-th disc. -/
def σc (δ : ℝ) (k : ℕ) : ℝ := 3 - k * stepLen δ

lemma nSteps_pos {δ : ℝ} (hδ0 : 0 < δ) : 0 < (nSteps δ : ℝ) := by
  have : 10 / δ ≤ (nSteps δ : ℝ) := Nat.le_ceil _
  have : 0 < 10 / δ := by positivity
  linarith

lemma stepLen_pos {δ : ℝ} (hδ0 : 0 < δ) : 0 < stepLen δ := by
  have := nSteps_pos hδ0
  unfold stepLen; positivity

lemma stepLen_le {δ : ℝ} (hδ0 : 0 < δ) : stepLen δ ≤ δ / 4 := by
  have hK : 10 / δ ≤ (nSteps δ : ℝ) := Nat.le_ceil _
  have hK' : 10 ≤ (nSteps δ : ℝ) * δ := by rwa [div_le_iff₀ hδ0] at hK
  have := nSteps_pos hδ0
  unfold stepLen
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith

lemma σc_K {δ : ℝ} (hδ0 : 0 < δ) : σc δ (nSteps δ) = 1 / 2 := by
  have := nSteps_pos hδ0
  unfold σc stepLen
  field_simp
  ring

lemma σc_ge {δ : ℝ} (hδ0 : 0 < δ) {k : ℕ} (hk : k ≤ nSteps δ) : 1 / 2 ≤ σc δ k := by
  have hkK : (k : ℝ) ≤ nSteps δ := by exact_mod_cast hk
  have := σc_K hδ0
  unfold σc at *
  nlinarith [stepLen_pos hδ0]

lemma chain {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 4) :
    ∀ k : ℕ, k ≤ nSteps δ → ∀ ε : ℝ, 0 < ε → ∃ T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T → NoZeroNear T δ →
      ∀ z : ℂ, ‖z‖ ≤ δ / 4 →
        |Real.log ‖riemannZeta ((σc δ k : ℂ) + T * I + z)‖| ≤ ε * Real.log T := by
  intro k
  induction k with
  | zero =>
    intro _ ε hε
    refine ⟨Real.exp (Real.log 3 / ε), fun T hT _ z hz => ?_⟩
    have hT0 : 0 < T := (Real.exp_pos _).trans_le hT
    have hlog : Real.log 3 / ε ≤ Real.log T := by
      rw [← Real.log_exp (Real.log 3 / ε)]
      exact Real.log_le_log (Real.exp_pos _) hT
    have h3 : Real.log 3 ≤ ε * Real.log T := by
      rw [div_le_iff₀ hε] at hlog; linarith
    refine (abs_log_norm_zeta_le ?_).trans h3
    have : -‖z‖ ≤ z.re := by linarith [neg_abs_le z.re, Complex.abs_re_le_norm z]
    simp [σc]
    linarith
  | succ k ih =>
    intro hk ε' hε'
    obtain ⟨ε, hε, hεle⟩ := exists_eps hε'
    obtain ⟨T₀, hT₀⟩ := ih (by omega) ε hε
    obtain ⟨T₁, hT₁5, hT₁⟩ := upper_bound
    refine ⟨max T₀ T₁, fun T hT hH z hz => ?_⟩
    have hTT₀ : T₀ ≤ T := (le_max_left _ _).trans hT
    have hTT₁ : T₁ ≤ T := (le_max_right _ _).trans hT
    have hL : 0 < Real.log T := Real.log_pos (by linarith)
    obtain ⟨J, -, -, hJre, hJb⟩ := zeta_disc hδ0 hδ (σc_ge hδ0 (by omega : k ≤ nSteps δ)) (by linarith)
      (hT₁ T hTT₁) hH (mul_pos hε hL) (hT₀ T hTT₀ hH)
    set w : ℂ := z - (stepLen δ : ℂ) with hw
    have hwn : ‖w‖ ≤ δ / 2 := by
      calc ‖w‖ ≤ ‖z‖ + ‖(stepLen δ : ℂ)‖ := norm_sub_le _ _
        _ = ‖z‖ + stepLen δ := by rw [Complex.norm_real, Real.norm_of_nonneg (stepLen_pos hδ0).le]
        _ ≤ δ / 2 := by linarith [stepLen_le hδ0]
    have heq : (σc δ (k + 1) : ℂ) + T * I + z = (σc δ k : ℂ) + T * I + w := by
      simp only [hw, σc]; push_cast; ring
    rw [heq]
    have hre := hJre w (mem_ball_zero_iff.mpr (by linarith))
    have hb := hJb w hwn
    rw [step_scale hε.le hL] at hb
    have h0 := hT₀ T hTT₀ hH 0 (by rw [norm_zero]; linarith)
    rw [add_zero] at h0
    have hJw := Complex.abs_re_le_norm (J w)
    rw [abs_le] at h0 ⊢
    rw [abs_le] at hJw
    have hP : 0 ≤ (4 * ε) ^ (1 - θ₀) * (6 * (3 + ε)) ^ θ₀ := by positivity
    constructor <;> nlinarith

/-! ### The Γ-side on the critical line -/

lemma re_logDeriv_completedZeta_half {t : ℝ} (ht : 1 < t)
    (hζ : riemannZeta (1 / 2 + t * I) ≠ 0) :
    (logDeriv completedRiemannZeta (1 / 2 + t * I)).re = 0 := by
  have hs1 : (1 / 2 + t * I : ℂ) ≠ 1 := by
    intro h; have := congrArg Complex.im h; simp at this; linarith
  have h := Zeta23.RvM.logDeriv_completedZeta_one_sub_conj (s := 1 / 2 + t * I) (by simp) hs1 hζ
  have e : 1 - starRingEnd ℂ (1 / 2 + t * I) = 1 / 2 + t * I := by
    apply Complex.ext <;> simp <;> norm_num
  rw [e] at h
  have := congrArg Complex.re h
  simp only [Complex.neg_re, Complex.conj_re] at this
  linarith

/-- Re ζ′/ζ(1/2 + it) = −π μ(t) off the zeros (μ = zeta23's `mu`, π μ = Re Γℝ′/Γℝ). -/
lemma re_logDeriv_zeta_half {t : ℝ} (ht : 1 < t) (hζ : riemannZeta (1 / 2 + t * I) ≠ 0) :
    (deriv riemannZeta (1 / 2 + t * I) / riemannZeta (1 / 2 + t * I)).re =
      -(Real.pi * Zeta23.mu t) := by
  have hs1 : (1 / 2 + t * I : ℂ) ≠ 1 := by
    intro h; have := congrArg Complex.im h; simp at this; linarith
  have h := Zeta23.WeilEF.logDeriv_completedZeta (1 / 2 + t * I) hs1 hζ (by simp)
  have := congrArg Complex.re h
  rw [Complex.add_re, re_logDeriv_completedZeta_half ht hζ,
    Zeta23.RvM.re_logDeriv_Gammaℝ_half t, logDeriv_apply] at this
  linarith

/-! ### The contradiction -/

theorem exists_zero_near {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 4) :
    ∃ T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T → ¬ NoZeroNear T δ := by
  obtain ⟨ε, hε, hεle⟩ := exists_eps (ε' := δ / 8) (by linarith)
  obtain ⟨T₀, hT₀⟩ := chain hδ0 hδ (nSteps δ) le_rfl ε hε
  obtain ⟨T₁, hT₁5, hT₁⟩ := upper_bound
  obtain ⟨Cμ, hCμ⟩ := Zeta23.StirlingVert.mu_stirling
  set A : ℝ := 2 * Real.log (4 * Real.pi) + 4 * Real.pi * |Cμ| + 1 with hA
  refine ⟨max (max T₀ T₁) (Real.exp A), fun T hT hH => ?_⟩
  have hTT₀ : T₀ ≤ T := (le_max_left _ _).trans ((le_max_left _ _).trans hT)
  have hTT₁ : T₁ ≤ T := (le_max_right _ _).trans ((le_max_left _ _).trans hT)
  have hT5 : 5 ≤ T := hT₁5.trans hTT₁
  have hLA : A ≤ Real.log T := by
    rw [← Real.log_exp A]; exact Real.log_le_log (Real.exp_pos _) ((le_max_right _ _).trans hT)
  have hL : 0 < Real.log T := Real.log_pos (by linarith)
  have hin : ∀ z : ℂ, ‖z‖ ≤ δ / 4 →
      |Real.log ‖riemannZeta (((1 / 2 : ℝ) : ℂ) + T * I + z)‖| ≤ ε * Real.log T := by
    intro z hz
    have := hT₀ T hTT₀ hH z hz
    rwa [σc_K hδ0] at this
  obtain ⟨J, hJan, hJd, -, hJb⟩ := zeta_disc hδ0 hδ (le_refl (1 / 2)) (by linarith)
    (hT₁ T hTT₁) hH (mul_pos hε hL) hin
  have hP : 0 ≤ (4 * ε) ^ (1 - θ₀) * (6 * (3 + ε)) ^ θ₀ := by positivity
  have hJb' : ∀ z : ℂ, ‖z‖ ≤ δ / 2 → ‖J z‖ ≤ δ / 8 * Real.log T := by
    intro z hz
    have := hJb z hz
    rw [step_scale hε.le hL] at this
    nlinarith
  set φ : ℝ → ℝ := fun t => (J (((t : ℂ) - T) * I)).im with hφ
  have hzn : ∀ t : ℝ, ‖((t : ℂ) - T) * I‖ = |t - T| := by
    intro t
    rw [norm_mul, Complex.norm_I, mul_one, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs]
  have hderiv : ∀ t : ℝ, |t - T| ≤ δ / 2 → HasDerivAt φ (-(Real.pi * Zeta23.mu t)) t := by
    intro t ht
    set z : ℂ := ((t : ℂ) - T) * I with hz
    have hzb : z ∈ Metric.ball (0 : ℂ) δ := mem_ball_zero_iff.mpr (by rw [hzn]; linarith)
    have hzc : z ∈ Metric.closedBall (0 : ℂ) (δ / 2) := mem_closedBall_zero_iff.mpr (by rw [hzn]; exact ht)
    have hJdiff : DifferentiableAt ℂ J z := (hJan z hzb).differentiableAt
    have h1 : HasDerivAt (fun w : ℂ => (w - T) * I) I (t : ℂ) := by
      simpa using ((hasDerivAt_id (t : ℂ)).sub_const (T : ℂ)).mul_const I
    have h2 := (hJdiff.hasDerivAt.comp (t : ℂ) h1).const_mul (-I)
    have hr := h2.real_of_complex
    have hfun : (fun x : ℝ => (-I * (J ∘ fun w : ℂ => (w - T) * I) (x : ℂ)).re) = φ := by
      funext x; simp [hφ]
    have hval : -I * (deriv J z * I) = deriv J z := by
      ring_nf; rw [Complex.I_sq]; ring
    rw [hfun, hval, hJd z hzc] at hr
    have hs : ((1 / 2 : ℝ) : ℂ) + T * I + z = 1 / 2 + t * I := by
      rw [hz]; push_cast; ring
    have ht1 : 1 < t := by linarith [(abs_le.mp ht).1]
    have hζ : riemannZeta (1 / 2 + t * I) ≠ 0 := by
      refine zeta_ne_zero_near hH (by simp) ?_
      simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im]
      norm_num
      linarith
    rw [hs, re_logDeriv_zeta_half ht1 hζ] at hr
    exact hr
  have hlt : T - δ / 2 < T + δ / 2 := by linarith
  have hcont : ContinuousOn φ (Icc (T - δ / 2) (T + δ / 2)) := fun t ht =>
    (hderiv t (abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩)).continuousAt.continuousWithinAt
  obtain ⟨ξ, hξ, hξeq⟩ := exists_hasDerivAt_eq_slope φ (fun t => -(Real.pi * Zeta23.mu t)) hlt
    hcont (fun t ht => hderiv t (abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩))
  have hd : T + δ / 2 - (T - δ / 2) = δ := by ring
  rw [hd, eq_div_iff hδ0.ne'] at hξeq
  have hφb : ∀ t : ℝ, |t - T| ≤ δ / 2 → |φ t| ≤ δ / 8 * Real.log T := fun t ht =>
    (Complex.abs_im_le_norm _).trans (hJb' _ (by rw [hzn]; exact ht))
  have hb1 := abs_le.mp (hφb (T - δ / 2) (by rw [abs_le]; constructor <;> linarith))
  have hb2 := abs_le.mp (hφb (T + δ / 2) (by rw [abs_le]; constructor <;> linarith))
  -- π μ(ξ) δ ≤ (δ/4) log T
  have hup : Real.pi * Zeta23.mu ξ * δ ≤ δ / 4 * Real.log T := by nlinarith
  have hupμ : Real.pi * Zeta23.mu ξ ≤ Real.log T / 4 := by
    have : Real.pi * Zeta23.mu ξ * δ ≤ Real.log T / 4 * δ := by linarith
    exact le_of_mul_le_mul_right this hδ0
  -- Stirling lower bound
  have hξ1 : T / 2 ≤ ξ := by linarith [hξ.1]
  have hξpos : 1 ≤ ξ := by linarith
  have hst := hCμ ξ (by rw [abs_of_pos (by linarith)]; exact hξpos)
  rw [abs_of_pos (by linarith : (0 : ℝ) < ξ)] at hst
  have hC2 : Cμ / ξ ^ 2 ≤ |Cμ| := by
    rw [div_le_iff₀ (by positivity)]
    have h1 : 1 ≤ ξ ^ 2 := by nlinarith
    nlinarith [le_abs_self Cμ, abs_nonneg Cμ, mul_le_mul_of_nonneg_left h1 (abs_nonneg Cμ)]
  have hlogξ : Real.log T - Real.log (4 * Real.pi) ≤ Real.log (ξ / (2 * Real.pi)) := by
    rw [← Real.log_div (by linarith) (by positivity)]
    apply Real.log_le_log (by positivity)
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [Real.pi_pos]
  have hμlo : (1 / (2 * Real.pi)) * (Real.log T - Real.log (4 * Real.pi)) - |Cμ| ≤
      Zeta23.mu ξ := by
    have h1 : (1 / (2 * Real.pi)) * (Real.log T - Real.log (4 * Real.pi)) ≤
        (1 / (2 * Real.pi)) * Real.log (ξ / (2 * Real.pi)) :=
      mul_le_mul_of_nonneg_left hlogξ (by positivity)
    linarith [(abs_le.mp hst).1]
  have hπ := Real.pi_pos
  have key : Real.pi * ((1 / (2 * Real.pi)) * (Real.log T - Real.log (4 * Real.pi)) - |Cμ|) ≤
      Real.log T / 4 :=
    (mul_le_mul_of_nonneg_left hμlo hπ.le).trans hupμ
  have e : Real.pi * ((1 / (2 * Real.pi)) * (Real.log T - Real.log (4 * Real.pi)) - |Cμ|) =
      (Real.log T - Real.log (4 * Real.pi)) / 2 - Real.pi * |Cμ| := by
    field_simp
  rw [e] at key
  nlinarith

/-- **Littlewood (1924): gaps between zeta zeros tend to zero.** For every δ > 0 and all large T,
ζ has a zero ρ in the critical strip with T < Im ρ ≤ T + δ. -/
theorem riemannZeta_zero_in_short_window {δ : ℝ} (hδ : 0 < δ) :
    ∃ T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T → ∃ ρ : ℂ, riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧
      T < ρ.im ∧ ρ.im ≤ T + δ := by
  set δ' : ℝ := min (δ / 4) (1 / 4) with hδ'
  have hδ'0 : 0 < δ' := lt_min (by linarith) (by norm_num)
  have hδ'4 : δ' ≤ δ / 4 := min_le_left _ _
  obtain ⟨T₀, hT₀⟩ := exists_zero_near hδ'0 (min_le_right _ _)
  refine ⟨T₀, fun T hT => ?_⟩
  have h := hT₀ (T + δ / 2) (by linarith)
  unfold NoZeroNear at h
  push Not at h
  obtain ⟨ρ, h0, h1, h2, h3⟩ := h
  have h3' := abs_le.mp h3
  exact ⟨ρ, h0, h1, h2, by linarith [h3'.1], by linarith [h3'.2]⟩

/-- The same, consecutive-ordinate form: after every zero ρ high enough in the critical strip there
is another zero ρ′ with Im ρ < Im ρ′ ≤ Im ρ + δ. So γ_{n+1} − γ_n → 0. -/
theorem riemannZeta_zero_gap_lt {δ : ℝ} (hδ : 0 < δ) :
    ∃ T₀ : ℝ, ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → T₀ ≤ ρ.im →
      ∃ ρ' : ℂ, riemannZeta ρ' = 0 ∧ 0 < ρ'.re ∧ ρ'.re < 1 ∧ ρ.im < ρ'.im ∧ ρ'.im ≤ ρ.im + δ := by
  obtain ⟨T₀, hT₀⟩ := riemannZeta_zero_in_short_window hδ
  exact ⟨T₀, fun ρ _ _ _ hρ => hT₀ ρ.im hρ⟩

/-- Filter form: for every δ > 0, eventually in T there is a zero with T < Im ρ ≤ T + δ. -/
theorem eventually_zero_in_window {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ T in atTop, ∃ ρ : ℂ, riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ T < ρ.im ∧ ρ.im ≤ T + δ := by
  obtain ⟨T₀, hT₀⟩ := riemannZeta_zero_in_short_window hδ
  exact eventually_atTop.mpr ⟨T₀, hT₀⟩

end LeanClassics.ZeroGaps
