import LeanClassics.PiLiRate

/-!
# Littlewood's rate, lower side

The mirror of `PiLiRate`: `π(n) < Li(n) − c₀ √n log log log n / log n` for infinitely many `n`,
unconditional. Same route, with the mirrored pieces of `PiLiSqrt` (`prime_side_ge_*`, `re_Zf_le`,
`re_integral_le`, `re_sum_ge`, aligned point `v_D + 1/(2T)`).

Together with `PiLiRate.frequently_rate` this gives Littlewood's `Ω±` at the rate
`√x log log log x / log x` (`primeCounting_sub_Li_rate_omega_pm`), hence `π − Li` is not
`o(√x log log log x / log x)` on either side.
-/

open MeasureTheory Complex Set Filter Topology
open scoped Real

noncomputable section

namespace LeanClassics.PiLiRateLower

open LeanClassics.PiLiTest LeanClassics.PiLiPrime LeanClassics.PiLiEF LeanClassics.PiLiFejer
  LeanClassics.PiLiIngham LeanClassics.PiLiSqrt LeanClassics.PiLiRate
open LeanClassics.PiLiOmegaPM (Li)
open Zeta23 Zeta23.XiPrime Zeta23.XiPrime.ZeroFree
open ArithmeticFunction (vonMangoldt)

local notation "𝒵" => zetaZeroConfig.carrier

variable {δ v T : ℝ}

/-! ### The prime side with a growing coefficient, lower -/

/-- `A − L ≥ −(2D e^{(v+1)/2}/v + C)` on `[e^v, e^{v+1}]` when `Π(n) ≥ Li(n) − a − D √n/log n` for
`N ≤ n ≤ e^{v+1}`. -/
lemma A_sub_L_ge_mono {D a : ℝ} {N : ℕ} (hD : 0 ≤ D)
    (hN : ∀ n : ℕ, N ≤ n → (n : ℝ) ≤ Real.exp (v + 1) →
      Li n - a - D * √(n : ℝ) / Real.log n ≤ PiLiOmega.Pi n)
    (hv : 2 ≤ v) (hvN : (N : ℝ) + 1 ≤ Real.exp v) {x : ℝ} (hx1 : Real.exp v ≤ x)
    (hx2 : x ≤ Real.exp (v + 1)) :
    -(2 * D * Real.exp ((v + 1) / 2) / v + (|L 2| + |a| + 2)) ≤ A x - L x := by
  set n := ⌊x⌋₊ with hn
  have hx0 : 0 ≤ x := (Real.exp_pos v).le.trans hx1
  have hnx : (n : ℝ) ≤ x := Nat.floor_le hx0
  have hxn : x - 1 < n := Nat.sub_one_lt_floor x
  have hNn : N ≤ n := Nat.le_floor (by linarith)
  have hev2 : (2 : ℝ) ≤ Real.exp (v / 2) := by linarith [Real.add_one_le_exp (v / 2)]
  have hsq : Real.exp (v / 2) * Real.exp (v / 2) = Real.exp v := by
    rw [← Real.exp_add]; ring_nf
  have hn2 : Real.exp (v / 2) ≤ n := by nlinarith
  have hn2' : (2 : ℝ) ≤ n := hev2.trans hn2
  have hlog : v / 2 ≤ Real.log n := (Real.le_log_iff_exp_le (by linarith)).mpr hn2
  have hsqrt : √(n : ℝ) ≤ Real.exp ((v + 1) / 2) := by
    rw [Real.exp_half]; exact Real.sqrt_le_sqrt (hnx.trans hx2)
  have h1 := hN n hNn (hnx.trans hx2)
  have h3 : D * √(n : ℝ) / Real.log n ≤ 2 * D * Real.exp ((v + 1) / 2) / v := by
    rw [mul_div_assoc, show 2 * D * Real.exp ((v + 1) / 2) / v =
      D * (Real.exp ((v + 1) / 2) / (v / 2)) by field_simp]
    exact mul_le_mul_of_nonneg_left (div_le_div₀ (by positivity) hsqrt (by linarith) hlog) hD
  have h4 := Li_sub_le hn2' hnx hxn
  rw [A_eq, L_eq x (hn2'.trans hnx)]
  linarith [le_abs_self (L 2), le_abs_self a]

/-- **Prime side with a monotone coefficient, lower.** -/
theorem prime_side_ge_mono {κ : ℝ → ℝ} (hκ0 : ∀ x, 0 ≤ κ x) (hκ : Monotone κ)
    (hπ : ∀ᶠ n : ℕ in atTop, Li n - κ n * √(n : ℝ) / Real.log n ≤ (Nat.primeCounting n : ℝ)) :
    ∃ C₀ V₀ : ℝ, 2 ≤ V₀ ∧ ∀ δ v : ℝ, 0 < δ → δ ≤ 1 → V₀ ≤ v →
      -(C₀ + 2 * Real.exp (1 / 2) * κ (Real.exp (v + 1))) ≤
        cv v * (∑ k ∈ Finset.Icc 0 ⌊Real.exp (v + 1)⌋₊, vonMangoldt k * φ δ v (Real.log k)
          - ∫ u, Real.exp u * φ δ v u) := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp hπ
  refine ⟨|L 2| + 2, max 2 (Real.log (N + 1)), le_max_left _ _, fun δ v hδ hδ1 hv => ?_⟩
  set K := κ (Real.exp (v + 1))
  have hK : 0 ≤ K := hκ0 _
  have hN' : ∀ n : ℕ, N ≤ n → (n : ℝ) ≤ Real.exp (v + 1) →
      Li n - 0 - K * √(n : ℝ) / Real.log n ≤ PiLiOmega.Pi n := by
    intro n hn hnv
    have h1 := hN n hn
    have hs : 0 ≤ √(n : ℝ) / Real.log n := div_nonneg (Real.sqrt_nonneg _) (Real.log_natCast_nonneg n)
    have h3 : κ n * √(n : ℝ) / Real.log n ≤ K * √(n : ℝ) / Real.log n := by
      rw [mul_div_assoc, mul_div_assoc]; exact mul_le_mul_of_nonneg_right (hκ hnv) hs
    have h4 := LeanClassics.PiLiOmegaPM.Pi_sub_primeCounting_nonneg n
    simp only [sub_zero]
    linarith
  have hv2 : 2 ≤ v := (le_max_left _ _).trans hv
  have hvN : (N : ℝ) + 1 ≤ Real.exp v := by
    rw [← Real.exp_log (by positivity : (0 : ℝ) < N + 1)]
    exact Real.exp_le_exp.mpr ((le_max_right _ _).trans hv)
  have hPM := P_sub_M_ge hδ hδ1 hv2 fun x hx1 hx2 =>
    A_sub_L_ge_mono (by positivity) hN' hv2 hvN hx1 hx2
  simp only [abs_zero, add_zero] at hPM
  have e : Real.exp (-(v / 2)) * Real.exp ((v + 1) / 2) = Real.exp (1 / 2) := by
    rw [← Real.exp_add]; ring_nf
  have hvpos : 0 < v := by linarith
  have hcv := cv_nonneg hvpos.le
  have h1 : cv v * (-(2 * K * Real.exp ((v + 1) / 2) / v + (|L 2| + 2))) ≤
      cv v * (∑ k ∈ Finset.Icc 0 ⌊Real.exp (v + 1)⌋₊, vonMangoldt k * φ δ v (Real.log k)
        - ∫ u, Real.exp u * φ δ v u) := by
    rw [sum_eq_integral hδ hδ1 hv2, integral_exp_mul_φ hδ hδ1 hv2]
    exact mul_le_mul_of_nonneg_left hPM hcv
  refine le_trans ?_ h1
  have h2 : cv v * (2 * K * Real.exp ((v + 1) / 2) / v) = 2 * K * Real.exp (1 / 2) := by
    rw [← e, cv]; field_simp
  have h3 := cv_le_one hvpos.le
  have h4 : cv v * (|L 2| + 2) ≤ |L 2| + 2 := by
    have : 0 ≤ |L 2| + 2 := by positivity
    nlinarith
  have h5 : cv v * (-(2 * K * Real.exp ((v + 1) / 2) / v + (|L 2| + 2))) =
      -(cv v * (2 * K * Real.exp ((v + 1) / 2) / v) + cv v * (|L 2| + 2)) := by ring
  rw [h5, h2]
  linarith

/-! ### `Re Z ≤ B + D + Re Φ` -/

/-- **Under RH, the lower prime-side bound gives `Re Z ≤ B + 2e^{1/2} κ(e^{v+1}) + Re Φ`** for
`v ≥ V₂`, with `B` and `V₂` independent of `δ ∈ (0, 1]`. -/
theorem exists_re_Zf_le (hRH : RiemannHypothesis) {κ : ℝ → ℝ} (hκ0 : ∀ x, 0 ≤ κ x) (hκ : Monotone κ)
    (hπ : ∀ᶠ n : ℕ in atTop, Li n - κ n * √(n : ℝ) / Real.log n ≤ (Nat.primeCounting n : ℝ)) :
    ∃ B V₂ : ℝ, 0 ≤ B ∧ 2 ≤ V₂ ∧ ∀ δ v : ℝ, 0 < δ → δ ≤ 1 → V₂ ≤ v →
      (Zf δ v).re ≤ B + 2 * Real.exp (1 / 2) * κ (Real.exp (v + 1)) + (Φ δ v).re := by
  obtain ⟨C₀, V₀, hV₀, hP⟩ := prime_side_ge_mono hκ0 hκ hπ
  obtain ⟨Cσ, hC, hσ, hσC⟩ := exists_σ_bound
  obtain ⟨c, hc1, hc⟩ := LeanClassics.VonKoch.exists_ramp_bound
  obtain ⟨Cd, hCd, hG⟩ := LeanClassics.VonKoch.gammaBracket_bound
  have hU : Tendsto (fun v => cv v * (Cσ * (v + 1)) + 16 * Cd * L₁ * εv Cσ c v + εv Cσ c v * Z₂)
      atTop (𝓝 0) := by
    have h1 := tendsto_cv_mul Cσ
    have h3 := tendsto_εv Cσ c
    have := (h1.add (h3.const_mul (16 * Cd * L₁))).add (h3.mul_const Z₂)
    simpa using this
  obtain ⟨V₃, hV₃⟩ := eventually_atTop.mp (hU.eventually (ge_mem_nhds zero_lt_one))
  refine ⟨|C₀| + 1, max V₀ V₃, by positivity, hV₀.trans (le_max_left _ _),
    fun δ v hδ hδ1 hv => ?_⟩
  have hv2 : 2 ≤ v := hV₀.trans ((le_max_left _ _).trans hv)
  have hUv := hV₃ v ((le_max_right _ _).trans hv)
  have hPv := hP δ v hδ hδ1 ((le_max_left _ _).trans hv)
  have e := ef_eq hRH hδ hδ1 hv2
  set H := paperFT (kv δ v) (I / 2)
  set M := ∫ u, Real.exp u * φ δ v u
  set P := ∑ k ∈ Finset.Icc 0 ⌊Real.exp (v + 1)⌋₊, vonMangoldt k * φ δ v (Real.log k)
  set R := ∑' ρ : 𝒵, (zeroMult (ρ : ℂ) : ℂ) * rterm δ v (ρ : ℂ).im
  have hZ : Zf δ v = (cv v : ℂ) * (H + ((M - P : ℝ) : ℂ)) + (cv v : ℂ) * Gv δ v - R := by
    rw [show Zf δ v = (cv v : ℂ) * (H + (M : ℂ) - (P : ℂ) + Gv δ v) - R by rw [e]; ring]
    push_cast; ring
  have hR : -(εv Cσ c v * Z₂) ≤ R.re := by
    linarith [Complex.abs_re_le_norm R, neg_abs_le R.re,
      norm_tsum_rterm_le hC hσC hc1 hc hδ hδ1 hv2]
  have hcv : 0 ≤ cv v := cv_nonneg (by linarith)
  have hH : H.re ≤ ‖H‖ := Complex.re_le_norm H
  have hHn := mul_le_mul_of_nonneg_left (norm_paperFT_kv_I_half_le hσ hδ hδ1 hv2) hcv
  have hGd := norm_cv_Gv_sub_le hC hσC hc1 hc hCd hG hδ hδ1 hv2
  have hGre : ((cv v : ℂ) * Gv δ v).re ≤ (Φ δ v).re + 16 * Cd * L₁ * εv Cσ c v := by
    have h := Complex.abs_re_le_norm ((cv v : ℂ) * Gv δ v - Φ δ v)
    rw [Complex.sub_re] at h
    simp only [Φ] at h ⊢
    linarith [le_abs_self (((cv v : ℂ) * Gv δ v).re - ((1 / (2 * π) : ℂ) * paperFT (fRL δ) v).re)]
  have hκv := hκ0 (Real.exp (v + 1))
  rw [hZ, Complex.sub_re, Complex.add_re, Complex.re_ofReal_mul, Complex.add_re, Complex.ofReal_re]
  have h1 := mul_le_mul_of_nonneg_left hH hcv
  have hPM : cv v * (M - P) ≤ C₀ + 2 * Real.exp (1 / 2) * κ (Real.exp (v + 1)) := by
    have h : cv v * (M - P) = -(cv v * (P - M)) := by ring
    rw [h]
    have := hPv
    linarith
  nlinarith [le_abs_self C₀]

/-! ### The Fejér average, mirrored -/

/-- **Upper bound for the Fejér average.** -/
theorem re_integral_le_rate (hT : 0 < T) (hδ : 0 < δ) (hδ1 : δ ≤ 1) {B D V₂ v₁ F X : ℝ}
    (hBD : 0 ≤ B + D) (hΦ : ∀ v : ℝ, ‖Φ δ v‖ ≤ F) (hΦc : Continuous fun v : ℝ => Φ δ v)
    (hX : Bδ δ + F ≤ X)
    (hup : ∀ v, V₂ ≤ v → v ≤ 2 * v₁ → (Zf δ v).re ≤ (B + D) + (Φ δ v).re) :
    (∫ y, (W T y : ℂ) * Zf δ (v₁ + y)).re ≤
      (B + D) + (∫ y, (W T y : ℂ) * Φ δ (v₁ + y)).re
        + X * ((∫ y, (Iio (V₂ - v₁)).indicator (W T) y) + ∫ y, (Ioi v₁).indicator (W T) y) := by
  have hF0 : 0 ≤ F := (norm_nonneg _).trans (hΦ 0)
  have hBδ0 := Bδ_nonneg (δ := δ)
  have hX0 : 0 ≤ X := by linarith
  have hreal : ∀ {G : ℝ → ℂ} {M : ℝ}, Continuous G → (∀ v, ‖G v‖ ≤ M) →
      Integrable (fun y => W T y * (G (v₁ + y)).re) ∧
      (∫ y, (W T y : ℂ) * G (v₁ + y)).re = ∫ y, W T y * (G (v₁ + y)).re := by
    intro G M hG hM
    have hc : Continuous fun y => G (v₁ + y) := hG.comp (continuous_const.add continuous_id)
    have hint : Integrable fun y => (W T y : ℂ) * G (v₁ + y) := by
      refine Integrable.mono' ((integrable_W hT).mul_const M)
        ((Complex.measurable_ofReal.comp measurable_W).aestronglyMeasurable.mul hc.aestronglyMeasurable)
        (Eventually.of_forall fun y => ?_)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (W_nonneg hT y)]
      exact mul_le_mul_of_nonneg_left (hM _) (W_nonneg hT y)
    refine ⟨?_, ?_⟩
    · refine Integrable.mono' ((integrable_W hT).mul_const M)
        (measurable_W.aestronglyMeasurable.mul (Complex.continuous_re.comp hc).aestronglyMeasurable)
        (Eventually.of_forall fun y => ?_)
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (W_nonneg hT y)]
      exact mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans (hM _)) (W_nonneg hT y)
    · have h := integral_re hint
      simp only [RCLike.re_to_complex] at h
      rw [← h]
      congr 1; ext y; rw [Complex.re_ofReal_mul]
  obtain ⟨hZi, hZre⟩ := hreal (continuous_Zf hδ hδ1) (norm_Zf_le hδ hδ1)
  obtain ⟨hΦi, hΦre⟩ := hreal hΦc hΦ
  rw [hZre, hΦre]
  have hI := (integrable_W hT).indicator (measurableSet_Iio (a := V₂ - v₁))
  have hO := (integrable_W hT).indicator (measurableSet_Ioi (a := v₁))
  have hpt : ∀ y, W T y * (Zf δ (v₁ + y)).re ≤
      W T y * (B + D) + W T y * (Φ δ (v₁ + y)).re
        + X * ((Iio (V₂ - v₁)).indicator (W T) y + (Ioi v₁).indicator (W T) y) := by
    intro y
    have hW := W_nonneg hT y
    have hZ : (Zf δ (v₁ + y)).re ≤ Bδ δ :=
      (Complex.re_le_norm _).trans (norm_Zf_le hδ hδ1 (v₁ + y))
    have hφ : -F ≤ (Φ δ (v₁ + y)).re := by
      linarith [neg_abs_le (Φ δ (v₁ + y)).re, Complex.abs_re_le_norm (Φ δ (v₁ + y)), hΦ (v₁ + y)]
    have hIn := indicator_nonneg (fun y _ => W_nonneg hT y) y (s := Iio (V₂ - v₁))
    have hOn := indicator_nonneg (fun y _ => W_nonneg hT y) y (s := Ioi v₁)
    have hout : ∀ i₁ i₂ : ℝ, W T y ≤ i₁ + i₂ →
        W T y * (Zf δ (v₁ + y)).re ≤ W T y * (B + D) + W T y * (Φ δ (v₁ + y)).re
          + X * (i₁ + i₂) := by
      intro i₁ i₂ hi
      have e1 : 0 ≤ W T y * (B + D) := mul_nonneg hW hBD
      have e2 : W T y * (-F) ≤ W T y * (Φ δ (v₁ + y)).re := mul_le_mul_of_nonneg_left hφ hW
      have e3 : X * W T y ≤ X * (i₁ + i₂) := mul_le_mul_of_nonneg_left hi hX0
      have e4 : W T y * (Zf δ (v₁ + y)).re ≤ W T y * Bδ δ := mul_le_mul_of_nonneg_left hZ hW
      have e5 : (Bδ δ + F) * W T y ≤ X * W T y := mul_le_mul_of_nonneg_right hX hW
      nlinarith
    by_cases hy1 : y ∈ Iio (V₂ - v₁)
    · rw [indicator_of_mem hy1]
      exact hout _ _ (by linarith)
    · by_cases hy2 : y ∈ Ioi v₁
      · rw [indicator_of_mem hy2]
        exact hout _ _ (by linarith)
      · rw [indicator_of_notMem hy1, indicator_of_notMem hy2, add_zero, mul_zero, add_zero]
        simp only [mem_Iio, not_lt, mem_Ioi, not_lt] at hy1 hy2
        have h := hup (v₁ + y) (by linarith) (by linarith)
        have := mul_le_mul_of_nonneg_left h hW
        linarith [mul_add (W T y) (B + D) (Φ δ (v₁ + y)).re]
  set a : ℝ → ℝ := fun y => W T y * (B + D)
  set b : ℝ → ℝ := fun y => W T y * (Φ δ (v₁ + y)).re
  set c : ℝ → ℝ := fun y => X * ((Iio (V₂ - v₁)).indicator (W T) y + (Ioi v₁).indicator (W T) y)
  have ha : Integrable a := (integrable_W hT).mul_const _
  have hc : Integrable c := (hI.add hO).const_mul _
  have hmono : (∫ y, W T y * (Zf δ (v₁ + y)).re) ≤ ∫ y, (a y + b y + c y) :=
    integral_mono hZi ((ha.add hΦi).add hc) hpt
  have e1 : ∫ y, (a y + b y + c y) = (∫ y, (a y + b y)) + ∫ y, c y :=
    integral_add (ha.add hΦi) hc
  have e2 : ∫ y, (a y + b y) = (∫ y, a y) + ∫ y, b y := integral_add ha hΦi
  have e3 : ∫ y, c y =
      X * ((∫ y, (Iio (V₂ - v₁)).indicator (W T) y) + ∫ y, (Ioi v₁).indicator (W T) y) := by
    simp only [c]; rw [integral_const_mul, integral_add hI hO]
  have e4 : ∫ y, a y = B + D := by simp only [a]; rw [integral_mul_const, integral_W hT]; ring
  linarith

/-! ### Littlewood's contradiction, mirrored -/

set_option maxHeartbeats 4000000 in
/-- **Under RH, `π(n) ≥ Li(n) − c₀ √n log log log n / log n` for all large `n` is impossible.** -/
theorem false_of_rate_lower (hRH : RiemannHypothesis)
    (hπ : ∀ᶠ n : ℕ in atTop, Li n - κc n * √(n : ℝ) / Real.log n ≤ (Nat.primeCounting n : ℝ)) :
    False := by
  obtain ⟨B, V₂, hB0, hV₂, hup0⟩ := exists_re_Zf_le hRH κc_nonneg κc_mono hπ
  obtain ⟨C, hC0, hK⟩ := PiLiKernel.norm_Khat_mul_le
  obtain ⟨Cd, hCd, hG⟩ := LeanClassics.VonKoch.gammaBracket_bound
  obtain ⟨e, he_def⟩ : ∃ z : ℝ, z = Real.exp (1 / 2) := ⟨_, rfl⟩
  have he : 0 < e := by rw [he_def]; exact Real.exp_pos _
  have he2 : e ≤ 2 := by
    rw [he_def]
    have : Real.exp (1 / 2) < 2 := by
      have h := Real.exp_one_lt_d9
      have hsq : Real.exp (1 / 2) * Real.exp (1 / 2) = Real.exp 1 := by
        rw [← Real.exp_add]; norm_num
      nlinarith [Real.exp_pos (1 / 2)]
    exact this.le
  have hL₁ : 0 < L₁ := by unfold L₁; positivity
  have hZ₂ : 0 ≤ Z₂ := tsum_nonneg fun _ => by positivity
  obtain ⟨x₁, hx₁def⟩ : ∃ z : ℝ, z = 2 * C * Z₂ + 32 * Cd * L₁ * e + 64 * Cd * L₁ * C := ⟨_, rfl⟩
  have hx₁0 : 0 ≤ x₁ := by rw [hx₁def]; positivity
  obtain ⟨Λ, hΛdef⟩ : ∃ z : ℝ, z = 12 * x₁ + e * π * (32 * Cd + 40) + |V₂| + 5 := ⟨_, rfl⟩
  have hΛ5 : 5 ≤ Λ := by
    rw [hΛdef]
    have h1 := abs_nonneg V₂
    have h2 : 0 ≤ e * π * (32 * Cd + 40) := by positivity
    linarith
  obtain ⟨A, hAdef⟩ : ∃ z : ℝ, z = 2 * π * e * Z₂ ^ 2 + 2 * Z₂ + Λ + 5 := ⟨_, rfl⟩
  set N₁ := (Zeta23.Ncount 0 1 : ℝ)
  have hN₁ : 0 ≤ N₁ := Nat.cast_nonneg _
  obtain ⟨t₀, ht₀⟩ := eventually_atTop.mp eventually_Ncount_ge
  obtain ⟨T, hT2, hTA, hTt, hlogT⟩ := ((eventually_ge_atTop (2 : ℝ)).and ((eventually_ge_atTop A).and
    ((eventually_ge_atTop (2 * |t₀| + 2)).and (Real.tendsto_log_atTop.eventually_gt_atTop
      (1024 * π ^ 2 * (B + 5 + e / 2 * Z₂ + N₁)))))).exists
  have hT : 0 < T := by linarith
  have hT1 : 1 ≤ T := by linarith
  have hT2' : (4 : ℝ) ≤ T ^ 2 := by
    have := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hT2 2
    norm_num at this ⊢; linarith
  set δ := 1 / (2 * T) with hδdef
  have hδ : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 := by rw [hδdef, div_le_one (by positivity)]; linarith
  have hKδ := hK δ hδ hδ1
  have hCδ : C / δ = 2 * C * T := by rw [hδdef]; field_simp
  have hBδ : Bδ δ ≤ 2 * C * T * Z₂ := by have := PiLiKernel.Bδ_le hKδ hδ hδ1; rwa [hCδ] at this
  obtain ⟨F, hFdef⟩ : ∃ z : ℝ, z = 32 * Cd * L₁ * (e + 2 * C * T) := ⟨_, rfl⟩
  have hΦ : ∀ v : ℝ, ‖Φ δ v‖ ≤ F := fun v => by
    have h := PiLiKernel.integral_norm_fRL_le hC0 hCd hG hKδ hδ hδ1
    rw [hCδ] at h
    rw [hFdef, he_def]
    exact (norm_Φ_le v).trans h
  have hΦc : Continuous fun v : ℝ => Φ δ v :=
    continuous_const.mul (Zeta23.Taper.continuous_paperFT_ofReal (integrable_fRL hCd hG hδ hδ1))
  obtain ⟨X, hXdef⟩ : ∃ z : ℝ, z = 2 * C * T * Z₂ + F := ⟨_, rfl⟩
  have hXle : Bδ δ + F ≤ X := by rw [hXdef]; linarith
  have hX0 : 0 ≤ X := by rw [hXdef, hFdef]; positivity
  have hXx : X ≤ x₁ * T := by
    have h1 : 32 * Cd * L₁ * e ≤ 32 * Cd * L₁ * e * T := le_mul_of_one_le_right (by positivity) hT1
    have hL0 : (0:ℝ) ≤ 32 * Cd * L₁ := by positivity
    rw [hXdef, hFdef, hx₁def]; nlinarith
  -- the zeros with `|γ| < T`
  obtain ⟨S, hS⟩ := exists_window_finset T
  set MS := ∑ ρ ∈ S, (zeroMult (ρ : ℂ) : ℝ) / |(ρ : ℂ).im| with hMSdef
  have hMS : 0 ≤ MS := Finset.sum_nonneg fun _ _ => by positivity
  have hMST : MS ≤ T * Z₂ := MS_le hT.le S hS
  set Q : ℕ := ⌈2 * π * e * MS⌉₊ + 1 with hQdef
  have hQ : 0 < Q := Nat.succ_pos _
  have hQpos : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hQr : 2 * π * e * MS < Q := by
    have := Nat.le_ceil (2 * π * e * MS)
    rw [hQdef]; push_cast; linarith
  have hQle : (Q : ℝ) ≤ 2 * π * e * MS + 2 := by
    rw [hQdef]; push_cast
    linarith [Nat.ceil_lt_add_one (show 0 ≤ 2 * π * e * MS by positivity)]
  have hηMS : 2 * π / Q * e * MS ≤ 1 := by
    rw [show 2 * π / Q * e * MS = (2 * π * e * MS) / Q by ring, div_le_one hQpos]
    exact hQr.le
  -- Dirichlet alignment at `V = Λ T²`
  obtain ⟨V, hVdef⟩ : ∃ z : ℝ, z = Λ * T ^ 2 := ⟨_, rfl⟩
  have hV : 0 < V := by rw [hVdef]; positivity
  obtain ⟨d, hd1, hdQ, hal⟩ := exists_aligned S hQ V
  have hd1' : (1 : ℝ) ≤ d := by exact_mod_cast hd1
  obtain ⟨v₁, hv₁def⟩ : ∃ z : ℝ, z = (d : ℝ) * V + 1 / (2 * T) := ⟨_, rfl⟩
  have h1T : 1 / (2 * T) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) two_pos]; linarith
  have h1T0 : 0 < 1 / (2 * T) := by positivity
  have hVd : V ≤ (d : ℝ) * V := le_mul_of_one_le_left hV.le hd1'
  have hv₁V : V ≤ v₁ := by rw [hv₁def]; linarith
  have hv₁le : v₁ ≤ (d : ℝ) * V + 1 := by rw [hv₁def]; linarith
  have hV20 : (20 : ℝ) ≤ V := by
    rw [hVdef]
    calc (20 : ℝ) = 5 * 4 := by norm_num
      _ ≤ Λ * T ^ 2 := mul_le_mul hΛ5 hT2' (by norm_num) (by linarith)
  -- (i) the tails
  have hΛmul := lambda_mul hx₁0 (by positivity : (0:ℝ) ≤ e * π * (32 * Cd + 40)) hT2' hΛdef
  have hfar : 12 * x₁ * T ^ 2 + V₂ + 1 ≤ v₁ := by
    have h1 : 12 * x₁ * T ^ 2 + |V₂| * T ^ 2 + 5 * T ^ 2 ≤ V := by rw [hVdef]; exact hΛmul.2
    have h2 : V₂ ≤ |V₂| * T ^ 2 :=
      (le_abs_self V₂).trans (le_mul_of_one_le_right (abs_nonneg _) (by linarith))
    have h3 : 5 * T ^ 2 ≥ 1 := by linarith
    linarith
  obtain ⟨hY1, hY2, ht1, ht2⟩ := tail_arith hx₁0 hX0 hT2 hV₂ hXx hfar
  have htails := tails_le hT2 hX0 hY1 hY2 ht1 ht2
  -- (ii) the Γ-term after averaging
  have hv₁π : π ≤ v₁ := by
    have h := Real.pi_le_four
    linarith
  have hbig : e * π * (32 * Cd + 40) * T ^ 2 ≤ v₁ := by
    have h1 := (hΛmul.1 : e * π * (32 * Cd + 40) * T ^ 2 + 1 ≤ Λ * T ^ 2)
    rw [← hVdef] at h1
    linarith
  have hΓ : ‖∫ y, (W T y : ℂ) * Φ δ (v₁ + y)‖ ≤ 1 := by
    have h := norm_integral_W_Φ_le hCd hG hδ hδ1 hT1 hv₁π
    rw [← he_def] at h
    exact h.trans (gamma_le hCd hT2 he hbig)
  -- (iii) the coefficient at the aligned point
  have hv₁1 : 2 ≤ v₁ := by linarith
  have hkcard := card_le_sq S hS
  have hQle' : (Q : ℝ) ≤ 2 * π * e * Z₂ * T + 2 := by
    have h1 : 2 * π * e * MS ≤ 2 * π * e * (T * Z₂) :=
      mul_le_mul_of_nonneg_left hMST (by positivity)
    have h2 : 2 * π * e * (T * Z₂) = 2 * π * e * Z₂ * T := by ring
    linarith [hQle]
  have hT4 : (4 : ℝ) ≤ T := by
    rw [hAdef] at hTA
    have h1 : (0:ℝ) ≤ 2 * π * e * Z₂ ^ 2 + 2 * Z₂ := by positivity
    linarith
  have hlogv : Real.log v₁ ≤ T ^ 4 := by
    have hdQ' : (d : ℝ) ≤ (Q : ℝ) ^ S.card := by exact_mod_cast hdQ
    have hQk : (1:ℝ) ≤ (Q : ℝ) ^ S.card := one_le_pow₀ (by exact_mod_cast hQ)
    have hQT : (1:ℝ) ≤ (Q : ℝ) ^ S.card * T ^ 2 := by nlinarith
    have hv : v₁ ≤ (Q : ℝ) ^ S.card * ((Λ + 1) * T ^ 2) := by
      have h : (d : ℝ) * V ≤ (Q : ℝ) ^ S.card * V :=
        mul_le_mul_of_nonneg_right hdQ' hV.le
      have h1 : 1 / (2 * T) ≤ 1 := by linarith
      have h2 : (Q : ℝ) ^ S.card * ((Λ + 1) * T ^ 2) =
          (Q : ℝ) ^ S.card * V + (Q : ℝ) ^ S.card * T ^ 2 := by rw [hVdef]; ring
      rw [hv₁def, h2]
      linarith
    have hAT : Z₂ * (2 * π * e * Z₂) + 2 * Z₂ + (Λ + 1) ≤ T := by
      rw [hAdef] at hTA; nlinarith
    exact logv_le_pow4 hT1 (by linarith) hQ hv hkcard hZ₂ (by positivity) hQle'
      (by linarith) hAT
  have hloglog := loglog_le hT4 hv₁1 hlogv
  obtain ⟨D, hDdef⟩ : ∃ z : ℝ, z = 10 * e * c₀ * Real.log T := ⟨_, rfl⟩
  have hlogT0 : 0 < Real.log T := Real.log_pos (by linarith)
  have hD0 : 0 ≤ D := by rw [hDdef]; have := c₀_pos.le; positivity
  have hκD : ∀ v : ℝ, V₂ ≤ v → v ≤ 2 * v₁ → 2 * Real.exp (1 / 2) * κc (Real.exp (v + 1)) ≤ D := by
    intro v _ hv2
    have h1 : κc (Real.exp (v + 1)) ≤ κc (Real.exp (2 * v₁ + 1)) :=
      κc_mono (Real.exp_le_exp.mpr (by linarith))
    have hlog100 : Real.log 100 ≤ 2 * v₁ + 1 := by
      have := Real.log_le_sub_one_of_pos (show (0:ℝ) < 100 by norm_num)
      nlinarith
    rw [κc_exp hlog100] at h1
    have h2 : c₀ * Real.log (Real.log (2 * v₁ + 1)) ≤ c₀ * (5 * Real.log T) :=
      mul_le_mul_of_nonneg_left hloglog c₀_pos.le
    have h3 : κc (Real.exp (v + 1)) ≤ 5 * (c₀ * Real.log T) := by linarith
    rw [hDdef, ← he_def]
    calc 2 * e * κc (Real.exp (v + 1)) ≤ 2 * e * (5 * (c₀ * Real.log T)) :=
          mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = 10 * e * c₀ * Real.log T := by ring
  -- (iv) the two bounds on the Fejér average
  have hup' : ∀ v, V₂ ≤ v → v ≤ 2 * v₁ → (Zf δ v).re ≤ (B + D) + (Φ δ v).re := by
    intro v hv1 hv2
    have h := hup0 δ v hδ hδ1 hv1
    have := hκD v hv1 hv2
    linarith
  have hav := re_integral_le_rate hT hδ hδ1 (by linarith) hΦ hΦc hXle hup'
  have hΓre : (∫ y, (W T y : ℂ) * Φ δ (v₁ + y)).re ≤ 1 := by
    have := Complex.re_le_norm (∫ y, (W T y : ℂ) * Φ δ (v₁ + y))
    linarith
  have hlowS := re_sum_ge hT hδ hδ1 le_rfl S hS hal
  rw [← integral_W_Z hT hδ hδ1, ← Ncount_eq_sum_filter S hS, ← he_def, ← hMSdef] at hlowS
  have hv₁eq : (d : ℝ) * V + 1 / (2 * T) = v₁ := hv₁def.symm
  rw [hv₁eq] at hlowS
  have hηe : 2 * π / Q * e * MS ≤ 1 := hηMS
  -- (v) the zero count
  have hNlow := Ncount_lower hT4 ht₀ hTt (N₁ := N₁) rfl
  -- (vi) the contradiction
  have hDlog : D ≤ 20 * c₀ * Real.log T := by
    rw [hDdef]
    have h := mul_nonneg (mul_nonneg c₀_pos.le hlogT0.le) (by linarith : (0:ℝ) ≤ 2 - e)
    nlinarith [h]
  have hfinal : (Real.log T - 1) / (32 * π ^ 2) ≤ B + D + 3 + e / 2 * Z₂ + N₁ := by
    linarith only [hav, htails, hΓre, hlowS, hηe, hNlow]
  exact false_of_log he hB0 hZ₂ hN₁ hT4 hDlog hlogT hfinal

/-! ### Littlewood's rate, both sides -/

/-- **Under RH, `π(n) < Li(n) − c₀ √n log log log n / log n` for infinitely many `n`.** -/
theorem frequently_rate_lower_of_RH (hRH : RiemannHypothesis) :
    ∃ᶠ n : ℕ in atTop, (Nat.primeCounting n : ℝ) < Li n - κc n * √(n : ℝ) / Real.log n := by
  by_contra hcon
  rw [Filter.not_frequently] at hcon
  exact false_of_rate_lower hRH (hcon.mono fun n h => not_lt.mp h)

/-- **Littlewood's rate (lower side), unconditional.** -/
theorem frequently_rate_lower :
    ∃ᶠ n : ℕ in atTop, (Nat.primeCounting n : ℝ) < Li n - κc n * √(n : ℝ) / Real.log n := by
  by_cases hRH : RiemannHypothesis
  · exact frequently_rate_lower_of_RH hRH
  obtain ⟨θ, hθ, h⟩ := LeanClassics.PiLiOmegaPM.primeCounting_sub_Li_omega_pm_of_not_RH hRH
  have hb : ∀ n : ℕ, 100 ≤ n → κc n * √(n : ℝ) / Real.log n ≤ 1 * (n : ℝ) ^ θ := by
    intro n hn
    have hn100 : (100 : ℝ) ≤ n := by exact_mod_cast hn
    have hl : 0 < Real.log n := Real.log_pos (by linarith)
    have hκ := κc_le_log hn
    have h1 : κc n * √(n : ℝ) / Real.log n ≤ c₀ * √(n : ℝ) := by
      rw [div_le_iff₀ hl]
      have h2 := mul_le_mul_of_nonneg_right hκ (Real.sqrt_nonneg (n : ℝ))
      nlinarith [h2]
    have h3 : √(n : ℝ) ≤ (n : ℝ) ^ θ := by
      rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) hθ.le
    have h4 : (0:ℝ) ≤ (n : ℝ) ^ θ := by positivity
    nlinarith [c₀_pos, c₀_lt_one, Real.sqrt_nonneg (n : ℝ)]
  refine ((h 1).2.and_eventually (eventually_ge_atTop 100)).mono fun n hn => ?_
  linarith [hb n hn.2, hn.1]

/-- **Littlewood's rate, both sides, unconditional.** With `c₀ = 1/(1024 π²)` and
`ℓ₃(n) = log log log n`: `π(n) > Li(n) + c₀ √n ℓ₃(n)/log n` for infinitely many `n`, and
`π(n) < Li(n) − c₀ √n ℓ₃(n)/log n` for infinitely many `n`. -/
theorem primeCounting_sub_Li_rate_omega_pm :
    (∃ᶠ n : ℕ in atTop, Li n + κc n * √(n : ℝ) / Real.log n < Nat.primeCounting n) ∧
      (∃ᶠ n : ℕ in atTop, (Nat.primeCounting n : ℝ) < Li n - κc n * √(n : ℝ) / Real.log n) :=
  ⟨frequently_rate, frequently_rate_lower⟩

end LeanClassics.PiLiRateLower
