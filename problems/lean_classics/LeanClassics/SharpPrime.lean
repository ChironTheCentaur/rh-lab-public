import LeanClassics.PiLiRate

/-!
# The prime side without the `2 e^{1/2}` loss

`PiLiRate.prime_side_le_mono` bounds `c_v (P − M)` by `C₀ + 2 e^{1/2} κ(e^{v+1})`: it bounds `A − L` on all of
`[e^v, e^{v+1}]` and uses `log n ≥ v/2`. The weight `w δ v` lives on `[e^v, e^{v+δ}]` (`PiLiPrime.w_ne_zero`), and
there `log n ≥ v − 1`, so the factor is `e^{δ/2} v/(v − 1)`, which tends to `1` as `δ → 0`, `v → ∞`.
(Loss L4 of littlewood-sharp-2026-10-28/PLAN.md.)

* `prime_side_le_sharp`: `c_v (P − M) ≤ C₀ + e^{δ/2} (v/(v − 1)) κ(e^{v+1})`.
* `exists_re_Zf_ge_gen`: `PiLiRate.exists_re_Zf_ge` for any prime-side bound `C₀ + Q(δ, v)`, `Q ≥ 0`.
* `exists_re_Zf_ge_sharp`: under RH, `Re Z_δ(v) ≥ −B − e^{δ/2} (v/(v − 1)) κ(e^{v+1}) + Re Φ_δ(v)`.
-/

open MeasureTheory Complex Set Filter Topology
open scoped Real

noncomputable section

namespace LeanClassics.SharpPrime

open LeanClassics.PiLiTest LeanClassics.PiLiPrime LeanClassics.PiLiEF LeanClassics.PiLiFejer
  LeanClassics.PiLiIngham LeanClassics.PiLiSqrt LeanClassics.PiLiRate
open LeanClassics.PiLiOmegaPM (Li)
open Zeta23 Zeta23.XiPrime Zeta23.XiPrime.ZeroFree
open ArithmeticFunction (vonMangoldt)

local notation "𝒵" => zetaZeroConfig.carrier

variable {δ v : ℝ}

/-- `P − M ≤ B` when `A − L ≤ B` on `[e^v, e^{v+δ}]` (the support of the weight). -/
lemma P_sub_M_le_δ (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hv : 2 ≤ v) {B : ℝ}
    (hB : ∀ x, Real.exp v ≤ x → x ≤ Real.exp (v + δ) → A x - L x ≤ B) :
    (∫ t in Ioc 2 (Real.exp (v + 1)), w δ v t * A t)
      - ∫ x in (1 : ℝ)..Real.exp (v + 1), w δ v x * L x ≤ B := by
  set X := Real.exp (v + 1) with hXdef
  have hX : (2 : ℝ) ≤ X := two_le_exp (by linarith)
  have hwL : ∀ a b : ℝ, 0 < a → 0 < b → IntervalIntegrable (fun x => w δ v x * L x) volume a b :=
    fun a b ha hb => (continuousOn_w.mul continuous_L.continuousOn |>.mono
      fun x hx => (lt_min ha hb).trans_le hx.1 : ContinuousOn _ (uIcc a b)).intervalIntegrable
  have hM : ∫ x in (1 : ℝ)..X, w δ v x * L x = ∫ x in (2 : ℝ)..X, w δ v x * L x := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := 2) (hwL 1 2 one_pos two_pos)
      (hwL 2 X two_pos (by positivity))]
    have : ∫ x in (1 : ℝ)..2, w δ v x * L x = 0 := by
      rw [← intervalIntegral.integral_zero (a := (1 : ℝ)) (b := 2) (μ := volume)]
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [uIcc_of_le (by norm_num)] at hx
      by_cases hw : w δ v x = 0
      · simp [hw]
      · have := (w_ne_zero hδ (by linarith [hx.1]) hw).1
        have hev : (2 : ℝ) < Real.exp v := by linarith [Real.add_one_le_exp v]
        linarith [hx.2]
    rw [this, zero_add]
  have hwA : IntervalIntegrable (fun x => w δ v x * A x) volume 2 X := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hX]
    unfold A
    exact integrableOn_mul_sum_Icc (𝕜 := ℝ) (fun k : ℕ => vonMangoldt k / Real.log k)
      (m := 0) (by norm_num) ((continuousOn_w.mono fun x hx => by
        simp only [mem_Ioi]; linarith [hx.1]).integrableOn_Icc)
  rw [hM, ← intervalIntegral.integral_of_le hX, ← intervalIntegral.integral_sub hwA
    (hwL 2 X two_pos (by positivity))]
  calc ∫ x in (2 : ℝ)..X, w δ v x * A x - w δ v x * L x
      ≤ ∫ x in (2 : ℝ)..X, w δ v x * B := by
        refine intervalIntegral.integral_mono_on hX (hwA.sub (hwL 2 X two_pos (by positivity)))
          ((intervalIntegrable_w two_pos (by positivity)).mul_const B) fun x hx => ?_
        rw [← mul_sub]
        by_cases hw : w δ v x = 0
        · simp [hw]
        · have hx0 : 0 < x := by linarith [hx.1]
          have h := w_ne_zero hδ hx0 hw
          exact mul_le_mul_of_nonneg_left (hB x h.1 h.2) (w_nonneg hδ hx0)
    _ = B := by rw [intervalIntegral.integral_mul_const, hXdef, integral_w hδ hδ1 hv, one_mul]

/-- `A − L ≤ D e^{(v+δ)/2}/(v − 1) + |L 2| + |a|` on `[e^v, e^{v+δ}]`. -/
lemma A_sub_L_le_sharp {D a : ℝ} {N : ℕ} (hD : 0 ≤ D) (hδ : 0 < δ)
    (hN : ∀ n : ℕ, N ≤ n → (n : ℝ) ≤ Real.exp (v + δ) →
      PiLiOmega.Pi n ≤ Li n + a + D * √(n : ℝ) / Real.log n)
    (hv : 2 ≤ v) (hvN : (N : ℝ) + 1 ≤ Real.exp v) {x : ℝ} (hx1 : Real.exp v ≤ x)
    (hx2 : x ≤ Real.exp (v + δ)) :
    A x - L x ≤ D * Real.exp ((v + δ) / 2) / (v - 1) + (|L 2| + |a|) := by
  set n := ⌊x⌋₊ with hn
  have hx0 : 0 ≤ x := (Real.exp_pos v).le.trans hx1
  have hnx : (n : ℝ) ≤ x := Nat.floor_le hx0
  have hxn : x - 1 < n := Nat.sub_one_lt_floor x
  have hNn : N ≤ n := Nat.le_floor (by linarith)
  -- `e^{v−1} ≤ e^v − 1 < n`
  have hev1 : Real.exp (v - 1) + 1 ≤ Real.exp v := by
    have e : Real.exp v = Real.exp (v - 1) * Real.exp 1 := by rw [← Real.exp_add]; ring_nf
    have h1 : (1 : ℝ) ≤ Real.exp (v - 1) := Real.one_le_exp (by linarith)
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    rw [e]; nlinarith
  have hn2 : Real.exp (v - 1) ≤ n := by linarith
  have hn2' : (2 : ℝ) ≤ n := (two_le_exp (by linarith)).trans hn2
  have hlog : v - 1 ≤ Real.log n := (Real.le_log_iff_exp_le (by linarith)).mpr hn2
  have hsqrt : √(n : ℝ) ≤ Real.exp ((v + δ) / 2) := by
    rw [Real.exp_half]; exact Real.sqrt_le_sqrt (hnx.trans hx2)
  have h1 := hN n hNn (hnx.trans hx2)
  have h3 : D * √(n : ℝ) / Real.log n ≤ D * Real.exp ((v + δ) / 2) / (v - 1) := by
    rw [mul_div_assoc, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (div_le_div₀ (by positivity) hsqrt (by linarith) hlog) hD
  have h4 := Li_mono hn2' hnx
  rw [A_eq, L_eq x (hn2'.trans hnx)]
  linarith [neg_abs_le (L 2), le_abs_self a]

/-- **Prime side, sharp.** If `π(n) ≤ Li(n) + κ(n) √n/log n` for all large `n` (`κ ≥ 0` monotone), then
`c_v (P − M) ≤ C₀ + e^{δ/2} (v/(v − 1)) κ(e^{v+1})` for every `δ ∈ (0, 1]` and every large `v`. -/
theorem prime_side_le_sharp {κ : ℝ → ℝ} (hκ0 : ∀ x, 0 ≤ κ x) (hκ : Monotone κ)
    (hπ : ∀ᶠ n : ℕ in atTop, (Nat.primeCounting n : ℝ) ≤ Li n + κ n * √(n : ℝ) / Real.log n) :
    ∃ C₀ V₀ : ℝ, 2 ≤ V₀ ∧ ∀ δ v : ℝ, 0 < δ → δ ≤ 1 → V₀ ≤ v →
      cv v * (∑ k ∈ Finset.Icc 0 ⌊Real.exp (v + 1)⌋₊, vonMangoldt k * φ δ v (Real.log k)
        - ∫ u, Real.exp u * φ δ v u) ≤
        C₀ + Real.exp (δ / 2) * (v / (v - 1)) * κ (Real.exp (v + 1)) := by
  obtain ⟨C, hC0, hC⟩ := Pi_sub_primeCounting_le
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hC.and hπ)
  refine ⟨2 * C * Real.exp (1 / 2) + |L 2|, max 2 (Real.log (N + 1)),
    le_max_left _ _, fun δ v hδ hδ1 hv => ?_⟩
  set K := κ (Real.exp (v + 1))
  have hK : 0 ≤ K := hκ0 _
  have hN' : ∀ n : ℕ, N ≤ n → (n : ℝ) ≤ Real.exp (v + δ) →
      PiLiOmega.Pi n ≤ Li n + 0 + (C + K) * √(n : ℝ) / Real.log n := by
    intro n hn hnv
    obtain ⟨h1, h2⟩ := hN n hn
    have hs : 0 ≤ √(n : ℝ) / Real.log n := div_nonneg (Real.sqrt_nonneg _) (Real.log_natCast_nonneg n)
    have h3 : κ n * √(n : ℝ) / Real.log n ≤ K * √(n : ℝ) / Real.log n := by
      rw [mul_div_assoc, mul_div_assoc]
      exact mul_le_mul_of_nonneg_right (hκ (hnv.trans (Real.exp_le_exp.mpr (by linarith)))) hs
    rw [add_mul, add_div]; linarith
  have hv2 : 2 ≤ v := (le_max_left _ _).trans hv
  have hvN : (N : ℝ) + 1 ≤ Real.exp v := by
    rw [← Real.exp_log (by positivity : (0 : ℝ) < N + 1)]
    exact Real.exp_le_exp.mpr ((le_max_right _ _).trans hv)
  rw [sum_eq_integral hδ hδ1 hv2, integral_exp_mul_φ hδ hδ1 hv2]
  have hPM := P_sub_M_le_δ hδ hδ1 hv2 fun x hx1 hx2 =>
    A_sub_L_le_sharp (by positivity) hδ hN' hv2 hvN hx1 hx2
  simp only [abs_zero, add_zero] at hPM
  have e : Real.exp (-(v / 2)) * Real.exp ((v + δ) / 2) = Real.exp (δ / 2) := by
    rw [← Real.exp_add]; ring_nf
  have hvpos : 0 < v := by linarith
  have hv1 : 0 < v - 1 := by linarith
  have hq : Real.exp (δ / 2) * (v / (v - 1)) ≤ 2 * Real.exp (1 / 2) := by
    have h1 : Real.exp (δ / 2) ≤ Real.exp (1 / 2) := Real.exp_le_exp.mpr (by linarith)
    have h2 : v / (v - 1) ≤ 2 := by rw [div_le_iff₀ hv1]; linarith
    have h3 : 0 ≤ v / (v - 1) := by positivity
    nlinarith [Real.exp_pos (δ / 2), Real.exp_pos (1 / 2)]
  calc cv v * _ ≤ cv v * ((C + K) * Real.exp ((v + δ) / 2) / (v - 1) + |L 2|) :=
        mul_le_mul_of_nonneg_left hPM (cv_nonneg hvpos.le)
    _ = (C + K) * (Real.exp (δ / 2) * (v / (v - 1))) + cv v * |L 2| := by
        rw [mul_add, ← e, cv]; field_simp
    _ ≤ C * (2 * Real.exp (1 / 2)) + K * (Real.exp (δ / 2) * (v / (v - 1))) + |L 2| := by
        have h1 := cv_le_one hvpos.le
        have h2 : 0 ≤ |L 2| := abs_nonneg _
        have h3 := mul_le_mul_of_nonneg_right h1 h2
        have h4 := mul_le_mul_of_nonneg_left hq hC0
        nlinarith
    _ = 2 * C * Real.exp (1 / 2) + |L 2| + Real.exp (δ / 2) * (v / (v - 1)) * K := by ring

/-- **`PiLiRate.exists_re_Zf_ge` for a general prime-side bound.** -/
theorem exists_re_Zf_ge_gen (hRH : RiemannHypothesis) {Q : ℝ → ℝ → ℝ} (hQ0 : ∀ δ v, 0 ≤ Q δ v)
    (hP : ∃ C₀ V₀ : ℝ, 2 ≤ V₀ ∧ ∀ δ v : ℝ, 0 < δ → δ ≤ 1 → V₀ ≤ v →
      cv v * (∑ k ∈ Finset.Icc 0 ⌊Real.exp (v + 1)⌋₊, vonMangoldt k * φ δ v (Real.log k)
        - ∫ u, Real.exp u * φ δ v u) ≤ C₀ + Q δ v) :
    ∃ B V₂ : ℝ, 0 ≤ B ∧ 2 ≤ V₂ ∧ ∀ δ v : ℝ, 0 < δ → δ ≤ 1 → V₂ ≤ v →
      -B - Q δ v + (Φ δ v).re ≤ (Zf δ v).re := by
  obtain ⟨C₀, V₀, hV₀, hP⟩ := hP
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
  have hR : R.re ≤ εv Cσ c v * Z₂ :=
    (Complex.re_le_norm R).trans (norm_tsum_rterm_le hC hσC hc1 hc hδ hδ1 hv2)
  have hcv : 0 ≤ cv v := cv_nonneg (by linarith)
  have hH : -‖H‖ ≤ H.re := by linarith [Complex.abs_re_le_norm H, neg_abs_le H.re]
  have hHn := mul_le_mul_of_nonneg_left (norm_paperFT_kv_I_half_le hσ hδ hδ1 hv2) hcv
  have hGd := norm_cv_Gv_sub_le hC hσC hc1 hc hCd hG hδ hδ1 hv2
  have hGre : (Φ δ v).re - 16 * Cd * L₁ * εv Cσ c v ≤ ((cv v : ℂ) * Gv δ v).re := by
    have := Complex.abs_re_le_norm ((cv v : ℂ) * Gv δ v - Φ δ v)
    rw [Complex.sub_re] at this
    simp only [Φ] at this ⊢
    linarith [neg_abs_le (((cv v : ℂ) * Gv δ v).re - ((1 / (2 * π) : ℂ) * paperFT (fRL δ) v).re)]
  have hκv := hQ0 δ v
  rw [hZ, Complex.sub_re, Complex.add_re, Complex.re_ofReal_mul, Complex.add_re, Complex.ofReal_re]
  have h1 := mul_le_mul_of_nonneg_left hH hcv
  have hPM : -(C₀ + Q δ v) ≤ cv v * (M - P) := by
    have : cv v * (M - P) = -(cv v * (P - M)) := by ring
    rw [this]; exact neg_le_neg hPv
  nlinarith [le_abs_self C₀]

/-- **Under RH, `Re Z ≥ −B − e^{δ/2} (v/(v − 1)) κ(e^{v+1}) + Re Φ`** for `v ≥ V₂`. -/
theorem exists_re_Zf_ge_sharp (hRH : RiemannHypothesis) {κ : ℝ → ℝ} (hκ0 : ∀ x, 0 ≤ κ x) (hκ : Monotone κ)
    (hπ : ∀ᶠ n : ℕ in atTop, (Nat.primeCounting n : ℝ) ≤ Li n + κ n * √(n : ℝ) / Real.log n) :
    ∃ B V₂ : ℝ, 0 ≤ B ∧ 2 ≤ V₂ ∧ ∀ δ v : ℝ, 0 < δ → δ ≤ 1 → V₂ ≤ v →
      -B - Real.exp (δ / 2) * (v / (v - 1)) * κ (Real.exp (v + 1)) + (Φ δ v).re ≤ (Zf δ v).re := by
  obtain ⟨C₀, V₀, hV₀, hP⟩ := prime_side_le_sharp hκ0 hκ hπ
  obtain ⟨B, V₂, hB, hV₂, h⟩ := exists_re_Zf_ge_gen hRH
    (Q := fun δ v => Real.exp (δ / 2) * (max (v / (v - 1)) 0) * κ (Real.exp (v + 1)))
    (fun δ v => by have := hκ0 (Real.exp (v + 1)); positivity)
    ⟨C₀, V₀, hV₀, fun δ v hδ hδ1 hv => by
      have hv1 : 0 ≤ v / (v - 1) := div_nonneg (by linarith) (by linarith)
      simp only [max_eq_left hv1]; exact hP δ v hδ hδ1 hv⟩
  refine ⟨B, max V₂ V₀, hB, hV₂.trans (le_max_left _ _), fun δ v hδ hδ1 hv => ?_⟩
  have hv1 : 0 ≤ v / (v - 1) :=
    div_nonneg (by linarith [hV₀.trans ((le_max_right _ _).trans hv)])
      (by linarith [hV₀.trans ((le_max_right _ _).trans hv)])
  have := h δ v hδ hδ1 ((le_max_left _ _).trans hv)
  simp only [max_eq_left hv1] at this
  exact this

end LeanClassics.SharpPrime
