import LeanClassics.PiLiSqrt
import LeanClassics.PiLiRL
import LeanClassics.PiLiTails

/-!
# Littlewood's rate: `π(x) − Li(x) = Ω₊(√x log log log x / log x)`

Rung 3b. Ingham's method with every threshold explicit in `T`:

* `prime_side_le_mono`: a prime-side bound `π(n) ≤ Li(n) + κ(n) √n/log n` with `κ` monotone gives
  `c_v (P − M) ≤ C₀ + 2 e^{1/2} κ(e^{v+1})` (`C₀` independent of `δ`, `v`, `κ`);
* `exists_re_Zf_ge`: under RH, `Re Z_δ(v) ≥ −B − 2e^{1/2} κ(e^{v+1}) + Re Φ_δ(v)` for `v ≥ V₂`, with `B`, `V₂`
  independent of `δ`, where `Φ_δ(v) = (2π)⁻¹ f̂_RL,δ(v)` is the Γ-term, kept exact.
-/

open MeasureTheory Complex Set Filter Topology
open scoped Real

noncomputable section

namespace LeanClassics.PiLiRate

open LeanClassics.PiLiTest LeanClassics.PiLiPrime LeanClassics.PiLiEF LeanClassics.PiLiFejer
  LeanClassics.PiLiIngham LeanClassics.PiLiSqrt
open LeanClassics.PiLiOmegaPM (Li)
open Zeta23 Zeta23.XiPrime Zeta23.XiPrime.ZeroFree
open ArithmeticFunction (vonMangoldt)

local notation "𝒵" => zetaZeroConfig.carrier

variable {δ v T : ℝ}

/-! ### The prime side with a growing coefficient -/

/-- `A − L ≤ 2D e^{(v+1)/2}/v + C` on `[e^v, e^{v+1}]` when `Π(n) ≤ Li(n) + a + D √n/log n` for
`N ≤ n ≤ e^{v+1}`. -/
lemma A_sub_L_le_mono {D a : ℝ} {N : ℕ} (hD : 0 ≤ D)
    (hN : ∀ n : ℕ, N ≤ n → (n : ℝ) ≤ Real.exp (v + 1) →
      PiLiOmega.Pi n ≤ Li n + a + D * √(n : ℝ) / Real.log n)
    (hv : 2 ≤ v) (hvN : (N : ℝ) + 1 ≤ Real.exp v) {x : ℝ} (hx1 : Real.exp v ≤ x)
    (hx2 : x ≤ Real.exp (v + 1)) :
    A x - L x ≤ 2 * D * Real.exp ((v + 1) / 2) / v + (|L 2| + |a|) := by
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
  have h4 := Li_mono hn2' hnx
  rw [A_eq, L_eq x (hn2'.trans hnx)]
  linarith [neg_abs_le (L 2), le_abs_self a]

/-- **Prime side with a monotone coefficient.** If `π(n) ≤ Li(n) + κ(n) √n/log n` for all large `n`, with `κ`
nonnegative and monotone, then `c_v (P − M) ≤ C₀ + 2 e^{1/2} κ(e^{v+1})` for every `δ ∈ (0, 1]` and every
large `v`. -/
theorem prime_side_le_mono {κ : ℝ → ℝ} (hκ0 : ∀ x, 0 ≤ κ x) (hκ : Monotone κ)
    (hπ : ∀ᶠ n : ℕ in atTop, (Nat.primeCounting n : ℝ) ≤ Li n + κ n * √(n : ℝ) / Real.log n) :
    ∃ C₀ V₀ : ℝ, 2 ≤ V₀ ∧ ∀ δ v : ℝ, 0 < δ → δ ≤ 1 → V₀ ≤ v →
      cv v * (∑ k ∈ Finset.Icc 0 ⌊Real.exp (v + 1)⌋₊, vonMangoldt k * φ δ v (Real.log k)
        - ∫ u, Real.exp u * φ δ v u) ≤ C₀ + 2 * Real.exp (1 / 2) * κ (Real.exp (v + 1)) := by
  obtain ⟨C, hC0, hC⟩ := Pi_sub_primeCounting_le
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hC.and hπ)
  refine ⟨2 * C * Real.exp (1 / 2) + |L 2|, max 2 (Real.log (N + 1)),
    le_max_left _ _, fun δ v hδ hδ1 hv => ?_⟩
  set K := κ (Real.exp (v + 1))
  have hK : 0 ≤ K := hκ0 _
  have hN' : ∀ n : ℕ, N ≤ n → (n : ℝ) ≤ Real.exp (v + 1) →
      PiLiOmega.Pi n ≤ Li n + 0 + (C + K) * √(n : ℝ) / Real.log n := by
    intro n hn hnv
    obtain ⟨h1, h2⟩ := hN n hn
    have hs : 0 ≤ √(n : ℝ) / Real.log n := div_nonneg (Real.sqrt_nonneg _) (Real.log_natCast_nonneg n)
    have h3 : κ n * √(n : ℝ) / Real.log n ≤ K * √(n : ℝ) / Real.log n := by
      rw [mul_div_assoc, mul_div_assoc]; exact mul_le_mul_of_nonneg_right (hκ hnv) hs
    rw [add_mul, add_div]; linarith
  have hv2 : 2 ≤ v := (le_max_left _ _).trans hv
  have hvN : (N : ℝ) + 1 ≤ Real.exp v := by
    rw [← Real.exp_log (by positivity : (0 : ℝ) < N + 1)]
    exact Real.exp_le_exp.mpr ((le_max_right _ _).trans hv)
  rw [sum_eq_integral hδ hδ1 hv2, integral_exp_mul_φ hδ hδ1 hv2]
  have hPM := P_sub_M_le hδ hδ1 hv2 fun x hx1 hx2 =>
    A_sub_L_le_mono (by positivity) hN' hv2 hvN hx1 hx2
  simp only [abs_zero, add_zero] at hPM
  have e : Real.exp (-(v / 2)) * Real.exp ((v + 1) / 2) = Real.exp (1 / 2) := by
    rw [← Real.exp_add]; ring_nf
  have hvpos : 0 < v := by linarith
  calc cv v * _ ≤ cv v * (2 * (C + K) * Real.exp ((v + 1) / 2) / v + |L 2|) :=
        mul_le_mul_of_nonneg_left hPM (cv_nonneg hvpos.le)
    _ = 2 * (C + K) * Real.exp (1 / 2) + cv v * |L 2| := by
        rw [mul_add, ← e, cv]; field_simp
    _ ≤ 2 * (C + K) * Real.exp (1 / 2) + |L 2| := by
        have h1 := cv_le_one hvpos.le
        have h2 : 0 ≤ |L 2| := abs_nonneg _
        have h3 := mul_le_mul_of_nonneg_right h1 h2
        linarith
    _ = 2 * C * Real.exp (1 / 2) + |L 2| + 2 * Real.exp (1 / 2) * K := by ring

/-! ### The Γ-term, kept exact -/

/-- `‖c_v Γ_v − (2π)⁻¹ f̂_RL(v)‖ ≤ 16 C_d L₁ ε(v)` (the decomposition inside `PiLiEF.cv_norm_Gv_le`). -/
lemma norm_cv_Gv_sub_le {Cσ c Cd : ℝ} (hC : 1 ≤ Cσ)
    (hσC : ∀ u, u ≤ 1 → |deriv σ u| ≤ Cσ ∧ |deriv (deriv σ) u| ≤ Cσ) (hc1 : 1 ≤ c)
    (hc : ∀ u, |deriv Real.smoothTransition u| ≤ c ∧ |deriv (deriv Real.smoothTransition) u| ≤ c)
    (hCd : 0 < Cd) (hG : ∀ r : ℝ, |EF.gammaBracket r| ≤ Cd * Real.log (2 + |r|))
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hv : 2 ≤ v) :
    ‖(cv v : ℂ) * Gv δ v - (1 / (2 * π) : ℂ) * paperFT (fRL δ) v‖ ≤ 16 * Cd * L₁ * εv Cσ c v := by
  set F : ℝ → ℂ := fun r => (cv v : ℂ) * paperFT (kv δ v) r * (EF.gammaBracket r : ℂ) with hF
  set A : ℝ → ℂ := fun r => fRL δ r * cexp (I * v * r) with hA
  set B : ℝ → ℂ := fun r => rterm δ v r * (EF.gammaBracket r : ℂ) with hB
  have hFAB : ∀ r, F r = A r + B r := fun r => by
    simp only [hF, hA, hB, fRL]
    rw [cv_mul_paperFT hδ hδ1 hv, zterm]
    ring_nf
  have hFc : Continuous F :=
    (continuous_const.mul (Zeta23.Taper.continuous_paperFT_ofReal (integrable_kv hδ hδ1 hv))).mul continuous_G
  have hAi : Integrable A := by
    refine (integrable_fRL hCd hG hδ hδ1).mul_bdd (c := 1) ?_ ?_
    · exact (Continuous.aestronglyMeasurable (by fun_prop))
    · exact Eventually.of_forall fun r => by
        rw [show I * (v : ℂ) * r = ((v * r : ℝ) : ℂ) * I by push_cast; ring, Complex.norm_exp_ofReal_mul_I]
  have hAc : Continuous A := (continuous_fRL hδ hδ1).mul (by fun_prop)
  have hBc : Continuous B := by
    have : B = fun r => F r - A r := funext fun r => by rw [hFAB r]; ring
    rw [this]; exact hFc.sub hAc
  have hε0 := εv_nonneg hC hσC hc1 hc hv
  have hBb : ∀ r, ‖B r‖ ≤ 4 * Cd * L₁ * εv Cσ c v * (1 + |r| / 1) ^ (-(3 / 2 : ℝ)) := fun r => by
    have h1 := norm_rterm_le hC hσC hc1 hc hδ hδ1 hv r
    have h2 := one_add_abs_le_norm r
    have hw := log_div_le r
    have hl0 : 0 ≤ Real.log (2 + |r|) := Real.log_nonneg (by linarith [abs_nonneg r])
    simp only [hB, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hsq : 1 + r ^ 2 ≤ (1 + |r|) ^ 2 := by nlinarith [abs_nonneg r, sq_abs r]
    have hr : ‖rterm δ v r‖ * (1 + r ^ 2) ≤ 4 * εv Cσ c v := by
      have : ‖rterm δ v r‖ * ((1 + |r|) * ((1 + |r|) / 4)) ≤ εv Cσ c v :=
        le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 (by positivity))
          (norm_nonneg _)) h1
      nlinarith [norm_nonneg (rterm δ v r)]
    calc ‖rterm δ v r‖ * |EF.gammaBracket r|
        ≤ ‖rterm δ v r‖ * (Cd * Real.log (2 + |r|)) :=
          mul_le_mul_of_nonneg_left (hG r) (norm_nonneg _)
      _ = ‖rterm δ v r‖ * (1 + r ^ 2) * Cd * (Real.log (2 + |r|) / (1 + r ^ 2)) := by
          field_simp
      _ ≤ 4 * εv Cσ c v * Cd * (L₁ * (1 + |r| / 1) ^ (-(3 / 2 : ℝ))) := by
          gcongr
      _ = _ := by ring
  have hBi : Integrable B :=
    Integrable.mono' ((LeanClassics.Cramer.integrable_rpow_abs one_pos).const_mul _)
      hBc.aestronglyMeasurable (Eventually.of_forall hBb)
  have hGv : (cv v : ℂ) * Gv δ v = (1 / (2 * π) : ℂ) * ∫ r, F r := by
    rw [Gv, mul_left_comm, ← EF.cintegral_const_mul]
    congr 2; ext r; simp only [hF]; ring
  have hint : ∫ r, F r = paperFT (fRL δ) v + ∫ r, B r := by
    rw [integral_congr_ae (Eventually.of_forall hFAB), integral_add hAi hBi, paperFT_def]
  have hBn : ‖∫ r, B r‖ ≤ 16 * Cd * L₁ * εv Cσ c v := by
    refine (norm_integral_le_of_norm_le
      ((LeanClassics.Cramer.integrable_rpow_abs one_pos).const_mul _) (Eventually.of_forall hBb)).trans
      (le_of_eq ?_)
    rw [integral_const_mul, LeanClassics.Cramer.integral_rpow_abs one_pos]; ring
  have hc2 : ‖(1 / (2 * π) : ℂ)‖ ≤ 1 := by
    rw [show (1 / (2 * π) : ℂ) = ((1 / (2 * π) : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    rw [div_le_one (by positivity)]; linarith [Real.pi_gt_three]
  rw [hGv, hint, mul_add, add_sub_cancel_left, norm_mul]
  calc ‖(1 / (2 * π) : ℂ)‖ * ‖∫ r, B r‖ ≤ 1 * (16 * Cd * L₁ * εv Cσ c v) :=
        mul_le_mul hc2 hBn (norm_nonneg _) zero_le_one
    _ = _ := one_mul _

/-- The Γ-term `Φ_δ(v) = (2π)⁻¹ f̂_RL,δ(v)`. -/
def Φ (δ v : ℝ) : ℂ := (1 / (2 * π) : ℂ) * paperFT (fRL δ) v

/-- **Under RH, the prime-side bound gives `Re Z ≥ −B − 2e^{1/2} κ(e^{v+1}) + Re Φ`** for `v ≥ V₂`, with `B`
and `V₂` independent of `δ ∈ (0, 1]`. -/
theorem exists_re_Zf_ge (hRH : RiemannHypothesis) {κ : ℝ → ℝ} (hκ0 : ∀ x, 0 ≤ κ x) (hκ : Monotone κ)
    (hπ : ∀ᶠ n : ℕ in atTop, (Nat.primeCounting n : ℝ) ≤ Li n + κ n * √(n : ℝ) / Real.log n) :
    ∃ B V₂ : ℝ, 0 ≤ B ∧ 2 ≤ V₂ ∧ ∀ δ v : ℝ, 0 < δ → δ ≤ 1 → V₂ ≤ v →
      -B - 2 * Real.exp (1 / 2) * κ (Real.exp (v + 1)) + (Φ δ v).re ≤ (Zf δ v).re := by
  obtain ⟨C₀, V₀, hV₀, hP⟩ := prime_side_le_mono hκ0 hκ hπ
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
  have hκv := hκ0 (Real.exp (v + 1))
  rw [hZ, Complex.sub_re, Complex.add_re, Complex.re_ofReal_mul, Complex.add_re, Complex.ofReal_re]
  have h1 := mul_le_mul_of_nonneg_left hH hcv
  have hPM : -(C₀ + 2 * Real.exp (1 / 2) * κ (Real.exp (v + 1))) ≤ cv v * (M - P) := by
    have : cv v * (M - P) = -(cv v * (P - M)) := by ring
    rw [this]; exact neg_le_neg hPv
  nlinarith [le_abs_self C₀]

/-! ### The Fejér average at a far point -/

lemma norm_paperFT_le {f : ℝ → ℂ} (v : ℝ) : ‖paperFT f v‖ ≤ ∫ r, ‖f r‖ := by
  rw [paperFT_def]
  refine (norm_integral_le_integral_norm _).trans (le_of_eq (integral_congr_ae
    (Eventually.of_forall fun r => ?_)))
  simp only
  rw [norm_mul, show I * (v : ℂ) * (r : ℂ) = ((v * r : ℝ) : ℂ) * I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I, mul_one]

lemma norm_Φ_le (v : ℝ) : ‖Φ δ v‖ ≤ ∫ r, ‖fRL δ r‖ := by
  have hc2 : ‖(1 / (2 * π) : ℂ)‖ ≤ 1 := by
    rw [show (1 / (2 * π) : ℂ) = ((1 / (2 * π) : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    rw [div_le_one (by positivity)]; linarith [Real.pi_gt_three]
  rw [Φ, norm_mul]
  calc ‖(1 / (2 * π) : ℂ)‖ * ‖paperFT (fRL δ) v‖ ≤ 1 * ∫ r, ‖fRL δ r‖ :=
        mul_le_mul hc2 (norm_paperFT_le v) (norm_nonneg _) zero_le_one
    _ = _ := one_mul _

/-- **Lower bound for the Fejér average.** If `Re Z(v) ≥ −(B + D) + Re Φ(v)` on `[V₂, 2v₁]`, then
`Re ∫ W_T(y) Z(v₁ + y) dy ≥ −(B + D) + Re ∫ W_T(y) Φ(v₁ + y) dy − X (∫_{y < V₂ − v₁} W_T + ∫_{y > v₁} W_T)`
for any `X ≥ B_δ + sup |Φ|`. -/
theorem re_integral_ge_rate (hT : 0 < T) (hδ : 0 < δ) (hδ1 : δ ≤ 1) {B D V₂ v₁ F X : ℝ}
    (hBD : 0 ≤ B + D) (hΦ : ∀ v : ℝ, ‖Φ δ v‖ ≤ F) (hΦc : Continuous fun v : ℝ => Φ δ v)
    (hX : Bδ δ + F ≤ X)
    (hlow : ∀ v, V₂ ≤ v → v ≤ 2 * v₁ → -(B + D) + (Φ δ v).re ≤ (Zf δ v).re) :
    -(B + D) + (∫ y, (W T y : ℂ) * Φ δ (v₁ + y)).re
        - X * ((∫ y, (Iio (V₂ - v₁)).indicator (W T) y) + ∫ y, (Ioi v₁).indicator (W T) y) ≤
      (∫ y, (W T y : ℂ) * Zf δ (v₁ + y)).re := by
  have hF0 : 0 ≤ F := (norm_nonneg _).trans (hΦ 0)
  have hBδ0 := Bδ_nonneg (δ := δ)
  have hX0 : 0 ≤ X := by linarith
  -- complex integrands and their real parts
  have hreal : ∀ {G : ℝ → ℂ} {M : ℝ}, Continuous G → (∀ v, ‖G v‖ ≤ M) →
      Integrable (fun y => (W T y : ℂ) * G (v₁ + y)) ∧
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
    refine ⟨hint, ?_, ?_⟩
    · refine Integrable.mono' ((integrable_W hT).mul_const M)
        (measurable_W.aestronglyMeasurable.mul (Complex.continuous_re.comp hc).aestronglyMeasurable)
        (Eventually.of_forall fun y => ?_)
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (W_nonneg hT y)]
      exact mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans (hM _)) (W_nonneg hT y)
    · have h := integral_re hint
      simp only [RCLike.re_to_complex] at h
      rw [← h]
      congr 1; ext y; rw [Complex.re_ofReal_mul]
  obtain ⟨-, hZi, hZre⟩ := hreal (continuous_Zf hδ hδ1) (norm_Zf_le hδ hδ1)
  obtain ⟨-, hΦi, hΦre⟩ := hreal hΦc hΦ
  rw [hZre, hΦre]
  have hI := (integrable_W hT).indicator (measurableSet_Iio (a := V₂ - v₁))
  have hO := (integrable_W hT).indicator (measurableSet_Ioi (a := v₁))
  have hpt : ∀ y, W T y * (-(B + D)) + W T y * (Φ δ (v₁ + y)).re
      - X * ((Iio (V₂ - v₁)).indicator (W T) y + (Ioi v₁).indicator (W T) y) ≤
      W T y * (Zf δ (v₁ + y)).re := by
    intro y
    have hW := W_nonneg hT y
    have hZ : -(Bδ δ) ≤ (Zf δ (v₁ + y)).re := by
      linarith [neg_abs_le (Zf δ (v₁ + y)).re, Complex.abs_re_le_norm (Zf δ (v₁ + y)),
        norm_Zf_le hδ hδ1 (v₁ + y)]
    have hφ : (Φ δ (v₁ + y)).re ≤ F := (Complex.re_le_norm _).trans (hΦ _)
    have hIn := indicator_nonneg (fun y _ => W_nonneg hT y) y (s := Iio (V₂ - v₁))
    have hOn := indicator_nonneg (fun y _ => W_nonneg hT y) y (s := Ioi v₁)
    have hout : ∀ ind₁ ind₂ : ℝ, W T y ≤ ind₁ + ind₂ →
        W T y * (-(B + D)) + W T y * (Φ δ (v₁ + y)).re - X * (ind₁ + ind₂) ≤
          W T y * (Zf δ (v₁ + y)).re := by
      intro i₁ i₂ hi
      have e1 : W T y * (-(B + D)) ≤ 0 := by nlinarith
      have e2 : W T y * (Φ δ (v₁ + y)).re ≤ W T y * F := mul_le_mul_of_nonneg_left hφ hW
      have e3 : X * W T y ≤ X * (i₁ + i₂) := mul_le_mul_of_nonneg_left hi hX0
      have e4 : W T y * (-(Bδ δ)) ≤ W T y * (Zf δ (v₁ + y)).re := mul_le_mul_of_nonneg_left hZ hW
      have e5 : (Bδ δ + F) * W T y ≤ X * W T y := mul_le_mul_of_nonneg_right hX hW
      nlinarith
    by_cases hy1 : y ∈ Iio (V₂ - v₁)
    · rw [indicator_of_mem hy1]
      exact hout _ _ (by linarith)
    · by_cases hy2 : y ∈ Ioi v₁
      · rw [indicator_of_mem hy2]
        exact hout _ _ (by linarith)
      · rw [indicator_of_notMem hy1, indicator_of_notMem hy2, add_zero, mul_zero, sub_zero]
        simp only [mem_Iio, not_lt, mem_Ioi, not_lt] at hy1 hy2
        have := hlow (v₁ + y) (by linarith) (by linarith)
        have := mul_le_mul_of_nonneg_left this hW
        linarith [mul_add (W T y) (-(B + D)) (Φ δ (v₁ + y)).re]
  have hlhs : Integrable fun y => W T y * (-(B + D)) + W T y * (Φ δ (v₁ + y)).re
      - X * ((Iio (V₂ - v₁)).indicator (W T) y + (Ioi v₁).indicator (W T) y) :=
    (((integrable_W hT).mul_const _).add hΦi).sub ((hI.add hO).const_mul _)
  set a : ℝ → ℝ := fun y => W T y * (-(B + D))
  set b : ℝ → ℝ := fun y => W T y * (Φ δ (v₁ + y)).re
  set c : ℝ → ℝ := fun y => X * ((Iio (V₂ - v₁)).indicator (W T) y + (Ioi v₁).indicator (W T) y)
  have ha : Integrable a := (integrable_W hT).mul_const _
  have hc : Integrable c := (hI.add hO).const_mul _
  have e1 : ∫ y, (a y + b y - c y) = (∫ y, (a y + b y)) - ∫ y, c y := integral_sub (ha.add hΦi) hc
  have e2 : ∫ y, (a y + b y) = (∫ y, a y) + ∫ y, b y := integral_add ha hΦi
  have e3 : ∫ y, c y = X * ((∫ y, (Iio (V₂ - v₁)).indicator (W T) y) + ∫ y, (Ioi v₁).indicator (W T) y) := by
    simp only [c]; rw [integral_const_mul, integral_add hI hO]
  have e4 : ∫ y, a y = -(B + D) := by simp only [a]; rw [integral_mul_const, integral_W hT]; ring
  have hmono : ∫ y, (a y + b y - c y) ≤ ∫ y, W T y * (Zf δ (v₁ + y)).re := integral_mono hlhs hZi hpt
  linarith

/-! ### The coefficient `κ(x) = c₀ log log log x` -/

/-- `c₀ = 1/(1024 π²)`. -/
def c₀ : ℝ := 1 / (1024 * π ^ 2)

lemma c₀_pos : 0 < c₀ := by unfold c₀; positivity

/-- `κ(x) = c₀ log log log (max x 100)`. -/
def κc (x : ℝ) : ℝ := c₀ * Real.log (Real.log (Real.log (max x 100)))

lemma exp_one_le_log_hundred : Real.exp 1 ≤ Real.log 100 := by
  rw [Real.le_log_iff_exp_le (by norm_num)]
  have h1 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
  calc Real.exp (Real.exp 1) ≤ Real.exp 3 := Real.exp_le_exp.mpr h1
    _ = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
    _ ≤ 3 ^ 3 := by gcongr
    _ ≤ 100 := by norm_num

lemma exp_one_lt_log_hundred : Real.exp 1 < Real.log 100 := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  have h1 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
  calc Real.exp (Real.exp 1) ≤ Real.exp 3 := Real.exp_le_exp.mpr h1
    _ = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
    _ ≤ 3 ^ 3 := by gcongr
    _ < 100 := by norm_num

lemma one_le_log_log {x : ℝ} (hx : 100 ≤ x) : 1 ≤ Real.log (Real.log x) := by
  have h := exp_one_le_log_hundred
  have hl : Real.log 100 ≤ Real.log x := Real.log_le_log (by norm_num) hx
  rw [Real.le_log_iff_exp_le (by linarith [Real.exp_pos 1])]
  linarith

lemma κc_nonneg (x : ℝ) : 0 ≤ κc x := by
  unfold κc
  exact mul_nonneg c₀_pos.le (Real.log_nonneg (one_le_log_log (le_max_right _ _)))

lemma κc_mono : Monotone κc := by
  intro x y hxy
  unfold κc
  have hx := le_max_right x 100
  have hxy' : max x 100 ≤ max y 100 := max_le_max hxy le_rfl
  have h1 : Real.log (max x 100) ≤ Real.log (max y 100) := Real.log_le_log (by linarith) hxy'
  have hl : Real.exp 1 ≤ Real.log (max x 100) :=
    exp_one_le_log_hundred.trans (Real.log_le_log (by norm_num) hx)
  have hl0 : 0 < Real.log (max x 100) := lt_of_lt_of_le (Real.exp_pos 1) hl
  have h2 := Real.log_le_log hl0 h1
  have h3 := Real.log_le_log (by linarith [one_le_log_log hx]) h2
  exact mul_le_mul_of_nonneg_left h3 c₀_pos.le

lemma κc_exp {w : ℝ} (hw : Real.log 100 ≤ w) : κc (Real.exp w) = c₀ * Real.log (Real.log w) := by
  unfold κc
  have : 100 ≤ Real.exp w := by
    rw [← Real.exp_log (by norm_num : (0 : ℝ) < 100)]; exact Real.exp_le_exp.mpr hw
  rw [max_eq_left this, Real.log_exp]

/-! ### Counting the zeros below `T` -/

lemma card_le_sq {T : ℝ} (S : Finset 𝒵) (hS : ∀ ρ : 𝒵, ρ ∈ S ↔ |(ρ : ℂ).im| < T) :
    (S.card : ℝ) ≤ T ^ 2 * Z₂ := by
  rw [Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one]
  have hterm : ∀ ρ ∈ S, (1 : ℝ) ≤ T ^ 2 * ((zeroMult (ρ : ℂ) : ℝ) / (ρ : ℂ).im ^ 2) := by
    intro ρ hρ
    have hγT := (hS ρ).mp hρ
    have hγ0 : (ρ : ℂ).im ≠ 0 := LeanClassics.VonKoch.im_ne_zero ρ
    have hm : (1 : ℝ) ≤ zeroMult (ρ : ℂ) := by exact_mod_cast ZetaSeam.one_le_mult_holds _ ρ.2
    have hγ2 : 0 < (ρ : ℂ).im ^ 2 := by positivity
    have hsq : (ρ : ℂ).im ^ 2 ≤ T ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hγT.le 2
    rw [mul_div_assoc', le_div_iff₀ hγ2, one_mul]
    nlinarith
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.mul_sum]
  have hZ : ∑ ρ ∈ S, (zeroMult (ρ : ℂ) : ℝ) / (ρ : ℂ).im ^ 2 ≤ Z₂ :=
    summable_m_div_sq.sum_le_tsum S fun ρ _ => by positivity
  exact mul_le_mul_of_nonneg_left hZ (sq_nonneg T)

lemma MS_le {T : ℝ} (hT : 0 ≤ T) (S : Finset 𝒵) (hS : ∀ ρ : 𝒵, ρ ∈ S ↔ |(ρ : ℂ).im| < T) :
    ∑ ρ ∈ S, (zeroMult (ρ : ℂ) : ℝ) / |(ρ : ℂ).im| ≤ T * Z₂ := by
  have hterm : ∀ ρ ∈ S, (zeroMult (ρ : ℂ) : ℝ) / |(ρ : ℂ).im| ≤
      T * ((zeroMult (ρ : ℂ) : ℝ) / (ρ : ℂ).im ^ 2) := by
    intro ρ hρ
    have hγT := (hS ρ).mp hρ
    have hγ0 : 0 < |(ρ : ℂ).im| := abs_pos.mpr (LeanClassics.VonKoch.im_ne_zero ρ)
    have hm : (0 : ℝ) ≤ zeroMult (ρ : ℂ) := Nat.cast_nonneg _
    rw [← sq_abs, mul_div_assoc', div_le_div_iff₀ hγ0 (by positivity)]
    have := mul_le_mul_of_nonneg_left hγT.le (mul_nonneg hm hγ0.le)
    nlinarith
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.mul_sum]
  have hZ : ∑ ρ ∈ S, (zeroMult (ρ : ℂ) : ℝ) / (ρ : ℂ).im ^ 2 ≤ Z₂ :=
    summable_m_div_sq.sum_le_tsum S fun ρ _ => by positivity
  exact mul_le_mul_of_nonneg_left hZ hT

/-- `N(0, t) ≥ (t/2π) log t / 2` for all large `t` (the lower half of `N(T) ~ (T/2π) log T`). -/
lemma eventually_Ncount_ge :
    ∀ᶠ t : ℝ in atTop, t / (2 * π) * Real.log t / 2 ≤ Zeta23.Ncount 0 t := by
  have hequiv := LeanClassics.RvM.zeroCount_isEquivalent
  have hset : ∀ t : ℝ, (∑ᶠ ρ ∈ {ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im ∧ ρ.im ≤ t},
      (analyticOrderAt riemannZeta ρ).toNat) = Zeta23.Ncount 0 t := by
    intro t
    have : {ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im ∧ ρ.im ≤ t} =
        Zeta23.zerosIn 0 t := by
      ext ρ; simp only [Zeta23.zerosIn, Zeta23.IsNontrivialZero, Set.mem_ofPred_eq, and_assoc]
    rw [this]; rfl
  have e1 : (fun t : ℝ => ((∑ᶠ ρ ∈ {ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im ∧
      ρ.im ≤ t}, (analyticOrderAt riemannZeta ρ).toNat : ℕ) : ℝ)) =
      fun t => (Zeta23.Ncount 0 t : ℝ) := funext fun t => by rw [hset]
  rw [e1] at hequiv
  filter_upwards [hequiv.isLittleO.def (by norm_num : (0 : ℝ) < 1 / 2), eventually_ge_atTop 1]
    with t ht ht1
  simp only [Pi.sub_apply] at ht
  have hv : 0 ≤ t / (2 * π) * Real.log t := by
    have := Real.log_nonneg ht1; have := Real.pi_pos; positivity
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hv] at ht
  linarith [neg_abs_le ((Zeta23.Ncount 0 t : ℝ) - t / (2 * π) * Real.log t)]

/-! ### The Γ-term after Fejér averaging -/

lemma norm_integral_W_Φ_le {Cd T v₁ : ℝ} (hCd : 0 < Cd)
    (hG : ∀ r : ℝ, |EF.gammaBracket r| ≤ Cd * Real.log (2 + |r|)) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hT : 1 ≤ T) (hv : π ≤ v₁) :
    ‖∫ y, (W T y : ℂ) * Φ δ (v₁ + y)‖ ≤
      Real.exp (1 / 2) * (8 * Cd * Real.log (2 + T) + 20) * (T + 1) * π / v₁ := by
  have e1 : ∫ y, (W T y : ℂ) * Φ δ (v₁ + y) =
      (1 / (2 * π) : ℂ) * ∫ y, ((W T y : ℝ) : ℂ) * paperFT (fRL δ) ((v₁ + y : ℝ) : ℂ) := by
    rw [← integral_const_mul]; congr 1; ext y; simp only [Φ]; ring
  have e2 : ∫ r, fRL δ r * (tri T r : ℂ) * cexp (I * v₁ * r) =
      ∫ r, PiLiRL.g δ T r * cexp (I * v₁ * r) := rfl
  rw [e1, PiLiRL.integral_W_mul_paperFT (integrable_fRL hCd hG hδ hδ1) (by linarith) v₁, e2, norm_mul]
  have hc2 : ‖(1 / (2 * π) : ℂ)‖ ≤ 1 := by
    rw [show (1 / (2 * π) : ℂ) = ((1 / (2 * π) : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    rw [div_le_one (by positivity)]; linarith [Real.pi_gt_three]
  calc ‖(1 / (2 * π) : ℂ)‖ * ‖∫ r, PiLiRL.g δ T r * cexp (I * v₁ * r)‖
      ≤ 1 * (Real.exp (1 / 2) * (8 * Cd * Real.log (2 + T) + 20) * (T + 1) * π / v₁) :=
        mul_le_mul hc2 (PiLiRL.norm_integral_g_le hδ hδ1 hT hCd hG hv) (norm_nonneg _) zero_le_one
    _ = _ := one_mul _

/-! ### Littlewood's contradiction -/


/-! ### Arithmetic pieces of the assembly -/

/-- The two Fejér tails contribute at most `1`. -/
lemma tails_le {T X V₂ v₁ : ℝ} (hT : 2 ≤ T) (hX0 : 0 ≤ X) (hY1 : 0 < v₁ - V₂) (hY2 : 0 < v₁)
    (h1 : X * (6 * T) ≤ (v₁ - V₂) / 2) (h2 : X * (6 * T) ≤ v₁ / 2) :
    X * ((∫ y, (Iio (V₂ - v₁)).indicator (W T) y) + ∫ y, (Ioi v₁).indicator (W T) y) ≤ 1 := by
  have hT0 : 0 < T := by linarith
  have h6T : 2 * T + 8 / T ≤ 6 * T := by
    have : 8 / T ≤ 4 * T := by rw [div_le_iff₀ hT0]; nlinarith
    linarith
  have hX6 : X * (2 * T + 8 / T) ≤ X * (6 * T) := mul_le_mul_of_nonneg_left h6T hX0
  have hI := PiLiTails.integral_Iio_W_le hT0 hY1
  rw [neg_sub] at hI
  have hO := PiLiTails.integral_Ioi_W_le hT0 hY2
  have hI' : X * ∫ y, (Iio (V₂ - v₁)).indicator (W T) y ≤ 1 / 2 := by
    refine (mul_le_mul_of_nonneg_left hI hX0).trans ?_
    rw [mul_div_assoc', div_le_iff₀ hY1]
    linarith
  have hO' : X * ∫ y, (Ioi v₁).indicator (W T) y ≤ 1 / 2 := by
    refine (mul_le_mul_of_nonneg_left hO hX0).trans ?_
    rw [mul_div_assoc', div_le_iff₀ hY2]
    linarith
  rw [mul_add]; linarith

/-- The averaged Γ-term is at most `1` once `v₁ ≥ e π (32 C_d + 40) T²`. -/
lemma gamma_le {Cd T v₁ e : ℝ} (hCd : 0 < Cd) (hT : 2 ≤ T) (he : 0 < e)
    (hbig : e * π * (32 * Cd + 40) * T ^ 2 ≤ v₁) :
    e * (8 * Cd * Real.log (2 + T) + 20) * (T + 1) * π / v₁ ≤ 1 := by
  have hl0 : 0 ≤ Real.log (2 + T) := Real.log_nonneg (by linarith)
  have hlT : Real.log (2 + T) ≤ 2 * T := by
    have := Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 + T by linarith); linarith
  have hπ := Real.pi_pos
  have hv0 : 0 < v₁ := lt_of_lt_of_le (by positivity) hbig
  rw [div_le_one hv0]
  refine le_trans ?_ hbig
  have h5 : e * (8 * Cd * Real.log (2 + T) + 20) ≤ e * (16 * Cd * T + 20) := by
    have hcd : 8 * Cd * Real.log (2 + T) ≤ 8 * Cd * (2 * T) :=
      mul_le_mul_of_nonneg_left hlT (by positivity)
    have : 8 * Cd * (2 * T) = 16 * Cd * T := by ring
    exact mul_le_mul_of_nonneg_left (by linarith) he.le
  have h6 : (0:ℝ) ≤ e * (16 * Cd * T + 20) := by positivity
  have h7 : e * (8 * Cd * Real.log (2 + T) + 20) * (T + 1) ≤ e * (16 * Cd * T + 20) * (2 * T) :=
    mul_le_mul h5 (by linarith) (by linarith) h6
  have h8 : e * (8 * Cd * Real.log (2 + T) + 20) * (T + 1) * π ≤ e * (16 * Cd * T + 20) * (2 * T) * π :=
    mul_le_mul_of_nonneg_right h7 hπ.le
  have h9 : e * (16 * Cd * T + 20) * (2 * T) * π ≤ e * π * (32 * Cd + 40) * T ^ 2 := by
    have hTT : T ≤ T ^ 2 := by nlinarith
    have hcd : (0:ℝ) ≤ 32 * Cd * T ^ 2 := by positivity
    nlinarith [mul_nonneg he.le hπ.le, mul_nonneg (mul_nonneg he.le hπ.le) hCd.le]
  linarith

/-- `log v₁ ≤ T⁴` for `v₁ ≤ Q^k Λ T²` with `k ≤ Z T²` and `Q ≤ W T + 2`. -/
lemma logv_le_pow4 {T Λ Z W v₁ : ℝ} {Q k : ℕ} (hT : 1 ≤ T) (hv1 : 1 ≤ v₁) (hQ : 0 < Q)
    (hv : v₁ ≤ (Q : ℝ) ^ k * (Λ * T ^ 2)) (hk : (k : ℝ) ≤ T ^ 2 * Z) (hZ : 0 ≤ Z) (_hW : 0 ≤ W)
    (_hQle : (Q : ℝ) ≤ W * T + 2) (hΛ : 5 ≤ Λ) (hA : Z * W + 2 * Z + Λ ≤ T) :
    Real.log v₁ ≤ T ^ 4 := by
  have hT0 : 0 < T := by linarith
  have hQ0 : (0:ℝ) < Q := by exact_mod_cast hQ
  have hQ1 : (1:ℝ) ≤ Q := by exact_mod_cast hQ
  have hΛT : 0 < Λ * T ^ 2 := by positivity
  have h2 : Real.log v₁ ≤ Real.log ((Q : ℝ) ^ k * (Λ * T ^ 2)) := Real.log_le_log (by linarith) hv
  rw [Real.log_mul (by positivity) hΛT.ne', Real.log_pow] at h2
  have hlogQ : Real.log Q ≤ (Q : ℝ) := by
    have := Real.log_le_sub_one_of_pos hQ0; linarith
  have hlogQ0 : 0 ≤ Real.log Q := Real.log_nonneg hQ1
  have h3 : (k : ℝ) * Real.log Q ≤ (T ^ 2 * Z) * (W * T + 2) :=
    mul_le_mul hk (hlogQ.trans _hQle) hlogQ0 (by positivity)
  have h4 : Real.log (Λ * T ^ 2) ≤ Λ * T ^ 2 := by
    have := Real.log_le_sub_one_of_pos hΛT; linarith
  have hT3 : (1:ℝ) ≤ T ^ 3 := by nlinarith
  have hT32 : T ^ 2 ≤ T ^ 3 := by nlinarith
  have e1 : (T ^ 2 * Z) * (W * T + 2) + Λ * T ^ 2 ≤ (Z * W + 2 * Z + Λ) * T ^ 3 := by
    nlinarith [mul_nonneg hZ _hW, sq_nonneg T]
  have e2 : (Z * W + 2 * Z + Λ) * T ^ 3 ≤ T * T ^ 3 :=
    mul_le_mul_of_nonneg_right hA (by positivity)
  have : T * T ^ 3 = T ^ 4 := by ring
  linarith

/-- `log log (2 v₁ + 1) ≤ 5 log T`. -/
lemma loglog_le {T v₁ : ℝ} (hT : 4 ≤ T) (hv : 2 ≤ v₁) (hlogv : Real.log v₁ ≤ T ^ 4) :
    Real.log (Real.log (2 * v₁ + 1)) ≤ 5 * Real.log T := by
  have hv2 : (4:ℝ) ≤ v₁ ^ 2 := by nlinarith
  have h1 : 2 * v₁ + 1 ≤ v₁ ^ 3 := by nlinarith [hv2, hv]
  have hv1 : (1:ℝ) < 2 * v₁ + 1 := by linarith
  have h2 : Real.log (2 * v₁ + 1) ≤ 3 * Real.log v₁ := by
    have h := Real.log_le_log (by linarith) h1
    rw [Real.log_pow] at h
    push_cast at h
    linarith
  have h3 : Real.log (2 * v₁ + 1) ≤ 3 * T ^ 4 := by linarith
  have h4 : 3 * T ^ 4 ≤ T ^ 5 := by
    have h4' : (0:ℝ) ≤ T ^ 4 := by positivity
    nlinarith [h4']
  have h6 : 0 < Real.log (2 * v₁ + 1) := by
    have := Real.log_lt_log (show (0:ℝ) < 1 by norm_num) hv1
    rwa [Real.log_one] at this
  have h5 : Real.log (Real.log (2 * v₁ + 1)) ≤ Real.log (T ^ 5) :=
    Real.log_le_log h6 (by linarith)
  rw [Real.log_pow] at h5
  push_cast at h5
  linarith

/-- The zeros with `|γ| < T` form a finset. -/
lemma exists_window_finset (T : ℝ) : ∃ S : Finset 𝒵, ∀ ρ : 𝒵, ρ ∈ S ↔ |(ρ : ℂ).im| < T := by
  have hfin : {ρ : 𝒵 | |(ρ : ℂ).im| < T}.Finite := by
    refine ((zetaZeroConfig.finite_window (-T) T).preimage Subtype.val_injective.injOn).subset ?_
    intro ρ hρ
    have h := abs_lt.mp (show |(ρ : ℂ).im| < T from hρ)
    exact ⟨ρ.2, h.1, h.2.le⟩
  exact ⟨hfin.toFinset, fun ρ => by rw [Set.Finite.mem_toFinset]; rfl⟩

/-- **Dirichlet alignment.** Some `1 ≤ d ≤ Q^{#S}` makes `e^{iγ d V}` within `2π/Q` of `1` for every
`γ` of `S`. -/
lemma exists_aligned (S : Finset 𝒵) {Q : ℕ} (hQ : 0 < Q) (V : ℝ) :
    ∃ d : ℕ, 1 ≤ d ∧ d ≤ Q ^ S.card ∧
      ∀ ρ ∈ S, ‖cexp (I * (ρ : ℂ).im * (((d : ℝ) * V : ℝ) : ℂ)) - 1‖ ≤ 2 * π / Q := by
  set α : Fin S.card → ℝ := fun j => ((S.equivFin.symm j : 𝒵) : ℂ).im * V / (2 * π)
  obtain ⟨d, hd1, hdQ, hd⟩ := LeanClassics.ZetaNearReal.exists_simultaneous_approx α hQ
  refine ⟨d, hd1, hdQ, fun ρ hρ => ?_⟩
  have hj : α (S.equivFin ⟨ρ, hρ⟩) = (ρ : ℂ).im * V / (2 * π) := by
    simp only [α, Equiv.symm_apply_apply]
  have h := hd (S.equivFin ⟨ρ, hρ⟩)
  rw [hj] at h
  set n := round ((d : ℝ) * ((ρ : ℂ).im * V / (2 * π)))
  set ε := (d : ℝ) * ((ρ : ℂ).im * V / (2 * π)) - n with hεdef
  have hx : (ρ : ℂ).im * ((d : ℝ) * V) = 2 * π * ε + 2 * π * n := by
    rw [hεdef]; field_simp; ring
  have hc : I * (((ρ : ℂ).im : ℝ) : ℂ) * (((d : ℝ) * V : ℝ) : ℂ) =
      I * ((2 * π * ε : ℝ) : ℂ) + (n : ℂ) * (2 * π * I) := by
    have := congrArg (fun x : ℝ => (x : ℂ)) hx
    push_cast at this ⊢
    linear_combination I * this
  rw [hc, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)]
  calc 2 * π * |ε| ≤ 2 * π * (1 / Q) := by gcongr
    _ = 2 * π / Q := by ring

/-- `N(1, T/2)/(4πT) ≥ (log T − 1)/(32π²) − N(0,1)`. -/
lemma Ncount_lower {T t₀ : ℝ} (hT : 4 ≤ T)
    (ht₀ : ∀ t : ℝ, t₀ ≤ t → t / (2 * π) * Real.log t / 2 ≤ Zeta23.Ncount 0 t)
    (hTt : 2 * |t₀| + 2 ≤ T) {N₁ : ℝ} (hN₁ : N₁ = (Zeta23.Ncount 0 1 : ℝ)) :
    (Real.log T - 1) / (32 * π ^ 2) - N₁ ≤ (Zeta23.Ncount 1 (T / 2) : ℝ) / (4 * π * T) := by
  have hπ3 := Real.pi_gt_three
  have hπ := Real.pi_pos
  have ht : t₀ ≤ T / 2 := by have := le_abs_self t₀; linarith
  have hN := ht₀ (T / 2) ht
  have hadd := Zeta23.Ncount_add (a := 0) (b := 1) (c := T / 2) zero_le_one (by linarith)
  have hNe : (Zeta23.Ncount 1 (T / 2) : ℝ) = Zeta23.Ncount 0 (T / 2) - N₁ := by
    rw [hN₁, hadd]; push_cast; ring
  have hl2 : Real.log (T / 2) = Real.log T - Real.log 2 := Real.log_div (by linarith) two_ne_zero
  have hl2' : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num); linarith
  have hlogT : 0 < Real.log T := Real.log_pos (by linarith)
  have h2 : (Real.log T - 1) * T / (8 * π) ≤ T / 2 / (2 * π) * Real.log (T / 2) / 2 := by
    rw [hl2]
    have e : T / 2 / (2 * π) * (Real.log T - Real.log 2) / 2 =
        (Real.log T - Real.log 2) * T / (8 * π) := by field_simp; ring
    rw [e]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have : Real.log T - 1 ≤ Real.log T - Real.log 2 := by linarith
    exact mul_le_mul_of_nonneg_right this (by linarith)
  have h3 : (Real.log T - 1) / (32 * π ^ 2) = (Real.log T - 1) * T / (8 * π) / (4 * π * T) := by
    field_simp; ring
  have h4 : (Real.log T - 1) * T / (8 * π) / (4 * π * T) ≤
      (Zeta23.Ncount 0 (T / 2) : ℝ) / (4 * π * T) :=
    div_le_div_of_nonneg_right (by linarith) (by positivity)
  have hN₁0 : 0 ≤ N₁ := by rw [hN₁]; exact Nat.cast_nonneg _
  have h6 : (1:ℝ) ≤ 4 * π * T := by nlinarith
  have h5 : N₁ / (4 * π * T) ≤ N₁ := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left h6 hN₁0]
  have h7 : ((Zeta23.Ncount 0 (T / 2) : ℝ) - N₁) / (4 * π * T) =
      (Zeta23.Ncount 0 (T / 2) : ℝ) / (4 * π * T) - N₁ / (4 * π * T) := sub_div _ _ _
  rw [hNe, h7, h3]
  linarith

/-- Both uses of `Λ = 12 x₁ + g + |V₂| + 5`. -/
lemma lambda_mul {x₁ g V₂ T Λ : ℝ} (hx₁ : 0 ≤ x₁) (hg : 0 ≤ g) (hT : 4 ≤ T ^ 2)
    (hΛ : Λ = 12 * x₁ + g + |V₂| + 5) :
    g * T ^ 2 + 1 ≤ Λ * T ^ 2 ∧ 12 * x₁ * T ^ 2 + |V₂| * T ^ 2 + 5 * T ^ 2 ≤ Λ * T ^ 2 := by
  subst hΛ
  have hV := abs_nonneg V₂
  have hT0 : (0:ℝ) ≤ T ^ 2 := by linarith
  have h1 : 0 ≤ x₁ * T ^ 2 := mul_nonneg hx₁ hT0
  have h2 : 0 ≤ |V₂| * T ^ 2 := mul_nonneg hV hT0
  refine ⟨by nlinarith, by nlinarith⟩

/-- The tail hypotheses of `tails_le` from `v₁ ≥ 12 x₁ T² + V₂ + 1` and `X ≤ x₁ T`. -/
lemma tail_arith {x₁ X V₂ v₁ T : ℝ} (hx₁ : 0 ≤ x₁) (_hX0 : 0 ≤ X) (hT : 2 ≤ T) (hV₂ : 2 ≤ V₂)
    (hXx : X ≤ x₁ * T) (hfar : 12 * x₁ * T ^ 2 + V₂ + 1 ≤ v₁) :
    0 < v₁ - V₂ ∧ 0 < v₁ ∧ X * (6 * T) ≤ (v₁ - V₂) / 2 ∧ X * (6 * T) ≤ v₁ / 2 := by
  have hT0 : 0 < T := by linarith
  have h6 : X * (6 * T) ≤ 6 * x₁ * T ^ 2 := by nlinarith
  have hx : 0 ≤ x₁ * T ^ 2 := by positivity
  refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩

/-- The closing inequality is impossible for `log T` large. -/
lemma false_of_log {B D Z N₁ e T : ℝ} (he : 0 < e) (hB : 0 ≤ B) (hZ : 0 ≤ Z) (hN : 0 ≤ N₁) (hT : 4 ≤ T)
    (hD : D ≤ 20 * c₀ * Real.log T)
    (hlogT : 1024 * π ^ 2 * (B + 5 + e / 2 * Z + N₁) < Real.log T)
    (hfinal : (Real.log T - 1) / (32 * π ^ 2) ≤ B + D + 3 + e / 2 * Z + N₁) : False := by
  have hπ := Real.pi_pos
  have hlogT0 : 0 < Real.log T := Real.log_pos (by linarith)
  have hc : c₀ * (1024 * π ^ 2) = 1 := by unfold c₀; field_simp
  have hc0 := c₀_pos
  have he32 : (Real.log T - 1) / (32 * π ^ 2) = 32 * c₀ * (Real.log T - 1) := by
    unfold c₀; field_simp; ring
  rw [he32] at hfinal
  -- `B + 5 + e/2 Z + N₁ < c₀ log T`
  have hbase : B + 5 + e / 2 * Z + N₁ < c₀ * Real.log T := by
    have h := mul_lt_mul_of_pos_left hlogT hc0
    rw [show c₀ * (1024 * π ^ 2 * (B + 5 + e / 2 * Z + N₁)) =
      c₀ * (1024 * π ^ 2) * (B + 5 + e / 2 * Z + N₁) by ring, hc, one_mul] at h
    exact h
  have hc₀1 : c₀ ≤ 1 := by
    unfold c₀
    rw [div_le_one (by positivity)]
    nlinarith [Real.pi_gt_three]
  have h5 : 5 < c₀ * Real.log T := by nlinarith [mul_nonneg he.le hZ]
  nlinarith [hc0, hbase, hD, hlogT0, hc₀1, h5]

set_option maxHeartbeats 4000000 in
/-- **Under RH, `π(n) ≤ Li(n) + c₀ √n log log log n / log n` for all large `n` is impossible.** -/
theorem false_of_rate (hRH : RiemannHypothesis)
    (hπ : ∀ᶠ n : ℕ in atTop, (Nat.primeCounting n : ℝ) ≤ Li n + κc n * √(n : ℝ) / Real.log n) :
    False := by
  obtain ⟨B, V₂, hB0, hV₂, hlow⟩ := exists_re_Zf_ge hRH κc_nonneg κc_mono hπ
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
  obtain ⟨v₁, hv₁def⟩ : ∃ z : ℝ, z = (d : ℝ) * V - 1 / T := ⟨_, rfl⟩
  have h1T : 1 / T ≤ 1 / 2 := by rw [div_le_div_iff₀ hT two_pos]; linarith
  have h1T0 : 0 < 1 / T := by positivity
  have hVd : V ≤ (d : ℝ) * V := le_mul_of_one_le_left hV.le hd1'
  have hv₁V : V - 1 / 2 ≤ v₁ := by rw [hv₁def]; linarith
  have hv₁le : v₁ ≤ (d : ℝ) * V := by rw [hv₁def]; linarith
  have hT2' : (4 : ℝ) ≤ T ^ 2 := by
    have := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hT2 2
    norm_num at this ⊢; linarith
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
    have h4 : V - 1 / 2 ≤ v₁ := hv₁V
    linarith
  obtain ⟨hY1, hY2, ht1, ht2⟩ := tail_arith hx₁0 hX0 hT2 hV₂ hXx hfar
  have htails := tails_le hT2 hX0 hY1 hY2 ht1 ht2
  -- (ii) the Γ-term after averaging
  have hv₁π : π ≤ v₁ := by
    have h := Real.pi_le_four
    linarith
  have hbig : e * π * (32 * Cd + 40) * T ^ 2 ≤ v₁ := by
    have h1 := (hΛmul.1 : e * π * (32 * Cd + 40) * T ^ 2 + 1 ≤ Λ * T ^ 2)
    have h2 : V - 1 / 2 ≤ v₁ := hv₁V
    rw [hVdef] at h2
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
    have : 2 * π * e * (T * Z₂) = 2 * π * e * Z₂ * T := by ring
    linarith [hQle]
  have hlogQ : Real.log Q ≤ (Q : ℝ) := by
    have := Real.log_le_sub_one_of_pos hQpos; linarith
  have hT4 : (4 : ℝ) ≤ T := by
    rw [hAdef] at hTA
    have h1 : (0:ℝ) ≤ 2 * π * e * Z₂ ^ 2 + 2 * Z₂ := by positivity
    linarith
  have hlogv : Real.log v₁ ≤ T ^ 4 := by
    have hdQ' : (d : ℝ) ≤ (Q : ℝ) ^ S.card := by exact_mod_cast hdQ
    have hv : v₁ ≤ (Q : ℝ) ^ S.card * (Λ * T ^ 2) := by
      have h := mul_le_mul_of_nonneg_right hdQ' hV.le
      rw [← hVdef]; linarith
    have hAT : Z₂ * (2 * π * e * Z₂) + 2 * Z₂ + Λ ≤ T := by
      rw [hAdef] at hTA; nlinarith
    exact logv_le_pow4 hT1 (by linarith) hQ hv hkcard hZ₂ (by positivity) hQle' hΛ5 hAT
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
  have hlow' : ∀ v, V₂ ≤ v → v ≤ 2 * v₁ → -(B + D) + (Φ δ v).re ≤ (Zf δ v).re := by
    intro v hv1 hv2
    have h := hlow δ v hδ hδ1 hv1
    have := hκD v hv1 hv2
    linarith
  have hav := re_integral_ge_rate hT hδ hδ1 (by linarith) hΦ hΦc hXle hlow'
  have hΓre : -1 ≤ (∫ y, (W T y : ℂ) * Φ δ (v₁ + y)).re := by
    have := Complex.abs_re_le_norm (∫ y, (W T y : ℂ) * Φ δ (v₁ + y))
    have := neg_abs_le (∫ y, (W T y : ℂ) * Φ δ (v₁ + y)).re
    linarith
  have hup := re_sum_le hT hδ hδ1 le_rfl S hS hal
  rw [← integral_W_Z hT hδ hδ1, ← Ncount_eq_sum_filter S hS, ← he_def, ← hMSdef, ← hv₁def] at hup
  have hηe : 2 * π / Q * e * MS ≤ 1 := hηMS
  -- (v) the zero count
  have hNlow := Ncount_lower hT4 ht₀ hTt (N₁ := N₁) rfl
  -- (vi) the contradiction
  have hDlog : D ≤ 20 * c₀ * Real.log T := by
    rw [hDdef]
    have h := mul_nonneg (mul_nonneg c₀_pos.le hlogT0.le) (by linarith : (0:ℝ) ≤ 2 - e)
    nlinarith [h]
  have hfinal : (Real.log T - 1) / (32 * π ^ 2) ≤ B + D + 3 + e / 2 * Z₂ + N₁ := by
    linarith only [hav, htails, hΓre, hup, hηe, hNlow]
  exact false_of_log he hB0 hZ₂ hN₁ hT4 hDlog hlogT hfinal

/-! ### Littlewood's rate -/

/-- **Under RH, `π(n) > Li(n) + c₀ √n log log log n / log n` for infinitely many `n`.** -/
theorem frequently_rate_of_RH (hRH : RiemannHypothesis) :
    ∃ᶠ n : ℕ in atTop, Li n + κc n * √(n : ℝ) / Real.log n < Nat.primeCounting n := by
  by_contra hcon
  rw [Filter.not_frequently] at hcon
  exact false_of_rate hRH (hcon.mono fun n h => not_lt.mp h)

lemma κc_le_log {n : ℕ} (hn : 100 ≤ n) : κc n ≤ c₀ * Real.log n := by
  have hn100 : (100 : ℝ) ≤ n := by exact_mod_cast hn
  have ha : Real.exp 1 ≤ Real.log n :=
    exp_one_le_log_hundred.trans (Real.log_le_log (by norm_num) hn100)
  have ha1 : 1 < Real.log n := lt_of_lt_of_le (by linarith [Real.add_one_le_exp (1:ℝ)]) ha
  have h1 : Real.log (Real.log n) ≤ Real.log n := by
    have := Real.log_le_sub_one_of_pos (show (0:ℝ) < Real.log n by linarith); linarith
  have h2 : 0 < Real.log (Real.log n) := by
    have := Real.log_lt_log (show (0:ℝ) < 1 by norm_num) ha1
    rwa [Real.log_one] at this
  have h3 : Real.log (Real.log (Real.log n)) ≤ Real.log (Real.log n) := by
    have := Real.log_le_sub_one_of_pos h2; linarith
  unfold κc
  rw [max_eq_left hn100]
  exact mul_le_mul_of_nonneg_left (by linarith) c₀_pos.le

lemma c₀_lt_one : c₀ < 1 := by
  unfold c₀
  rw [div_lt_one (by positivity)]
  nlinarith [Real.pi_gt_three]

/-- **Littlewood's rate (upper side), unconditional.** `π(n) > Li(n) + c₀ √n log log log n / log n`
for infinitely many `n`, with `c₀ = 1/(1024 π²)`. If RH fails, `π − Li = Ω₊(n^θ)` with `θ > 1/2`
dominates. -/
theorem frequently_rate :
    ∃ᶠ n : ℕ in atTop, Li n + κc n * √(n : ℝ) / Real.log n < Nat.primeCounting n := by
  by_cases hRH : RiemannHypothesis
  · exact frequently_rate_of_RH hRH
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
  refine ((h 1).1.and_eventually (eventually_ge_atTop 100)).mono fun n hn => ?_
  linarith [hb n hn.2, hn.1]

/-- **`π(x) − Li(x)` is not `o(√x log log log x / log x)`.** -/
theorem primeCounting_sub_Li_not_isLittleO :
    ¬ (fun n : ℕ => (Nat.primeCounting n : ℝ) - Li n) =o[atTop]
      fun n : ℕ => √(n : ℝ) * Real.log (Real.log (Real.log (n : ℝ))) / Real.log n := by
  intro h
  have hc := h.def (show (0:ℝ) < c₀ from c₀_pos)
  refine (frequently_rate.and_eventually (hc.and (eventually_ge_atTop 100))).exists.elim
    fun n ⟨h1, h2, hn⟩ => ?_
  have hn100 : (100 : ℝ) ≤ n := by exact_mod_cast hn
  have hl : 0 < Real.log n := Real.log_pos (by linarith)
  have hll : 0 < Real.log (Real.log (Real.log (n : ℝ))) := by
    have ha : Real.exp 1 < Real.log n :=
      exp_one_lt_log_hundred.trans_le (Real.log_le_log (by norm_num) hn100)
    have h3 : 1 < Real.log (Real.log n) := by
      have h := Real.log_lt_log (Real.exp_pos 1) ha
      rwa [Real.log_exp] at h
    have h4 := Real.log_lt_log (show (0:ℝ) < 1 by norm_num) h3
    rwa [Real.log_one] at h4
  have hf : 0 ≤ √(n : ℝ) * Real.log (Real.log (Real.log (n : ℝ))) / Real.log n := by positivity
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hf] at h2
  have hκ : κc n = c₀ * Real.log (Real.log (Real.log (n : ℝ))) := by
    unfold κc; rw [max_eq_left hn100]
  have he : κc n * √(n : ℝ) / Real.log n =
      c₀ * (√(n : ℝ) * Real.log (Real.log (Real.log (n : ℝ))) / Real.log n) := by
    rw [hκ]; field_simp
  rw [he] at h1
  linarith [le_abs_self ((Nat.primeCounting n : ℝ) - Li n)]

end LeanClassics.PiLiRate
