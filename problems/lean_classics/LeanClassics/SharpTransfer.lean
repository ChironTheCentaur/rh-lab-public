import LeanClassics.LittlewoodELI2

/-!
# The `θ → π` transfer with factor `1 + η`

`LittlewoodELI2.theta_le_rate_transfer_gen` turns `θ(t) − t ≤ κ(t) √t` into
`π(n) ≤ Li(n) + (5κ(n) + 1) √n/log n`. The `4κ` part bounds `∫ (θ − t)/(t log² t)` by `4κ √n/log n`, but the
integral is `O(κ √n/log² n)`: with `G(t) = √t/log² t`, `G'(t) = (log t − 4)/(2 √t log³ t) ≥ 1/(4 √t log² t)` for
`log t ≥ 8`. So `theta_le_rate_transfer_sharp`: for every `η > 0`,
`π(n) ≤ Li(n) + ((1 + η) κ(n) + 1) √n/log n` for all large `n`. (Loss L5 of littlewood-sharp-2026-10-28/PLAN.md.)
-/

open MeasureTheory Set Filter Topology
open scoped Real

noncomputable section

namespace LeanClassics.SharpTransfer

open LeanClassics.PiLiOmegaPM (Li)
open LeanClassics.PiLiPsiSqrt (F primeCounting_sub_Li_eq f f_eq intervalIntegrable_f eventually_const_le_F)

/-- `G(t) = √t/log² t`. -/
def G (t : ℝ) : ℝ := √t / Real.log t ^ 2

lemma hasDerivAt_G {t : ℝ} (ht : 1 < t) :
    HasDerivAt G ((Real.log t - 4) / (2 * √t * Real.log t ^ 3)) t := by
  have ht0 : 0 < t := by linarith
  have hl : Real.log t ≠ 0 := (Real.log_pos ht).ne'
  have hs : √t ≠ 0 := (Real.sqrt_pos.mpr ht0).ne'
  have hG : G = fun x => F x / Real.log x := by
    funext x; unfold G F; rw [div_div, sq]
  rw [hG]
  have := (LeanClassics.PiLiPsiSqrt.hasDerivAt_F ht).div (Real.hasDerivAt_log ht0.ne') hl
  refine this.congr_deriv ?_
  have hsq : √t * √t = t := Real.mul_self_sqrt ht0.le
  unfold F
  field_simp
  nlinarith [hsq]

lemma continuousOn_G {a b : ℝ} (ha : 1 < a) : ContinuousOn G (Icc a b) := fun t ht =>
  (hasDerivAt_G (by linarith [ht.1])).continuousAt.continuousWithinAt

lemma exp_eight_lt : Real.exp 8 < 3000 := by
  have h := Real.exp_one_lt_d9
  have e : Real.exp 8 = (Real.exp 1) ^ 8 := by rw [← Real.exp_nat_mul]; norm_num
  rw [e]
  have h0 := Real.exp_pos 1
  have : (Real.exp 1) ^ 8 ≤ (2.7182818286 : ℝ) ^ 8 := by gcongr
  linarith [show (2.7182818286 : ℝ) ^ 8 < 3000 by norm_num]

lemma eight_le_log {t : ℝ} (ht : 3000 ≤ t) : 8 ≤ Real.log t := by
  rw [Real.le_log_iff_exp_le (by linarith)]; linarith [exp_eight_lt]

/-- `∫_{t₀}^x φ ≤ 4K √x/log² x` when `φ(t) ≤ K/(√t log² t)` on `(t₀, x)`, `t₀ ≥ 3000`, `K ≥ 0`. -/
lemma integral_le_of_le_sharp {φ : ℝ → ℝ} {K t₀ x : ℝ} (hK : 0 ≤ K) (ht₀ : 3000 ≤ t₀) (hx : t₀ ≤ x)
    (hint : IntegrableOn φ (Icc t₀ x))
    (hb : ∀ t ∈ Ioo t₀ x, φ t ≤ K / (√t * Real.log t ^ 2)) :
    ∫ t in t₀..x, φ t ≤ 4 * K * G x := by
  have h := intervalIntegral.integral_le_sub_of_hasDeriv_right_of_le (g := fun t => 4 * K * G t)
    (g' := fun t => 4 * K * ((Real.log t - 4) / (2 * √t * Real.log t ^ 3))) hx
    ((continuousOn_G (by linarith)).const_smul (4 * K))
    (fun t ht => ((hasDerivAt_G (by linarith [ht.1])).const_mul (4 * K)).hasDerivWithinAt) hint
    (fun t ht => by
      have ht1 : 3000 < t := lt_of_le_of_lt ht₀ ht.1
      have ht0 : 0 < t := by linarith
      have hl8 : 8 ≤ Real.log t := eight_le_log ht1.le
      have hs : 0 < √t := Real.sqrt_pos.mpr ht0
      refine (hb t ht).trans ?_
      have hd : 0 < √t * Real.log t ^ 2 := by positivity
      rw [div_le_iff₀ hd]
      have hl0 : 0 < Real.log t := by linarith
      have e : 4 * K * ((Real.log t - 4) / (2 * √t * Real.log t ^ 3)) * (√t * Real.log t ^ 2) =
          2 * K * (Real.log t - 4) / Real.log t := by field_simp; ring
      rw [e, le_div_iff₀ hl0]; nlinarith)
  have hG0 : 0 ≤ G t₀ := by unfold G; positivity
  have : 0 ≤ 4 * K * G t₀ := by positivity
  linarith

lemma eventually_four_div_log_le {η : ℝ} (hη : 0 < η) : ∀ᶠ n : ℕ in atTop, 4 ≤ η * Real.log n := by
  have h := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop (4 / η)
  filter_upwards [h] with n hn
  simp only [Function.comp] at hn
  rw [div_le_iff₀ hη] at hn; linarith

/-- **Sharp transfer.** `θ(t) − t ≤ κ(t) √t` for all large `t` (`κ ≥ 0` monotone) gives, for every `η > 0`,
`π(n) ≤ Li(n) + ((1 + η) κ(n) + 1) √n/log n` for all large `n`. -/
theorem theta_le_rate_transfer_sharp {κ : ℝ → ℝ} (hκ0 : ∀ x, 0 ≤ κ x) (hκm : Monotone κ) {η : ℝ}
    (hη : 0 < η) (hθ : ∀ᶠ t : ℝ in atTop, Chebyshev.theta t - t ≤ κ t * √t) :
    ∀ᶠ n : ℕ in atTop,
      (Nat.primeCounting n : ℝ) ≤ Li n + ((1 + η) * κ n + 1) * √(n : ℝ) / Real.log n := by
  obtain ⟨t₁, ht₁⟩ := eventually_atTop.mp hθ
  set t₀ := max t₁ 3000
  set c₁ := ∫ t in (2 : ℝ)..t₀, f t
  filter_upwards [eventually_const_le_F (c₁ + 2 / Real.log 2), eventually_four_div_log_le hη,
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop t₀)] with n hc hη4 hn
  set K := κ n with hKdef
  have hK : 0 ≤ K := hκ0 n
  have h3000 : (3000 : ℝ) ≤ t₀ := le_max_right _ _
  have hn2 : (2 : ℝ) ≤ n := by linarith
  have hl : 0 < Real.log n := Real.log_pos (by linarith)
  have e := primeCounting_sub_Li_eq hn2
  rw [Nat.floor_natCast] at e
  have hsplit : ∫ t in (2 : ℝ)..(n : ℝ), f t = c₁ + ∫ t in t₀..(n : ℝ), f t :=
    (intervalIntegral.integral_add_adjacent_intervals (intervalIntegrable_f le_rfl (by linarith))
      (intervalIntegrable_f (by linarith) hn)).symm
  have hI : ∫ t in t₀..(n : ℝ), f t ≤ 4 * K * G n := by
    refine integral_le_of_le_sharp hK h3000 hn ((intervalIntegrable_iff_integrableOn_Icc_of_le hn).mp
      (intervalIntegrable_f (by linarith) hn)) fun t ht => ?_
    have ht21 : 3000 < t := lt_of_le_of_lt h3000 ht.1
    have ht0 : 0 < t := by linarith
    rw [f_eq (by linarith)]
    have hl0 : 0 < Real.log t := Real.log_pos (by linarith)
    have hs : 0 < √t := Real.sqrt_pos.mpr ht0
    have hθt := ht₁ t ((le_max_left _ _).trans ht.1.le)
    have hκ : κ t ≤ K := hκm ht.2.le
    have hθt' : Chebyshev.theta t - t ≤ K * √t :=
      hθt.trans (mul_le_mul_of_nonneg_right hκ hs.le)
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hsq : √t * √t = t := Real.mul_self_sqrt ht0.le
    have : (Chebyshev.theta t - t) * (√t * Real.log t ^ 2) ≤ K * √t * (√t * Real.log t ^ 2) :=
      mul_le_mul_of_nonneg_right hθt' (by positivity)
    have hk : K * √t * (√t * Real.log t ^ 2) = K * (t * Real.log t ^ 2) := by
      rw [show K * √t * (√t * Real.log t ^ 2) = K * (√t * √t) * Real.log t ^ 2 by ring, hsq]; ring
    linarith
  have hGF : 4 * K * G n ≤ η * K * F n := by
    have e1 : 4 * K * G n = 4 * (K * F n) / Real.log n := by unfold G F; field_simp
    rw [e1, div_le_iff₀ hl]
    have hKF : 0 ≤ K * F n := by unfold F; positivity
    nlinarith
  have hA : (Chebyshev.theta n - n) / Real.log n ≤ K * F n := by
    have := ht₁ n ((le_max_left _ _).trans hn)
    unfold F; rw [mul_div_assoc']; exact div_le_div_of_nonneg_right this hl.le
  have hF : ((1 + η) * K + 1) * √(n : ℝ) / Real.log n = K * F n + η * K * F n + F n := by unfold F; ring
  have e2 : (Nat.primeCounting n : ℝ) - Li n = (Chebyshev.theta n - n) / Real.log n
      + (∫ t in (2 : ℝ)..(n : ℝ), f t) + 2 / Real.log 2 := e
  rw [hsplit] at e2
  rw [hF]
  linarith

end LeanClassics.SharpTransfer
