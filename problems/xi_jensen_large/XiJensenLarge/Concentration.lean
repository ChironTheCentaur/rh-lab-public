import XiJensenLarge.Saddle

/-!
# Concentration of `log u` under `Φ(u) u^s du`

With `wΦ s y = Φ(e^y) e^{(s+1)y}` (so `∫ wΦ (2n) = μ(2n)`, `moment_eq_integral`) and
`z = y − y₀(s)`, the main result `concentration` is

  `∫ |z|^k e^{T|z|} wΦ s ≤ Kc k · λ^{−k/2} · ∫ wΦ s`     (`0 ≤ T ≤ √λ/40`, `u₀ ≥ 1/4`),

i.e. every absolute moment of `z` (with an exponential weight) is `O(λ^{−k/2})` relative to the
total mass, `λ = πe^{4u₀}u₀²/2 ≍ s·u₀(s)`. The numerator is dominated by a multiple of
`(1 + (bz/2)²)⁻¹` (`b = √λ/10`, from `Fs_sub_le`), whose integral is `2π/b`; the denominator is at
least the mass of `|z| ≤ (320λ)^{−1/2}` (from `Fs_sub_ge`).
-/

open Real MeasureTheory Set Filter DeBruijnNewman
open scoped Nat

noncomputable section

namespace XiJensenLarge

/-- The `Φ`-weight in the variable `y = log u`. -/
def wΦ (s y : ℝ) : ℝ := Φ (exp y) * exp ((s + 1) * y)

lemma wΦ_nonneg (s y : ℝ) : 0 ≤ wΦ s y :=
  mul_nonneg (Φ_pos (exp_pos y).le).le (exp_pos _).le

lemma wΦ_le (s y : ℝ) : wΦ s y ≤ Cω * exp (Fs s y) := by
  rw [exp_Fs, wΦ, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (Φ_le_Cω_mul_ω (exp_pos y).le) (exp_pos _).le

lemma le_wΦ (s y : ℝ) : cω * exp (Fs s y) ≤ wΦ s y := by
  rw [exp_Fs, wΦ, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (cω_mul_ω_le_Φ (exp_pos y).le) (exp_pos _).le

lemma continuous_wΦ (s : ℝ) : Continuous (wΦ s) := by
  unfold wΦ
  have := continuous_Φ
  fun_prop

/-- `b = √λ/10`, the exponential decay rate. -/
def bS (s : ℝ) : ℝ := Real.sqrt (lam s) / 10

lemma bS_pos (s : ℝ) : 0 < bS s := by
  unfold bS; have := Real.sqrt_pos.2 (lam_pos s); positivity

/-- `e^{−x} ≤ 2/(1+x²)` for `x ≥ 0`. -/
lemma exp_neg_le_inv (x : ℝ) (hx : 0 ≤ x) : exp (-x) ≤ 2 * (1 + x ^ 2)⁻¹ := by
  have h := quadratic_le_exp_of_nonneg hx
  have h1 : 0 < 1 + x ^ 2 := by positivity
  rw [exp_neg, ← div_eq_mul_inv, inv_le_comm₀ (exp_pos x) (by positivity), inv_div]
  rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
  nlinarith

/-- `xᵏ ≤ k! (4/b)ᵏ e^{b x/4}` for `x ≥ 0`, `b > 0`. -/
lemma pow_le_exp {b x : ℝ} (hb : 0 < b) (hx : 0 ≤ x) (k : ℕ) :
    x ^ k ≤ k ! * (4 / b) ^ k * exp (b * x / 4) := by
  have h := pow_div_factorial_le_exp (b * x / 4) (by positivity) k
  have hk : (0 : ℝ) < k ! := by exact_mod_cast Nat.factorial_pos k
  rw [div_le_iff₀ hk] at h
  have e : x ^ k = (4 / b) ^ k * (b * x / 4) ^ k := by
    rw [← mul_pow]; congr 1; field_simp
  rw [e]
  have : 0 ≤ (4 / b) ^ k := by positivity
  nlinarith

/-- The dominating constant. -/
def domC (s : ℝ) (k : ℕ) : ℝ := exp (1 / 4) * k ! * (4 / bS s) ^ k * 2

/-- Pointwise domination of the weighted density. -/
lemma dom_bound {s : ℝ} (hs : 0 ≤ s) (hu : 1 / 4 ≤ u0 s) (k : ℕ) {T : ℝ} (hT0 : 0 ≤ T)
    (hT : T ≤ bS s / 4) (y : ℝ) :
    |y - y0 s| ^ k * exp (T * |y - y0 s|) * exp (Fs s y) ≤
      exp (Fs s (y0 s)) * domC s k * (1 + (bS s / 2 * (y - y0 s)) ^ 2)⁻¹ := by
  set z := y - y0 s with hz
  set b := bS s with hb
  have hb0 : 0 < b := bS_pos s
  have hz0 := abs_nonneg z
  have hF : Fs s y ≤ Fs s (y0 s) + (1 / 4 - b * |z|) := by
    have := Fs_sub_le hs hu z
    rw [show y0 s + z = y by rw [hz]; ring] at this
    rw [hb, bS]; linarith
  have h1 : exp (Fs s y) ≤ exp (Fs s (y0 s)) * exp (1 / 4) * exp (-(b * |z|)) := by
    rw [← exp_add, ← exp_add]; exact exp_le_exp.2 (by linarith)
  have h2 := pow_le_exp hb0 hz0 k
  have h3 := exp_neg_le_inv (b * |z| / 2) (by positivity)
  have hsq : (b * |z| / 2) ^ 2 = (b / 2 * z) ^ 2 := by
    rw [show (b * |z| / 2) ^ 2 = (b / 2) ^ 2 * |z| ^ 2 by ring, sq_abs]; ring
  rw [hsq] at h3
  -- combine the exponentials: `T|z| + b|z|/4 − b|z| ≤ −b|z|/2`
  have h4 : exp (T * |z|) * exp (b * |z| / 4) * exp (-(b * |z|)) ≤ exp (-(b * |z| / 2)) := by
    rw [← exp_add, ← exp_add]; exact exp_le_exp.2 (by nlinarith)
  have hk : (0 : ℝ) ≤ k ! := by positivity
  have hA : 0 ≤ (k ! : ℝ) * (4 / b) ^ k := by positivity
  calc |z| ^ k * exp (T * |z|) * exp (Fs s y)
      ≤ (k ! * (4 / b) ^ k * exp (b * |z| / 4)) * exp (T * |z|) *
          (exp (Fs s (y0 s)) * exp (1 / 4) * exp (-(b * |z|))) := by
        gcongr
    _ = exp (Fs s (y0 s)) * exp (1 / 4) * (k ! * (4 / b) ^ k) *
          (exp (T * |z|) * exp (b * |z| / 4) * exp (-(b * |z|))) := by ring
    _ ≤ exp (Fs s (y0 s)) * exp (1 / 4) * (k ! * (4 / b) ^ k) * exp (-(b * |z| / 2)) := by
        gcongr
    _ ≤ exp (Fs s (y0 s)) * exp (1 / 4) * (k ! * (4 / b) ^ k) * (2 * (1 + (b / 2 * z) ^ 2)⁻¹) := by
        gcongr
    _ = exp (Fs s (y0 s)) * domC s k * (1 + (b / 2 * z) ^ 2)⁻¹ := by
        rw [domC, ← hb]; ring

lemma integrable_inv_shift (c y₀ : ℝ) (hc : c ≠ 0) :
    Integrable (fun y : ℝ => (1 + (c * (y - y₀)) ^ 2)⁻¹) := by
  have h := (integrable_inv_one_add_sq.comp_mul_left' hc).comp_sub_right y₀
  exact h

lemma integral_inv_shift (c y₀ : ℝ) (hc : 0 < c) :
    ∫ y : ℝ, (1 + (c * (y - y₀)) ^ 2)⁻¹ = π / c := by
  have h1 := integral_sub_right_eq_self (μ := volume) (fun y : ℝ => (1 + (c * y) ^ 2)⁻¹) y₀
  rw [h1, Measure.integral_comp_mul_left (fun x : ℝ => (1 + x ^ 2)⁻¹) c,
    integral_univ_inv_one_add_sq, smul_eq_mul, abs_of_pos (inv_pos.2 hc)]
  field_simp

/-- The moment integrand `|z|^k e^{T|z|} wΦ`. -/
def momInt (s : ℝ) (k : ℕ) (T y : ℝ) : ℝ := |y - y0 s| ^ k * exp (T * |y - y0 s|) * wΦ s y

lemma momInt_nonneg (s : ℝ) (k : ℕ) (T y : ℝ) : 0 ≤ momInt s k T y := by
  unfold momInt; have := wΦ_nonneg s y; positivity

lemma momInt_le {s : ℝ} (hs : 0 ≤ s) (hu : 1 / 4 ≤ u0 s) (k : ℕ) {T : ℝ} (hT0 : 0 ≤ T)
    (hT : T ≤ bS s / 4) (y : ℝ) :
    momInt s k T y ≤ Cω * exp (Fs s (y0 s)) * domC s k * (1 + (bS s / 2 * (y - y0 s)) ^ 2)⁻¹ := by
  have h := dom_bound hs hu k hT0 hT y
  have hw := wΦ_le s y
  have h0 : 0 ≤ |y - y0 s| ^ k * exp (T * |y - y0 s|) := by positivity
  unfold momInt
  calc |y - y0 s| ^ k * exp (T * |y - y0 s|) * wΦ s y
      ≤ |y - y0 s| ^ k * exp (T * |y - y0 s|) * (Cω * exp (Fs s y)) :=
        mul_le_mul_of_nonneg_left hw h0
    _ = Cω * (|y - y0 s| ^ k * exp (T * |y - y0 s|) * exp (Fs s y)) := by ring
    _ ≤ Cω * (exp (Fs s (y0 s)) * domC s k * (1 + (bS s / 2 * (y - y0 s)) ^ 2)⁻¹) :=
        mul_le_mul_of_nonneg_left h Cω_pos.le
    _ = _ := by ring

lemma integrable_momInt {s : ℝ} (hs : 0 ≤ s) (hu : 1 / 4 ≤ u0 s) (k : ℕ) {T : ℝ} (hT0 : 0 ≤ T)
    (hT : T ≤ bS s / 4) : Integrable (momInt s k T) := by
  have hb := bS_pos s
  refine ((integrable_inv_shift (bS s / 2) (y0 s) (by positivity)).const_mul
    (Cω * exp (Fs s (y0 s)) * domC s k)).mono' ?_ (Eventually.of_forall fun y => ?_)
  · have := continuous_wΦ s
    unfold momInt
    exact (by fun_prop : Continuous _).aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_of_nonneg (momInt_nonneg s k T y)]
    exact momInt_le hs hu k hT0 hT y

lemma integral_momInt_le {s : ℝ} (hs : 0 ≤ s) (hu : 1 / 4 ≤ u0 s) (k : ℕ) {T : ℝ} (hT0 : 0 ≤ T)
    (hT : T ≤ bS s / 4) :
    ∫ y, momInt s k T y ≤ Cω * exp (Fs s (y0 s)) * domC s k * (2 * π / bS s) := by
  have hb := bS_pos s
  have hint := integrable_inv_shift (bS s / 2) (y0 s) (by positivity)
  calc ∫ y, momInt s k T y
      ≤ ∫ y, Cω * exp (Fs s (y0 s)) * domC s k * (1 + (bS s / 2 * (y - y0 s)) ^ 2)⁻¹ :=
        integral_mono (integrable_momInt hs hu k hT0 hT) (hint.const_mul _)
          (fun y => momInt_le hs hu k hT0 hT y)
    _ = Cω * exp (Fs s (y0 s)) * domC s k * (2 * π / bS s) := by
        rw [integral_const_mul, integral_inv_shift _ _ (by positivity)]
        congr 1; field_simp

lemma integrable_wΦ {s : ℝ} (hs : 0 ≤ s) (hu : 1 / 4 ≤ u0 s) : Integrable (wΦ s) := by
  have hb : 0 ≤ bS s / 4 := by have := bS_pos s; positivity
  exact (integrable_momInt hs hu 0 le_rfl hb).congr
    (Eventually.of_forall fun y => by simp [momInt])

/-- The total mass is at least that of `|z| ≤ ρ = (320λ)^{−1/2}`. -/
lemma integral_wΦ_ge {s : ℝ} (hs : 0 ≤ s) (hu : 1 / 4 ≤ u0 s) :
    cω * exp (Fs s (y0 s) - 1 / 2) * (2 / Real.sqrt (320 * lam s)) ≤ ∫ y, wΦ s y := by
  set ρ := 1 / Real.sqrt (320 * lam s) with hρ
  have hρ0 : 0 < ρ := by rw [hρ]; have := Real.sqrt_pos.2 (by have := lam_pos s; positivity :
    (0 : ℝ) < 320 * lam s); positivity
  have hint := integrable_wΦ hs hu
  have hsub : ∫ y in Icc (y0 s - ρ) (y0 s + ρ), cω * exp (Fs s (y0 s) - 1 / 2) ≤
      ∫ y in Icc (y0 s - ρ) (y0 s + ρ), wΦ s y := by
    refine setIntegral_mono_on (integrableOn_const (by simp)) hint.integrableOn
      measurableSet_Icc fun y hy => ?_
    have hy' : |y - y0 s| ≤ ρ := by
      rw [abs_le]; constructor <;> linarith [hy.1, hy.2]
    have h := Fs_sub_ge hs hu (z := y - y0 s) (by rw [← hρ]; exact hy')
    rw [show y0 s + (y - y0 s) = y by ring] at h
    refine le_trans ?_ (le_wΦ s y)
    exact mul_le_mul_of_nonneg_left (exp_le_exp.2 (by linarith)) cω_pos.le
  have hall := setIntegral_le_integral (s := Icc (y0 s - ρ) (y0 s + ρ)) hint
    (Eventually.of_forall fun y => wΦ_nonneg s y)
  rw [setIntegral_const, Real.volume_real_Icc_of_le (by linarith), smul_eq_mul] at hsub
  have e : 2 / Real.sqrt (320 * lam s) = y0 s + ρ - (y0 s - ρ) := by rw [hρ]; ring
  rw [e]
  linarith

/-- The concentration constant. -/
def Kc (k : ℕ) : ℝ := Cω / cω * exp (3 / 4) * k ! * 40 ^ k * (20 * π * Real.sqrt 320)

/-- **Concentration.** `∫ |z|^k e^{T|z|} wΦ ≤ Kc k · λ^{−k/2} · ∫ wΦ`. -/
theorem concentration {s : ℝ} (hs : 0 ≤ s) (hu : 1 / 4 ≤ u0 s) (k : ℕ) {T : ℝ} (hT0 : 0 ≤ T)
    (hT : T ≤ bS s / 4) :
    ∫ y, momInt s k T y ≤ Kc k * (1 / Real.sqrt (lam s)) ^ k * ∫ y, wΦ s y := by
  have hl := lam_pos s
  have hsl : 0 < Real.sqrt (lam s) := Real.sqrt_pos.2 hl
  have h320 : Real.sqrt (320 * lam s) = Real.sqrt 320 * Real.sqrt (lam s) :=
    Real.sqrt_mul (by norm_num) _
  have hs320 : 0 < Real.sqrt 320 := Real.sqrt_pos.2 (by norm_num)
  have hN := integral_momInt_le hs hu k hT0 hT
  have hD := integral_wΦ_ge hs hu
  have hB : 0 < cω * exp (Fs s (y0 s) - 1 / 2) * (2 / Real.sqrt (320 * lam s)) := by
    have := cω_pos; have : 0 < Real.sqrt (320 * lam s) := by rw [h320]; positivity
    positivity
  -- `N ≤ A = (A/B)·B ≤ (A/B)·D`, and `A/B = Kc k · λ^{−k/2}`
  have hAB : Cω * exp (Fs s (y0 s)) * domC s k * (2 * π / bS s) =
      Kc k * (1 / Real.sqrt (lam s)) ^ k *
        (cω * exp (Fs s (y0 s) - 1 / 2) * (2 / Real.sqrt (320 * lam s))) := by
    rw [domC, bS, Kc, h320, exp_sub]
    have hc := cω_pos.ne'
    have e34 : exp (3 / 4) = exp (1 / 4) * exp (1 / 2) := by rw [← exp_add]; norm_num
    rw [e34]
    have h4 : 4 / (Real.sqrt (lam s) / 10) = 40 * (1 / Real.sqrt (lam s)) := by
      field_simp; ring
    rw [h4, mul_pow]
    field_simp
    ring
  rw [hAB] at hN
  have hK : 0 ≤ Kc k * (1 / Real.sqrt (lam s)) ^ k := by
    unfold Kc; have := cω_pos; have := Cω_pos; have := pi_pos; positivity
  exact hN.trans (mul_le_mul_of_nonneg_left hD hK)

end XiJensenLarge
