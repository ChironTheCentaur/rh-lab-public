import Mathlib

/-!
Partial Li, rung L1 (problems/partial_li/LEAN_PLAN.md): the per-zero inequalities behind
problems/partial_li/PROOF.md §3 and BROWN_FIX.md (3.1). Pure real and complex analysis; no ζ.

For a zero ρ write w = 1 − 1/ρ. The reflected zero 1 − ρ̄ has w' = (w̄)⁻¹, so the pair contributes

  Re(1 − wⁿ) + Re(1 − w'ⁿ) = 2 − Re z − Re z⁻¹,   z = wⁿ,

and `pair_lower` bounds this below by 2(1 − cos(n·arg w)) − (‖z‖ + ‖z‖⁻¹ − 2): the positivity term
minus a loss that vanishes when ‖w‖ = 1 (ρ on the critical line). `one_sub_cos_ge` turns the first
term into 2(nθ)²/π² when nθ ≤ π, `normSq_w_le` / `inv_normSq_w_le` bound the loss through
‖w‖^{±2} ≤ 1 + 1/γ², and `arctan_le_arg_w` / `arg_w_le` bound the angle θ = arg w.
-/

open Complex

noncomputable section

namespace LeanClassics.PartialLi

/-- 1 − cos x ≥ 2x²/π² on [0, π] (from sin y ≥ 2y/π on [0, π/2]). -/
theorem one_sub_cos_ge {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ Real.pi) :
    2 * x ^ 2 / Real.pi ^ 2 ≤ 1 - Real.cos x := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hs : 2 / Real.pi * (x / 2) ≤ Real.sin (x / 2) :=
    Real.mul_le_sin (by linarith) (by linarith)
  have hc : Real.cos x = 1 - 2 * Real.sin (x / 2) ^ 2 := by
    have h2 : Real.cos x = Real.cos (2 * (x / 2)) := by ring_nf
    rw [h2, Real.cos_two_mul, Real.cos_sq']
    ring
  have hnn : 0 ≤ 2 / Real.pi * (x / 2) := by positivity
  have hsq : (2 / Real.pi * (x / 2)) ^ 2 ≤ Real.sin (x / 2) ^ 2 := pow_le_pow_left₀ hnn hs 2
  have : 2 / Real.pi * (x / 2) = x / Real.pi := by field_simp
  rw [this, div_pow] at hsq
  rw [hc]
  have : 2 * x ^ 2 / Real.pi ^ 2 = 2 * (x ^ 2 / Real.pi ^ 2) := by ring
  rw [this]
  linarith

/-- Polar form of the real part of a power. -/
theorem re_pow_eq (w : ℂ) (n : ℕ) : (w ^ n).re = ‖w‖ ^ n * Real.cos (n * arg w) := by
  conv_lhs => rw [← norm_mul_exp_arg_mul_I w]
  rw [mul_pow, ← Complex.exp_nat_mul, ← Complex.ofReal_pow]
  have : (n : ℂ) * (↑(arg w) * I) = ↑((n : ℝ) * arg w) * I := by push_cast; ring
  rw [this, Complex.re_ofReal_mul, exp_ofReal_mul_I_re]

/-- The reflected zero: 1 − 1/(1 − ρ̄) = (w̄)⁻¹ with w = 1 − 1/ρ. -/
theorem w_refl {ρ : ℂ} (h0 : ρ ≠ 0) (h1 : ρ ≠ 1) :
    1 - 1 / (1 - (starRingEnd ℂ) ρ) = ((starRingEnd ℂ) (1 - 1 / ρ))⁻¹ := by
  have h0' : (starRingEnd ℂ) ρ ≠ 0 := by simpa using h0
  have h1' : (starRingEnd ℂ) ρ - 1 ≠ 0 := by
    intro h; apply h1
    have : (starRingEnd ℂ) ρ = 1 := sub_eq_zero.1 h
    simpa using congrArg (starRingEnd ℂ) this
  have h1'' : 1 - (starRingEnd ℂ) ρ ≠ 0 := by
    intro h; apply h1'; rw [← neg_sub, h, neg_zero]
  rw [map_sub, map_one, map_div₀, map_one]
  field_simp
  ring

/-- Re(1 − wⁿ) + Re(1 − ((w̄)⁻¹)ⁿ) = 2 − Re z − Re z⁻¹ with z = wⁿ. -/
theorem pair_eq (w : ℂ) (n : ℕ) :
    (1 - w ^ n).re + (1 - ((starRingEnd ℂ) w)⁻¹ ^ n).re = 2 - (w ^ n).re - ((w ^ n)⁻¹).re := by
  have : ((starRingEnd ℂ) w)⁻¹ ^ n = (starRingEnd ℂ) ((w ^ n)⁻¹) := by
    rw [map_inv₀, map_pow, inv_pow]
  rw [this, sub_re, sub_re, one_re, conj_re]
  ring

/-- The pair bound: 2 − Re z − Re z⁻¹ ≥ 2(1 − Re z/‖z‖) − (‖z‖ + ‖z‖⁻¹ − 2) for z ≠ 0. -/
theorem pair_lower {z : ℂ} (hz : z ≠ 0) :
    2 * (1 - z.re / ‖z‖) - (‖z‖ + ‖z‖⁻¹ - 2) ≤ 2 - z.re - (z⁻¹).re := by
  have hr : 0 < ‖z‖ := norm_pos_iff.2 hz
  set r := ‖z‖ with hrdef
  set c := z.re / r with hcdef
  have hc1 : c ≤ 1 := by
    rw [hcdef, div_le_one hr]; exact Complex.re_le_norm z
  have hzre : z.re = r * c := by rw [hcdef]; field_simp
  have hinv : (z⁻¹).re = c / r := by
    rw [inv_re, hcdef, Complex.normSq_eq_norm_sq, ← hrdef]; field_simp
  rw [hzre, hinv]
  have hamgm : 0 ≤ r + r⁻¹ - 2 := by
    have : r + r⁻¹ - 2 = (r - 1) ^ 2 / r := by field_simp; ring
    rw [this]; positivity
  have key : (2 - r * c - c / r) - (2 * (1 - c) - (r + r⁻¹ - 2)) = (1 - c) * (r + r⁻¹ - 2) := by
    field_simp; ring
  have : 0 ≤ (1 - c) * (r + r⁻¹ - 2) := mul_nonneg (by linarith) hamgm
  linarith

/-- The pair bound in polar form, for w = 1 − 1/ρ: positivity 2(1 − cos(n arg w)) minus the loss. -/
theorem pair_lower_polar {w : ℂ} (hw : w ≠ 0) (n : ℕ) :
    2 * (1 - Real.cos (n * arg w)) - (‖w‖ ^ n + (‖w‖ ^ n)⁻¹ - 2) ≤
      (1 - w ^ n).re + (1 - ((starRingEnd ℂ) w)⁻¹ ^ n).re := by
  have hz : w ^ n ≠ 0 := pow_ne_zero n hw
  have h := pair_lower hz
  rw [pair_eq]
  have hn : ‖w ^ n‖ = ‖w‖ ^ n := norm_pow w n
  have hpos : 0 < ‖w‖ ^ n := by positivity
  have hc : (w ^ n).re / ‖w ^ n‖ = Real.cos (n * arg w) := by
    rw [re_pow_eq, hn]; field_simp
  rw [hc, hn] at h
  exact h

/-! ### The loss: ‖w‖^{±2} ≤ 1 + 1/γ² -/

theorem normSq_sub_one' (ρ : ℂ) : Complex.normSq (ρ - 1) = Complex.normSq ρ + 1 - 2 * ρ.re := by
  simp [Complex.normSq_apply]; ring

theorem normSq_w {ρ : ℂ} (h0 : ρ ≠ 0) :
    Complex.normSq (1 - 1 / ρ) = Complex.normSq (ρ - 1) / Complex.normSq ρ := by
  have : 1 - 1 / ρ = (ρ - 1) / ρ := by field_simp
  rw [this, Complex.normSq_div]

theorem normSq_w_le {ρ : ℂ} (hre : 0 ≤ ρ.re) (him : ρ.im ≠ 0) :
    Complex.normSq (1 - 1 / ρ) ≤ 1 + 1 / ρ.im ^ 2 := by
  have h0 : ρ ≠ 0 := fun h => him (by simp [h])
  have hN : 0 < Complex.normSq ρ := Complex.normSq_pos.2 h0
  have hg : 0 < ρ.im ^ 2 := by positivity
  have hle : ρ.im ^ 2 ≤ Complex.normSq ρ := by
    rw [Complex.normSq_apply]; nlinarith [sq_nonneg ρ.re]
  rw [normSq_w h0, normSq_sub_one', div_le_iff₀ hN]
  have : 1 / ρ.im ^ 2 * Complex.normSq ρ ≥ 1 := by
    rw [ge_iff_le, div_mul_eq_mul_div, one_mul, one_le_div hg]; exact hle
  nlinarith

theorem inv_normSq_w_le {ρ : ℂ} (hre : ρ.re ≤ 1) (him : ρ.im ≠ 0) :
    (Complex.normSq (1 - 1 / ρ))⁻¹ ≤ 1 + 1 / ρ.im ^ 2 := by
  have h0 : ρ ≠ 0 := fun h => him (by simp [h])
  have h1 : ρ - 1 ≠ 0 := fun h => him (by
    have : ρ = 1 := sub_eq_zero.1 h
    simp [this])
  have hN1 : 0 < Complex.normSq (ρ - 1) := Complex.normSq_pos.2 h1
  have hg : 0 < ρ.im ^ 2 := by positivity
  have hle : ρ.im ^ 2 ≤ Complex.normSq (ρ - 1) := by
    rw [Complex.normSq_apply]; simp; nlinarith [sq_nonneg (ρ.re - 1)]
  rw [normSq_w h0, inv_div, div_le_iff₀ hN1]
  have hρ : Complex.normSq ρ = Complex.normSq (ρ - 1) + 2 * ρ.re - 1 := by
    rw [normSq_sub_one']; ring
  rw [hρ]
  have : 1 / ρ.im ^ 2 * Complex.normSq (ρ - 1) ≥ 1 := by
    rw [ge_iff_le, div_mul_eq_mul_div, one_mul, one_le_div hg]; exact hle
  nlinarith

/-! ### The angle θ = arg w -/

theorem w_re_im {ρ : ℂ} (h0 : ρ ≠ 0) :
    (1 - 1 / ρ).re = 1 - ρ.re / Complex.normSq ρ ∧ (1 - 1 / ρ).im = ρ.im / Complex.normSq ρ := by
  constructor <;> simp [Complex.div_re, Complex.div_im] <;> ring

/-- For 0 ≤ Re ρ ≤ 1 and Im ρ ≥ 1: arg w = arctan(γ / (|ρ|² − β)). -/
theorem arg_w_eq {ρ : ℂ} (hre0 : 0 ≤ ρ.re) (hre1 : ρ.re ≤ 1) (him : 1 ≤ ρ.im) :
    arg (1 - 1 / ρ) = Real.arctan (ρ.im / (Complex.normSq ρ - ρ.re)) := by
  have h0 : ρ ≠ 0 := fun h => by simp [h] at him; linarith
  have hN : 0 < Complex.normSq ρ := Complex.normSq_pos.2 h0
  have hD : 0 < Complex.normSq ρ - ρ.re := by
    rw [Complex.normSq_apply]; nlinarith
  obtain ⟨hr, hi⟩ := w_re_im h0
  have hwr : 0 < (1 - 1 / ρ).re := by
    rw [hr, sub_pos, div_lt_one hN]; linarith
  have hwi : 0 < (1 - 1 / ρ).im := by rw [hi]; exact div_pos (by linarith) hN
  have harg0 : 0 ≤ arg (1 - 1 / ρ) := arg_nonneg_iff.2 hwi.le
  have hlt : |arg (1 - 1 / ρ)| < Real.pi / 2 := abs_arg_lt_pi_div_two_iff.2 (Or.inl hwr)
  rw [abs_lt] at hlt
  have htan := tan_arg (1 - 1 / ρ)
  have hq : (1 - 1 / ρ).im / (1 - 1 / ρ).re = ρ.im / (Complex.normSq ρ - ρ.re) := by
    rw [hr, hi]; field_simp
  rw [hq] at htan
  rw [← htan, Real.arctan_tan hlt.1 hlt.2]

/-- Lower angle bound: arg w ≥ arctan(1/γ). -/
theorem arctan_le_arg_w {ρ : ℂ} (hre0 : 0 ≤ ρ.re) (hre1 : ρ.re ≤ 1) (him : 1 ≤ ρ.im) :
    Real.arctan (1 / ρ.im) ≤ arg (1 - 1 / ρ) := by
  rw [arg_w_eq hre0 hre1 him, Real.arctan_le_arctan_iff]
  have hD : 0 < Complex.normSq ρ - ρ.re := by
    rw [Complex.normSq_apply]; nlinarith
  have hγ : 0 < ρ.im := by linarith
  rw [div_le_div_iff₀ hγ hD, Complex.normSq_apply]
  nlinarith

/-- Upper angle bound: arg w ≤ γ/(γ² − 1/4). -/
theorem arg_w_le {ρ : ℂ} (hre0 : 0 ≤ ρ.re) (hre1 : ρ.re ≤ 1) (him : 1 ≤ ρ.im) :
    arg (1 - 1 / ρ) ≤ ρ.im / (ρ.im ^ 2 - 1 / 4) := by
  rw [arg_w_eq hre0 hre1 him]
  have hD : 0 < Complex.normSq ρ - ρ.re := by
    rw [Complex.normSq_apply]; nlinarith
  have hγ : 0 < ρ.im := by linarith
  have hE : 0 < ρ.im ^ 2 - 1 / 4 := by nlinarith
  have hx : 0 ≤ ρ.im / (Complex.normSq ρ - ρ.re) := by positivity
  have h1 : Real.arctan (ρ.im / (Complex.normSq ρ - ρ.re)) ≤ ρ.im / (Complex.normSq ρ - ρ.re) := by
    have hlt := Real.arctan_lt_pi_div_two (ρ.im / (Complex.normSq ρ - ρ.re))
    have h0 := Real.arctan_nonneg.2 hx
    have := Real.le_tan h0 hlt
    rwa [Real.tan_arctan] at this
  refine h1.trans ?_
  rw [div_le_div_iff₀ hD hE, Complex.normSq_apply]
  nlinarith [sq_nonneg (ρ.re - 1 / 2)]

/-! ### The radius: A = |log ‖w‖| ≤ 1/(2γ²) -/

theorem abs_log_norm_w_le {ρ : ℂ} (hre0 : 0 ≤ ρ.re) (hre1 : ρ.re ≤ 1) (him : ρ.im ≠ 0) :
    |Real.log ‖1 - 1 / ρ‖| ≤ 1 / (2 * ρ.im ^ 2) := by
  have h0 : ρ ≠ 0 := fun h => him (by simp [h])
  have hns : 0 < Complex.normSq (1 - 1 / ρ) := by
    have h1 : ρ - 1 ≠ 0 := fun h => him (by
      have : ρ = 1 := sub_eq_zero.mp h
      simp [this])
    rw [normSq_w h0]
    exact div_pos (Complex.normSq_pos.mpr h1) (Complex.normSq_pos.mpr h0)
  have hlog : Real.log ‖1 - 1 / ρ‖ = Real.log (Complex.normSq (1 - 1 / ρ)) / 2 := by
    rw [Complex.normSq_eq_norm_sq, Real.log_pow]; push_cast; ring
  rw [hlog, abs_le]
  have hu := normSq_w_le hre0 him
  have hl := inv_normSq_w_le hre1 him
  have e1 := Real.log_le_sub_one_of_pos hns
  have e2 := Real.log_le_sub_one_of_pos (inv_pos.mpr hns)
  rw [Real.log_inv] at e2
  have : 1 / (2 * ρ.im ^ 2) = (1 / ρ.im ^ 2) / 2 := by ring
  rw [this]
  constructor <;> linarith

end LeanClassics.PartialLi
