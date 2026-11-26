import LeanClassics.PartialLiPair

/-!
Partial Li, rung L3a (problems/partial_li/LEAN_PLAN.md): the per-zero lower bound used in the assembly,
PROOF.md §3(d)-(e) in the form proved here. For a zero ρ = β + iγ with 0 ≤ β ≤ 1 put w = 1 − 1/ρ and

  pair n ρ = Re(1 − wⁿ) + Re(1 − (1 − 1/(1 − ρ̄))ⁿ)

(ρ together with its reflection 1 − ρ̄). Then `pair_ge`:

  pair n ρ ≥ pos − loss,
  pos  = (4n²/π²)·(Y²/(1 + Y²))/γ²   if |γ| > Y   (else 0),
  loss = n²/(4γ⁴)·exp(n/(2T²))       if |γ| > T   (else 0),

given 1 ≤ Y with nY/(Y² − 1/4) ≤ π, 0 < T, and β = 1/2 whenever |γ| ≤ T.

Differences from the paper (all only weaken constants): the angle upper bound is γ/(γ² − 1/4) (L1's
`arg_w_le`), so the positivity cutoff is the Y above instead of n/π; the angle lower bound enters as
θ² ≥ 1/(1 + γ²) (from sin(arctan(1/γ))), giving the factor Y²/(1 + Y²) instead of (1 − 1/(3Y²))²; and the
off-line radius uses L1's A ≤ 1/(2γ²) with e^x + e^{−x} − 2 ≤ x²e^{|x|}.
-/

open Complex

noncomputable section

namespace LeanClassics.PartialLi

/-- e^x + e^{−x} − 2 ≤ x² e^{|x|}. -/
lemma exp_add_exp_neg_sub_two_le (x : ℝ) :
    Real.exp x + Real.exp (-x) - 2 ≤ x ^ 2 * Real.exp |x| := by
  have key : ∀ y : ℝ, 0 ≤ y → Real.exp y + Real.exp (-y) - 2 ≤ y ^ 2 * Real.exp y := by
    intro y hy
    set a := Real.exp y
    set b := Real.exp (-y)
    have hab : a * b = 1 := by rw [← Real.exp_add]; simp
    have ha1 : 1 ≤ a := Real.one_le_exp hy
    have hb : 0 < b := Real.exp_pos _
    have h1 : -y + 1 ≤ b := by have := Real.add_one_le_exp (-y); linarith
    -- a − 1 ≤ y a
    have h2 : a - 1 ≤ y * a := by nlinarith
    have h3 : (a - 1) ^ 2 ≤ (y * a) ^ 2 := pow_le_pow_left₀ (by linarith) h2 2
    have h4 : b * (a - 1) ^ 2 ≤ b * (y * a) ^ 2 := mul_le_mul_of_nonneg_left h3 hb.le
    have e1 : b * (a - 1) ^ 2 = a + b - 2 := by
      have : b * (a - 1) ^ 2 = (a * b) * a - 2 * (a * b) + b := by ring
      rw [this, hab]; ring
    have e2 : b * (y * a) ^ 2 = y ^ 2 * a := by
      have : b * (y * a) ^ 2 = y ^ 2 * a * (a * b) := by ring
      rw [this, hab, mul_one]
    linarith
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx]; exact key x hx
  · have := key (-x) (by linarith)
    rw [abs_of_nonpos hx, neg_neg] at *
    have e : (-x) ^ 2 = x ^ 2 := by ring
    rw [e] at this; linarith

/-- The off-line loss ‖w‖ⁿ + ‖w‖⁻ⁿ − 2 of a zero with 0 ≤ β ≤ 1 above height T. -/
theorem loss_le {ρ : ℂ} (hre0 : 0 ≤ ρ.re) (hre1 : ρ.re ≤ 1) {T : ℝ} (hT : 0 < T) (hγ : T < |ρ.im|)
    (n : ℕ) :
    ‖1 - 1 / ρ‖ ^ n + (‖1 - 1 / ρ‖ ^ n)⁻¹ - 2 ≤
      (n : ℝ) ^ 2 / (4 * ρ.im ^ 4) * Real.exp (n / (2 * T ^ 2)) := by
  have him : ρ.im ≠ 0 := fun h => by rw [h, abs_zero] at hγ; linarith
  have hρ1 : ρ - 1 ≠ 0 := fun h => him (by
    have : ρ = 1 := sub_eq_zero.mp h
    simp [this])
  have h0 : ρ ≠ 0 := fun h => him (by simp [h])
  have hw : 0 < ‖1 - 1 / ρ‖ := by
    rw [norm_pos_iff]; intro h
    apply hρ1
    have : (1 : ℂ) = 1 / ρ := by linear_combination h
    field_simp at this; exact sub_eq_zero.mpr this
  set r := ‖1 - 1 / ρ‖
  set A := Real.log r
  have hA : |A| ≤ 1 / (2 * ρ.im ^ 2) := abs_log_norm_w_le hre0 hre1 him
  have hrn : r ^ n = Real.exp (n * A) := by rw [Real.exp_nat_mul, Real.exp_log hw]
  have hrn' : (r ^ n)⁻¹ = Real.exp (-(n * A)) := by rw [hrn, Real.exp_neg]
  rw [hrn', hrn]
  refine (exp_add_exp_neg_sub_two_le _).trans ?_
  have hg2 : T ^ 2 < ρ.im ^ 2 := by
    have := sq_lt_sq' (by linarith [abs_nonneg ρ.im, neg_abs_le ρ.im]) hγ
    rwa [sq_abs] at this
  have hg2p : 0 < ρ.im ^ 2 := by positivity
  have hnA : |(n : ℝ) * A| ≤ n / (2 * ρ.im ^ 2) := by
    rw [abs_mul, Nat.abs_cast]
    calc (n : ℝ) * |A| ≤ n * (1 / (2 * ρ.im ^ 2)) := mul_le_mul_of_nonneg_left hA (Nat.cast_nonneg n)
      _ = n / (2 * ρ.im ^ 2) := by ring
  have hX : (n : ℝ) / (2 * ρ.im ^ 2) ≤ n / (2 * T ^ 2) :=
    div_le_div_of_nonneg_left (Nat.cast_nonneg n) (by positivity) (by linarith)
  have hsq : ((n : ℝ) * A) ^ 2 ≤ (n : ℝ) ^ 2 / (4 * ρ.im ^ 4) := by
    have := pow_le_pow_left₀ (abs_nonneg _) hnA 2
    rw [sq_abs] at this
    calc ((n : ℝ) * A) ^ 2 ≤ (n / (2 * ρ.im ^ 2)) ^ 2 := this
      _ = (n : ℝ) ^ 2 / (4 * ρ.im ^ 4) := by ring
  have hexp : Real.exp |(n : ℝ) * A| ≤ Real.exp (n / (2 * T ^ 2)) := Real.exp_le_exp.2 (hnA.trans hX)
  exact mul_le_mul hsq hexp (Real.exp_pos _).le (by positivity)

/-- On the critical line the loss vanishes. -/
theorem loss_eq_zero {ρ : ℂ} (h : ρ.re = 1 / 2) (n : ℕ) :
    ‖1 - 1 / ρ‖ ^ n + (‖1 - 1 / ρ‖ ^ n)⁻¹ - 2 = 0 := by
  have h0 : ρ ≠ 0 := fun h0 => by rw [h0] at h; norm_num at h
  have hn : Complex.normSq (1 - 1 / ρ) = 1 := by
    have hp := (Complex.normSq_pos.2 h0).ne'
    rw [normSq_w h0, normSq_sub_one', h]; field_simp; ring
  have : ‖1 - 1 / ρ‖ = 1 := by
    rw [← Real.sqrt_one, ← hn, Complex.norm_def]
  rw [this]; norm_num

/-- θ² ≥ 1/(1 + γ²) for θ = arg w, 0 ≤ β ≤ 1, γ ≥ 1. -/
lemma arg_w_sq_ge {ρ : ℂ} (hre0 : 0 ≤ ρ.re) (hre1 : ρ.re ≤ 1) (him : 1 ≤ ρ.im) :
    1 / (1 + ρ.im ^ 2) ≤ arg (1 - 1 / ρ) ^ 2 := by
  have hγ : 0 < ρ.im := by linarith
  set x := 1 / ρ.im
  have hx : 0 < x := by positivity
  have h1 : Real.arctan x ≤ arg (1 - 1 / ρ) := arctan_le_arg_w hre0 hre1 him
  have h2 : Real.sin (Real.arctan x) ≤ Real.arctan x := Real.sin_le (Real.arctan_nonneg.2 hx.le)
  have h3 : 0 ≤ Real.sin (Real.arctan x) := Real.sin_arctan_nonneg.2 hx.le
  have h4 : Real.sin (Real.arctan x) ^ 2 = 1 / (1 + ρ.im ^ 2) := by
    rw [Real.sin_arctan, div_pow, Real.sq_sqrt (by positivity)]
    simp only [x]; field_simp; ring
  rw [← h4]
  exact pow_le_pow_left₀ h3 (h2.trans h1) 2

/-- x/(x² − 1/4) is decreasing for x ≥ 1. -/
lemma ratio_anti {a Y : ℝ} (hY : 1 ≤ Y) (ha : Y ≤ a) : a / (a ^ 2 - 1 / 4) ≤ Y / (Y ^ 2 - 1 / 4) := by
  have hY' : 0 < Y ^ 2 - 1 / 4 := by nlinarith
  have ha' : 0 < a ^ 2 - 1 / 4 := by nlinarith
  rw [div_le_div_iff₀ ha' hY']
  nlinarith [mul_nonneg (sub_nonneg.2 ha) (by nlinarith : (0 : ℝ) ≤ a * Y + 1 / 4)]

/-- Positivity from one high zero with γ > Y ≥ 1 (γ > 0 case). -/
lemma pos_le_of_im_pos {ρ : ℂ} (hre0 : 0 ≤ ρ.re) (hre1 : ρ.re ≤ 1) {n : ℕ} {Y : ℝ} (hY : 1 ≤ Y)
    (hYn : n * Y / (Y ^ 2 - 1 / 4) ≤ Real.pi) (hγ : Y < ρ.im) :
    4 * (n : ℝ) ^ 2 / Real.pi ^ 2 * (Y ^ 2 / (1 + Y ^ 2)) / ρ.im ^ 2 ≤
      2 * (1 - Real.cos (n * arg (1 - 1 / ρ))) := by
  have him : 1 ≤ ρ.im := by linarith
  have hpi := Real.pi_pos
  set θ := arg (1 - 1 / ρ)
  have hθ0 : 0 ≤ θ := (Real.arctan_nonneg.2 (by positivity)).trans (arctan_le_arg_w hre0 hre1 him)
  have hθ1 : θ ≤ ρ.im / (ρ.im ^ 2 - 1 / 4) := arg_w_le hre0 hre1 him
  have hnθ : (n : ℝ) * θ ≤ Real.pi := by
    calc (n : ℝ) * θ ≤ n * (ρ.im / (ρ.im ^ 2 - 1 / 4)) :=
          mul_le_mul_of_nonneg_left hθ1 (Nat.cast_nonneg n)
      _ ≤ n * (Y / (Y ^ 2 - 1 / 4)) :=
          mul_le_mul_of_nonneg_left (ratio_anti hY hγ.le) (Nat.cast_nonneg n)
      _ = n * Y / (Y ^ 2 - 1 / 4) := by ring
      _ ≤ Real.pi := hYn
  have hcos := one_sub_cos_ge (mul_nonneg (Nat.cast_nonneg n) hθ0) hnθ
  have hθsq := arg_w_sq_ge hre0 hre1 him
  have hg2 : 0 < ρ.im ^ 2 := by positivity
  have hc : Y ^ 2 / (1 + Y ^ 2) / ρ.im ^ 2 ≤ 1 / (1 + ρ.im ^ 2) := by
    rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [pow_le_pow_left₀ (by linarith) hγ.le 2]
  calc 4 * (n : ℝ) ^ 2 / Real.pi ^ 2 * (Y ^ 2 / (1 + Y ^ 2)) / ρ.im ^ 2
      = 4 * (n : ℝ) ^ 2 / Real.pi ^ 2 * (Y ^ 2 / (1 + Y ^ 2) / ρ.im ^ 2) := by ring
    _ ≤ 4 * (n : ℝ) ^ 2 / Real.pi ^ 2 * (1 / (1 + ρ.im ^ 2)) :=
        mul_le_mul_of_nonneg_left hc (by positivity)
    _ ≤ 4 * (n : ℝ) ^ 2 / Real.pi ^ 2 * θ ^ 2 := mul_le_mul_of_nonneg_left hθsq (by positivity)
    _ = 2 * (2 * ((n : ℝ) * θ) ^ 2 / Real.pi ^ 2) := by ring
    _ ≤ 2 * (1 - Real.cos (n * θ)) := by linarith

/-- cos(n·arg w) is unchanged by ρ ↦ ρ̄. -/
lemma cos_arg_w_conj {ρ : ℂ} (him : ρ.im ≠ 0) (n : ℕ) :
    Real.cos (n * arg (1 - 1 / (starRingEnd ℂ) ρ)) = Real.cos (n * arg (1 - 1 / ρ)) := by
  have hw : 1 - 1 / (starRingEnd ℂ) ρ = (starRingEnd ℂ) (1 - 1 / ρ) := by simp
  have h0 : ρ ≠ 0 := fun h => him (by simp [h])
  have hne : arg (1 - 1 / ρ) ≠ Real.pi := by
    intro h
    rw [Complex.arg_eq_pi_iff] at h
    have := (w_re_im h0).2
    rw [h.2] at this
    have hn : 0 < Complex.normSq ρ := Complex.normSq_pos.2 h0
    have : ρ.im = 0 := by
      have h' : ρ.im / Complex.normSq ρ = 0 := this.symm
      rcases div_eq_zero_iff.1 h' with h'' | h''
      · exact h''
      · exact absurd h'' hn.ne'
    exact him this
  rw [hw, Complex.arg_conj, if_neg hne, mul_neg, Real.cos_neg]

/-- Positivity from one high zero, either sign of γ. -/
theorem pos_le {ρ : ℂ} (hre0 : 0 ≤ ρ.re) (hre1 : ρ.re ≤ 1) {n : ℕ} {Y : ℝ} (hY : 1 ≤ Y)
    (hYn : n * Y / (Y ^ 2 - 1 / 4) ≤ Real.pi) (hγ : Y < |ρ.im|) :
    4 * (n : ℝ) ^ 2 / Real.pi ^ 2 * (Y ^ 2 / (1 + Y ^ 2)) / ρ.im ^ 2 ≤
      2 * (1 - Real.cos (n * arg (1 - 1 / ρ))) := by
  rcases le_or_gt 0 ρ.im with h | h
  · rw [abs_of_nonneg h] at hγ; exact pos_le_of_im_pos hre0 hre1 hY hYn hγ
  · rw [abs_of_neg h] at hγ
    have hc := pos_le_of_im_pos (ρ := (starRingEnd ℂ) ρ) (by simpa using hre0) (by simpa using hre1) hY hYn
      (by simpa using hγ)
    have him : ρ.im ≠ 0 := h.ne
    rw [cos_arg_w_conj him] at hc
    simpa using hc

/-- The pair sum of ρ and its reflection 1 − ρ̄. -/
def pair (n : ℕ) (ρ : ℂ) : ℝ :=
  (1 - (1 - 1 / ρ) ^ n).re + (1 - (1 - 1 / (1 - (starRingEnd ℂ) ρ)) ^ n).re

/-- The positivity term of one zero. -/
def posT (n : ℕ) (Y : ℝ) (ρ : ℂ) : ℝ :=
  if Y < |ρ.im| then 4 * (n : ℝ) ^ 2 / Real.pi ^ 2 * (Y ^ 2 / (1 + Y ^ 2)) / ρ.im ^ 2 else 0

/-- The loss bound of one zero. -/
def lossT (n : ℕ) (T : ℝ) (ρ : ℂ) : ℝ :=
  if T < |ρ.im| then (n : ℝ) ^ 2 / (4 * ρ.im ^ 4) * Real.exp (n / (2 * T ^ 2)) else 0

/-- Per-zero lower bound: pair n ρ ≥ posT − lossT. -/
theorem pair_ge {ρ : ℂ} (hre0 : 0 < ρ.re) (hre1 : ρ.re < 1) {n : ℕ} {Y T : ℝ} (hY : 1 ≤ Y)
    (hYn : n * Y / (Y ^ 2 - 1 / 4) ≤ Real.pi) (hT : 0 < T) (hRH : |ρ.im| ≤ T → ρ.re = 1 / 2) :
    posT n Y ρ - lossT n T ρ ≤ pair n ρ := by
  have h0 : ρ ≠ 0 := fun h => by rw [h] at hre0; simp at hre0
  have h1 : ρ ≠ 1 := fun h => by rw [h] at hre1; simp at hre1
  have hw0 : 1 - 1 / ρ ≠ 0 := by
    intro h; apply h1
    have : (1 : ℂ) = 1 / ρ := by linear_combination h
    field_simp at this; exact this
  have hpl := pair_lower_polar hw0 n
  rw [← w_refl h0 h1] at hpl
  have hpos : posT n Y ρ ≤ 2 * (1 - Real.cos (n * arg (1 - 1 / ρ))) := by
    unfold posT; split_ifs with hγ
    · exact pos_le hre0.le hre1.le hY hYn hγ
    · have := Real.cos_le_one (n * arg (1 - 1 / ρ)); linarith
  have hloss : ‖1 - 1 / ρ‖ ^ n + (‖1 - 1 / ρ‖ ^ n)⁻¹ - 2 ≤ lossT n T ρ := by
    unfold lossT; split_ifs with hγ
    · exact loss_le hre0.le hre1.le hT hγ n
    · rw [loss_eq_zero (hRH (not_lt.1 hγ)) n]
  unfold pair
  linarith

end LeanClassics.PartialLi
