import LeanClassics.PartialLiCutoff

/-!
# Partial Li, critic path P3 rung R2: the per-zero positivity term on the full window nθ ∈ [0, 2π]

Rung R1 (`PartialLiCutoff.lean`) bounds 1 − cos u below by k·u² on [0, c] with c = 2.3243. This file keeps the exact
1 − cos on the whole window [0, 2π]:

* `one_sub_cos_scale`: t²·(1 − cos v) ≤ 1 − cos (t·v) for 0 ≤ t ≤ 1, 0 ≤ v ≤ 2π (concavity of sin on [0, π] at v/2),
  i.e. (1 − cos u)/u² is antitone on (0, 2π]. This is what lets a bound at n = N pass to every n ≤ N.
* `one_sub_cos_ge_min`: on [a, b] ⊆ [0, 2π], 1 − cos x ≥ min (1 − cos a) (1 − cos b) (1 − cos is unimodal there).
* `posW`, `posW_le`, `pair_ge_kappa_w`: the per-zero term
  posW N n ρ = (n/N)²·2·min (1 − cos (N·arctan (1/|γ|))) (1 − cos (N·|γ|/(γ² − 1/4))) when 1 ≤ |γ| and
  N·|γ|/(γ² − 1/4) ≤ 2π (else 0), and pair n ρ ≥ posW − (n/N)²·lossK κ N T ρ, with the off-line perturbation of
  θ = arg (1 − 1/ρ) carried by the two-sided bound arctan (1/γ) ≤ θ ≤ γ/(γ² − 1/4) (`arctan_le_arg_w`, `arg_w_le`).

Summing posW over the zeros (the explicit count on the two monotone pieces γ ∈ [N/2π, N/π] and γ ≥ N/π) is rung R3.
-/

open Real Set

namespace LeanClassics.PartialLi

open LeanClassics.Li LeanClassics.ZeroSum

/-- sin (t·w) ≥ t·sin w for 0 ≤ t ≤ 1, 0 ≤ w ≤ π (concavity of sin on [0, π]). -/
lemma sin_mul_ge {t w : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hw0 : 0 ≤ w) (hwπ : w ≤ π) :
    t * Real.sin w ≤ Real.sin (t * w) := by
  have h := strictConcaveOn_sin_Icc.concaveOn.2 (show (0 : ℝ) ∈ Icc 0 π from ⟨le_rfl, pi_pos.le⟩)
    (show w ∈ Icc 0 π from ⟨hw0, hwπ⟩) (show 0 ≤ 1 - t by linarith) ht0 (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.sin_zero] at h
  exact h

/-- **(1 − cos u)/u² is antitone on (0, 2π]**, in product form: t²·(1 − cos v) ≤ 1 − cos (t·v) for 0 ≤ t ≤ 1 and
0 ≤ v ≤ 2π. -/
theorem one_sub_cos_scale {t v : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hv0 : 0 ≤ v) (hv : v ≤ 2 * π) :
    t ^ 2 * (1 - Real.cos v) ≤ 1 - Real.cos (t * v) := by
  have hw0 : 0 ≤ v / 2 := by linarith
  have hwπ : v / 2 ≤ π := by linarith
  have hs := sin_mul_ge ht0 ht1 hw0 hwπ
  have hs0 : 0 ≤ Real.sin (v / 2) := Real.sin_nonneg_of_nonneg_of_le_pi hw0 hwπ
  have h1 : 1 - Real.cos v = 2 * Real.sin (v / 2) ^ 2 := by
    have := Real.cos_sq (v / 2)
    have h2 := Real.sin_sq_add_cos_sq (v / 2)
    rw [show 2 * (v / 2) = v by ring] at this
    nlinarith
  have h2 : 1 - Real.cos (t * v) = 2 * Real.sin (t * (v / 2)) ^ 2 := by
    have := Real.cos_sq (t * (v / 2))
    have h3 := Real.sin_sq_add_cos_sq (t * (v / 2))
    rw [show 2 * (t * (v / 2)) = t * v by ring] at this
    nlinarith
  rw [h1, h2]
  have hts : 0 ≤ t * Real.sin (v / 2) := mul_nonneg ht0 hs0
  nlinarith [mul_le_mul hs hs hts (hts.trans hs)]

/-- 1 − cos is unimodal on [0, 2π]: on [a, b] ⊆ [0, 2π] it is at least its smaller endpoint value. -/
theorem one_sub_cos_ge_min {a b x : ℝ} (ha : 0 ≤ a) (hax : a ≤ x) (hxb : x ≤ b) (hb : b ≤ 2 * π) :
    min (1 - Real.cos a) (1 - Real.cos b) ≤ 1 - Real.cos x := by
  rcases le_total x π with h | h
  · have : Real.cos x ≤ Real.cos a := Real.cos_le_cos_of_nonneg_of_le_pi ha h hax
    exact (min_le_left _ _).trans (by linarith)
  · have e1 : Real.cos x = Real.cos (2 * π - x) := by
      rw [Real.cos_sub, Real.cos_two_pi, Real.sin_two_pi]; ring
    have e2 : Real.cos b = Real.cos (2 * π - b) := by
      rw [Real.cos_sub, Real.cos_two_pi, Real.sin_two_pi]; ring
    have : Real.cos (2 * π - x) ≤ Real.cos (2 * π - b) :=
      Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith)
    exact (min_le_right _ _).trans (by rw [e1, e2]; linarith)

/-- The window positivity term of one zero (critic path P3, rung R2). -/
noncomputable def posW (N n : ℕ) (ρ : ℂ) : ℝ :=
  if 1 ≤ |ρ.im| ∧ (N : ℝ) * (|ρ.im| / (ρ.im ^ 2 - 1 / 4)) ≤ 2 * π then
    ((n : ℝ) / N) ^ 2 * (2 * min (1 - Real.cos (N * Real.arctan (1 / |ρ.im|)))
      (1 - Real.cos (N * (|ρ.im| / (ρ.im ^ 2 - 1 / 4)))))
  else 0

/-- Per-zero window positivity for γ ≥ 1. -/
lemma posW_le_of_im_pos {ρ : ℂ} (hre0 : 0 ≤ ρ.re) (hre1 : ρ.re ≤ 1) (him : 1 ≤ ρ.im) {n N : ℕ}
    (hnN : n ≤ N) (hN : 0 < N) (hwin : (N : ℝ) * (ρ.im / (ρ.im ^ 2 - 1 / 4)) ≤ 2 * π) :
    ((n : ℝ) / N) ^ 2 * (2 * min (1 - Real.cos (N * Real.arctan (1 / ρ.im)))
      (1 - Real.cos (N * (ρ.im / (ρ.im ^ 2 - 1 / 4))))) ≤
      2 * (1 - Real.cos (n * Complex.arg (1 - 1 / ρ))) := by
  set θ := Complex.arg (1 - 1 / ρ)
  have hlo := arctan_le_arg_w hre0 hre1 him
  have hhi := arg_w_le hre0 hre1 him
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have ha0 : 0 ≤ (N : ℝ) * Real.arctan (1 / ρ.im) :=
    mul_nonneg hN0.le (Real.arctan_nonneg.2 (by positivity))
  have hm := one_sub_cos_ge_min ha0 (mul_le_mul_of_nonneg_left hlo hN0.le)
    (mul_le_mul_of_nonneg_left hhi hN0.le) hwin
  set t : ℝ := (n : ℝ) / N
  have ht0 : 0 ≤ t := by positivity
  have ht1 : t ≤ 1 := by rw [div_le_one hN0]; exact_mod_cast hnN
  have hv0 : 0 ≤ (N : ℝ) * θ := ha0.trans (mul_le_mul_of_nonneg_left hlo hN0.le)
  have hv : (N : ℝ) * θ ≤ 2 * π := (mul_le_mul_of_nonneg_left hhi hN0.le).trans hwin
  have hsc := one_sub_cos_scale ht0 ht1 hv0 hv
  have e : t * ((N : ℝ) * θ) = n * θ := by simp only [t]; field_simp
  rw [e] at hsc
  have ht2 : 0 ≤ t ^ 2 := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hm ht2]

/-- Per-zero window positivity, either sign of γ. -/
theorem posW_le {ρ : ℂ} (hre0 : 0 ≤ ρ.re) (hre1 : ρ.re ≤ 1) {n N : ℕ} (hnN : n ≤ N) (hN : 0 < N) :
    posW N n ρ ≤ 2 * (1 - Real.cos (n * Complex.arg (1 - 1 / ρ))) := by
  unfold posW
  split_ifs with h
  · obtain ⟨him, hwin⟩ := h
    rcases le_or_gt 0 ρ.im with hs | hs
    · rw [abs_of_nonneg hs] at him hwin ⊢
      exact posW_le_of_im_pos hre0 hre1 him hnN hN hwin
    · have hc := posW_le_of_im_pos (ρ := (starRingEnd ℂ) ρ) (by simpa using hre0) (by simpa using hre1)
        (by rw [abs_of_neg hs] at him; simpa using him) hnN hN
        (by rw [abs_of_neg hs] at hwin; simpa [neg_sq] using hwin)
      rw [cos_arg_w_conj hs.ne n] at hc
      rw [abs_of_neg hs]
      simpa [neg_sq] using hc
  · have := Real.cos_le_one (n * Complex.arg (1 - 1 / ρ)); linarith

/-- **Per-zero lower bound on the window** (rung R2): pair n ρ ≥ posW N n ρ − (n/N)²·lossK κ N T ρ. -/
theorem pair_ge_kappa_w {ρ : ℂ} (hre0 : 0 < ρ.re) (hre1 : ρ.re < 1) {n N : ℕ} (hnN : n ≤ N) (hN : 0 < N)
    {T : ℝ} (hT : 0 < T) (hRH : |ρ.im| ≤ T → ρ.re = 1 / 2) {κ : ℝ} (hκ0 : 0 ≤ κ) (hκ : |2 * ρ.re - 1| ≤ κ) :
    posW N n ρ - ((n : ℝ) / N) ^ 2 * lossK κ N T ρ ≤ pair n ρ := by
  have h0 : ρ ≠ 0 := fun h => by rw [h] at hre0; simp at hre0
  have h1 : ρ ≠ 1 := fun h => by rw [h] at hre1; simp at hre1
  have hw0 : 1 - 1 / ρ ≠ 0 := by
    intro h; apply h1
    have : (1 : ℂ) = 1 / ρ := by linear_combination h
    field_simp at this; exact this
  have hpl := pair_lower_polar hw0 n
  rw [← w_refl h0 h1] at hpl
  have hpos := posW_le hre0.le hre1.le hnN hN (ρ := ρ)
  have hloss : ‖1 - 1 / ρ‖ ^ n + (‖1 - 1 / ρ‖ ^ n)⁻¹ - 2 ≤ ((n : ℝ) / N) ^ 2 * lossK κ N T ρ := by
    unfold lossK; split_ifs with hγ
    · exact loss_le_phi_kappa hγ hT hκ0 hκ hnN hN
    · rw [loss_eq_zero (hRH (not_lt.1 hγ)) n, mul_zero]
  unfold pair
  linarith

end LeanClassics.PartialLi
