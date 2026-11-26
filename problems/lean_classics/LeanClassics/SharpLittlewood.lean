import LeanClassics.SharpCore
import LeanClassics.SharpTransfer

/-!
# Littlewood's `(lll x)²` rate under `ELI2` with the constant `1/(4π max(A,2)²)`

`LittlewoodELI2` proves, under `ELI2` at exponent `A`, `θ(t) > t + c (lll t)² √t` i.o. for
`c = 1/(1200 π e^{1/2} (A + 4)²)`. With the sharp pieces (littlewood-sharp-2026-10-28/PLAN.md, rung R1):

* `theta_gt_rate_sq_sharp_of_RH`: under RH and `ELI2At A`, for EVERY `c < 1/(4π max(A,2)²)`,
  `θ(t) > t + c (lll t)² √t` for arbitrarily large `t`.
* `psi_gt_rate_sq_sharp`, `theta_gt_rate_sq_sharp`: the same under `ELI2At A` alone (if RH fails, Landau's
  one-sided theorem gives far more).
* `psi_gt_rate_sq_sharp_of_ELI`: Lamzouri's `ELI` gives `ELI2At 2`, so every `c < 1/(16π)`.

`1/(4π)` is the limit of the `1 − cos` weight (its `cos`-coefficient is `1/2`); the sharp `1/(2π)` (MV (15.25))
needs the Fejér weights of rung R2/R3.
-/

open MeasureTheory Set Filter Topology
open scoped Real

noncomputable section

namespace LeanClassics.SharpLittlewood

open LeanClassics.PiLiOmegaPM (Li)
open LeanClassics.LittlewoodBigO (lll)
open LeanClassics.LittlewoodELI LeanClassics.LittlewoodELI2

/-- **`ELI₂` at a fixed exponent `A`.** -/
def ELI2At (A : ℕ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ᶠ T in atTop, ∀ G : Finset ℝ, (∀ g ∈ G, IsOrd T g) →
    ∀ ℓ : G → ℤ, ℓ ≠ 0 → (∃ k, |ℓ k| ≤ 2 ∧ ∀ i, i ≠ k → |ℓ i| ≤ 1) →
      C * Real.exp (-(T ^ A)) ≤ |∑ i, (ℓ i : ℝ) * (i : ℝ)|

lemma eli2_iff : ELI2 ↔ ∃ A, ELI2At A := Iff.rfl

/-- Lamzouri's `ELI` gives `ELI2At 2` (`LittlewoodELI.eli2_of_eli` uses `A = 2`). -/
lemma eli2At_two_of_eli (h : ELI) : ELI2At 2 := by
  obtain ⟨C, hC, hE⟩ := h 1 one_pos
  refine ⟨C, hC, Eventually.frequently ?_⟩
  filter_upwards [eventually_ge_atTop (2 : ℝ), eventually_two_le_Ncount] with T hT hN
  intro G hG ℓ hℓ hprof
  have hpow : T ^ ((1 : ℝ) + 1) = T ^ (2 : ℕ) := by
    rw [show (1 : ℝ) + 1 = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have := hE T hT G (fun g hg => ⟨(hG g hg).1, (hG g hg).2.1.le, (hG g hg).2.2⟩) ℓ hℓ fun i => by
    obtain ⟨k, hk, hi⟩ := hprof
    have : |ℓ i| ≤ 2 := by
      by_cases hik : i = k
      · rw [hik]; exact hk
      · exact (hi i hik).trans (by norm_num)
    have : (|ℓ i| : ℝ) ≤ 2 := by exact_mod_cast this
    linarith
  rwa [hpow] at this

/-- `a < b` ⇒ `M + a (u + p)² < b (u + q)²` for all large `u`. -/
lemma eventually_quad_lt {a b : ℝ} (hab : a < b) (p q M : ℝ) :
    ∀ᶠ u : ℝ in atTop, M + a * (u + p) ^ 2 < b * (u + q) ^ 2 := by
  have h1 : Tendsto (fun u : ℝ => (b - a) * u + (2 * b * q - 2 * a * p)) atTop atTop :=
    tendsto_atTop_add_const_right _ _ (tendsto_id.const_mul_atTop (by linarith))
  have h2 : Tendsto (fun u : ℝ => u * ((b - a) * u + (2 * b * q - 2 * a * p)) +
      (b * q ^ 2 - a * p ^ 2 - M)) atTop atTop :=
    tendsto_atTop_add_const_right _ _ (tendsto_id.atTop_mul_atTop₀ h1)
  filter_upwards [h2.eventually_gt_atTop 0] with u hu
  nlinarith

/-- The growth condition of `SharpCore.false_of_rate_sharp` for `κsq a 1`, once
`2(1 + η)³ a max(A,2)² < 2(1 − 4η)/(4π)`. -/
lemma small_sharp {a η : ℝ} (A : ℕ) (hη : 0 < η)
    (hsm : 2 * (1 + η) ^ 3 * a * ((max A 2 : ℕ) : ℝ) ^ 2 < 2 * (1 - 4 * η) / (4 * π)) (M c : ℝ) (hc : 0 < c) :
    ∀ᶠ T : ℝ in atTop, M + 2 * (1 + η) ^ 3 * κsq a 1 (Real.exp (Real.exp (c * T ^ (max A 2)))) <
      2 * (1 - 4 * η) * (Real.log (η * T) - Real.log (2 * π)) ^ 2 / (4 * π) := by
  set Ab : ℝ := ((max A 2 : ℕ) : ℝ) with hAb
  have hAb2 : (2 : ℝ) ≤ Ab := by rw [hAb]; exact_mod_cast le_max_right A 2
  have hq := Real.tendsto_log_atTop.eventually (eventually_quad_lt hsm (Real.log c / Ab)
    (Real.log η - Real.log (2 * π)) (M + 2 * (1 + η) ^ 3))
  have hgrow : Tendsto (fun T : ℝ => c * T ^ (max A 2)) atTop atTop :=
    (tendsto_pow_atTop (by have := le_max_right A 2; omega)).const_mul_atTop hc
  filter_upwards [hq, eventually_gt_atTop (0 : ℝ), hgrow.eventually_ge_atTop 2] with T hT hT0 hT2
  have hcT : 0 < c * T ^ (max A 2) := by positivity
  have hu : (100 : ℝ) ≤ Real.exp (Real.exp (c * T ^ (max A 2))) := by
    have h3 : Real.exp 2 ≤ Real.exp (c * T ^ (max A 2)) := Real.exp_le_exp.mpr hT2
    have h4 : (7 : ℝ) ≤ Real.exp 2 := by
      have := Real.exp_one_gt_d9
      have e : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      nlinarith
    have h5 : Real.exp 7 ≤ Real.exp (Real.exp (c * T ^ (max A 2))) := Real.exp_le_exp.mpr (by linarith)
    have h6 : (100 : ℝ) ≤ Real.exp 7 := by
      have h1 := Real.exp_one_gt_d9
      have e : Real.exp 7 = (Real.exp 1) ^ 7 := by rw [← Real.exp_nat_mul]; norm_num
      have : (2.7 : ℝ) ^ 7 ≤ (Real.exp 1) ^ 7 := by gcongr; linarith
      nlinarith
    linarith
  rw [κsq_eq hu]
  have hl : lll (Real.exp (Real.exp (c * T ^ (max A 2)))) = Ab * (Real.log T + Real.log c / Ab) := by
    unfold lll
    rw [Real.log_exp, Real.log_exp, Real.log_mul hc.ne' (by positivity), Real.log_pow, hAb]
    field_simp; ring
  rw [hl, Real.log_mul hη.ne' hT0.ne']
  have e1 : 2 * (1 + η) ^ 3 * (a * (Ab * (Real.log T + Real.log c / Ab)) ^ 2 + 1) =
      2 * (1 + η) ^ 3 + 2 * (1 + η) ^ 3 * a * Ab ^ 2 * (Real.log T + Real.log c / Ab) ^ 2 := by ring
  have e2 : 2 * (1 - 4 * η) * (Real.log η + Real.log T - Real.log (2 * π)) ^ 2 / (4 * π) =
      2 * (1 - 4 * η) / (4 * π) * (Real.log T + (Real.log η - Real.log (2 * π))) ^ 2 := by ring
  rw [e1, e2]
  linarith

/-- **Under RH and `ELI2At A`, `θ(t) > t + c (lll t)² √t` for arbitrarily large `t`, for every
`0 ≤ c < 1/(4π max(A,2)²)`.** -/
theorem theta_gt_rate_sq_sharp_of_RH (hRH : RiemannHypothesis) {A : ℕ} (hE : ELI2At A) {c : ℝ}
    (hc0 : 0 ≤ c) (hc : c < 1 / (4 * π * ((max A 2 : ℕ) : ℝ) ^ 2)) :
    ∃ᶠ t : ℝ in atTop, t + c * lll t ^ 2 * √t < Chebyshev.theta t := by
  obtain ⟨CE, hCE, hfreq⟩ := hE
  set Ab : ℝ := ((max A 2 : ℕ) : ℝ) with hAb
  have hAb0 : 0 < Ab := by rw [hAb]; have := le_max_right A 2; positivity
  set s := 4 * π * c * Ab ^ 2 with hs
  have hs1 : s < 1 := by
    rw [lt_div_iff₀ (by positivity)] at hc; rw [hs]; linarith
  have hs0 : 0 ≤ s := by positivity
  set η := (1 - s) / 20 with hηdef
  have hη : 0 < η := by rw [hηdef]; linarith
  have hη4 : η ≤ 1 / 4 := by rw [hηdef]; linarith
  by_contra hcon
  rw [Filter.not_frequently] at hcon
  have hθ : ∀ᶠ t : ℝ in atTop, Chebyshev.theta t - t ≤ κsq c 0 t * √t := by
    filter_upwards [hcon, eventually_ge_atTop (100 : ℝ)] with t h ht
    rw [κsq_eq ht, add_zero]
    linarith [not_lt.mp h]
  have hπ := SharpTransfer.theta_le_rate_transfer_sharp (κsq_nonneg hc0 le_rfl) (κsq_mono hc0) hη hθ
  -- `(1 + η)⁴ s ≤ s + 6η < 1 − 4η`
  have hsm : 2 * (1 + η) ^ 3 * ((1 + η) * c) * Ab ^ 2 < 2 * (1 - 4 * η) / (4 * π) := by
    have hp4 : (1 + η) ^ 4 ≤ 1 + 6 * η := by nlinarith [sq_nonneg η, pow_pos hη 3, pow_pos hη 4]
    have h1 : (1 + η) ^ 4 * s ≤ (1 + 6 * η) * s := mul_le_mul_of_nonneg_right hp4 hs0
    have h2 : (1 + 6 * η) * s < 1 - 4 * η := by rw [hηdef]; nlinarith
    have e : 2 * (1 + η) ^ 3 * ((1 + η) * c) * Ab ^ 2 = 2 * ((1 + η) ^ 4 * s) / (4 * π) := by
      rw [hs]; field_simp
    rw [e]
    exact div_lt_div_of_pos_right (by linarith) (by positivity)
  refine SharpCore.false_of_rate_sharp hRH hCE hfreq (κ := κsq ((1 + η) * c) 1)
    (κsq_nonneg (by positivity) zero_le_one) (κsq_mono (by positivity)) ?_ hη hη4
    (fun M c' hc' => small_sharp A hη hsm M c' hc')
  filter_upwards [hπ] with n h
  have e : κsq ((1 + η) * c) 1 n = (1 + η) * κsq c 0 n + 1 := by unfold κsq; ring
  rw [e]; exact h

/-- **Under `ELI2At A` alone, `ψ(t) > t + c (lll t)² √t` for arbitrarily large `t`, every
`0 ≤ c < 1/(4π max(A,2)²)`.** -/
theorem psi_gt_rate_sq_sharp {A : ℕ} (hE : ELI2At A) {c : ℝ} (hc0 : 0 ≤ c)
    (hc : c < 1 / (4 * π * ((max A 2 : ℕ) : ℝ) ^ 2)) :
    ∃ᶠ t : ℝ in atTop, t + c * lll t ^ 2 * √t < Chebyshev.psi t := by
  by_cases hRH : RiemannHypothesis
  · exact (theta_gt_rate_sq_sharp_of_RH hRH hE hc0 hc).mono fun t ht =>
      ht.trans_le (Chebyshev.theta_le_psi t)
  · obtain ⟨θ, hθ, hfr⟩ := psi_omega_plus_of_not_RH hRH
    have hN : ∃ᶠ n : ℕ in atTop, (n : ℝ) + c * lll n ^ 2 * √(n : ℝ) < Chebyshev.psi n := by
      refine ((hfr c).and_eventually (tendsto_natCast_atTop_atTop.eventually (rate_sq_le_rpow hθ))).mono ?_
      rintro n ⟨h1, h2⟩
      nlinarith [mul_le_mul_of_nonneg_left h2 hc0]
    exact tendsto_natCast_atTop_atTop.frequently hN

/-- **Under `ELI2At A` alone, the same for `θ`.** -/
theorem theta_gt_rate_sq_sharp {A : ℕ} (hE : ELI2At A) {c : ℝ} (hc0 : 0 ≤ c)
    (hc : c < 1 / (4 * π * ((max A 2 : ℕ) : ℝ) ^ 2)) :
    ∃ᶠ t : ℝ in atTop, t + c * lll t ^ 2 * √t < Chebyshev.theta t := by
  by_cases hRH : RiemannHypothesis
  · exact theta_gt_rate_sq_sharp_of_RH hRH hE hc0 hc
  · obtain ⟨θ, hθ, hfr⟩ := psi_omega_plus_of_not_RH hRH
    obtain ⟨C, hC⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
    have hsq : ∀ᶠ t : ℝ in atTop, C * √t ≤ |C| * t ^ θ := by
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
      have h1 : √t ≤ t ^ θ := by
        rw [Real.sqrt_eq_rpow]; exact Real.rpow_le_rpow_of_exponent_le ht hθ.le
      nlinarith [le_abs_self C, abs_nonneg C, Real.sqrt_nonneg t]
    have hN : ∃ᶠ n : ℕ in atTop, (n : ℝ) + c * lll n ^ 2 * √(n : ℝ) < Chebyshev.theta n := by
      refine ((hfr (|C| + c)).and_eventually ((tendsto_natCast_atTop_atTop.eventually (rate_sq_le_rpow hθ)).and
        (tendsto_natCast_atTop_atTop.eventually hsq))).mono ?_
      rintro n ⟨h1, h2, h3⟩
      have h4 := hC n
      nlinarith [mul_le_mul_of_nonneg_left h2 hc0]
    exact tendsto_natCast_atTop_atTop.frequently hN

/-- **Lamzouri's `ELI` ⇒ every `0 ≤ c < 1/(16π)`.** -/
theorem psi_gt_rate_sq_sharp_of_ELI (hE : ELI) {c : ℝ} (hc0 : 0 ≤ c) (hc : c < 1 / (16 * π)) :
    ∃ᶠ t : ℝ in atTop, t + c * lll t ^ 2 * √t < Chebyshev.psi t := by
  refine psi_gt_rate_sq_sharp (eli2At_two_of_eli hE) hc0 ?_
  have e : (4 * π * ((max 2 2 : ℕ) : ℝ) ^ 2) = 16 * π := by norm_num; ring
  rwa [e]

end LeanClassics.SharpLittlewood
