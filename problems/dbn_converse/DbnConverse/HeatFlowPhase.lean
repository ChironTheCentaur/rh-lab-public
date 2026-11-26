import DbnConverse.HeatFlowShift

/-!
# Heat-flow rung D4d-6b-2: exponent and phase on `Im = T'` (HB main.tex:396-422)

R. Hakimoglu-Brown, arXiv:2610.12803 (not refereed; main.tex sha256 143b57ba…), main.tex:396-422. After the shift of
D4d-6b-1 (`Shift.Rt_shift_Tp`) the integrand is `e^{−i√t vπ/4} R₀_N(U + iT')`, `U = σ + √t v`. HB write
`α(iT') = log a + iπ/4 + e₀` with `|e₀| ≤ 3/(2T')`, Taylor-expand `log M₀` about `iT'` and bound the error `E(U)` in
the complex exponent by `(U² + 6|U| + 2/3)/(4A) ≤ (U² + 1)/A`, `A = T − 3`; inserting (RS-source) then "cancels
`a^{−U}` and the phase depending on `V`, and gives exactly"

    `R_{t,N}(σ+iT) / (ω_N e^{iπσ/4} e^{tπ²/64} M₀(iT')) = E[e^{E(U)} · I_N(U+iT')/(ω_N a^{−U})]`.

The bracket `I_N(U+iT')/(ω_N a^{−U})` is exactly the quantity `AriasRS` expands as `∑_{k≤K} C_k/a^k + RS_K`.

PROVED here (no hypotheses):

* `e0_eq`, `norm_e0_le` — `α(iT') = log a + iπ/4 + e₀`, `e₀ = 1/(2iT') + 1/(iT' − 1)`, `‖e₀‖ ≤ 3/(2T')`.
* `Mcal_line` — `𝓜(U + iT') = M₀(iT') exp(α(iT')U + Φ(U) + θ((iT'+U)/2))` (from `Summand.r0_line` at `n = 1`).
* `R0_line` — `R₀_N(U + iT') = ω_N M₀(iT') e^{iπU/4} e^{E(U)} Q_N(U)`, `Q_N(U) = I_N(U+iT')/(ω_N a^{−U})`,
  `E(U) = e₀U + Φ(U) + θ`: `a^{−U}` cancels exactly.
* `norm_Eexp_le` — `‖E(U)‖ ≤ 3|U|/(2T') + (1/(2T') + 6/(2T')²)U²/2 + 1/(6T') + 2/(3(2T')²)` for every real `U`.
* `norm_Eexp_le_A` — **HB's bound** `‖E(U)‖ ≤ (U² + 1)/A`, `A = x/2 − 3`, for `T' ≥ x/2`, `x ≥ 100`.
* `Rt_ratio` — **HB's "gives exactly" display**: for `t > 0`, `x ≥ 4`, every `N`, `σ`,
  `R_{t,N}(σ + iT) = ω_N e^{iπσ/4} e^{tπ²/64} M₀(iT') · π^{−1/2} ∫ e^{−v²} e^{E(U)} Q_N(U) dv`, `U = σ + √t v`
  (the `V`-phase `e^{−i√t vπ/4}` of the shift cancels against `e^{iπU/4}`, leaving `e^{iπσ/4}`).
-/

open Complex MeasureTheory Set Filter Topology
open scoped Real

noncomputable section

namespace DbnConverse.HeatFlow.Phase

open DbnConverse.HeatFlow.Approx DbnConverse.HeatFlow.Normalizer DbnConverse.HeatFlow.Summand
  DbnConverse.HeatFlow

/-- `a = √(T'/2π)` as a function of `T'` (`aT t x = aOf (Tp t x)`). -/
def aOf (T' : ℝ) : ℝ := Real.sqrt (T' / (2 * π))

lemma aT_eq (t x : ℝ) : aT t x = aOf (Tp t x) := rfl

/-- HB's `e₀ = α(iT') − log a − iπ/4`. -/
def e0 (T' : ℝ) : ℂ := α ((T' : ℂ) * I) - (Real.log (aOf T') : ℂ) - π / 4 * I

/-- HB's exponent error `E(U) = e₀U + Φ(U) + θ((iT'+U)/2)`. -/
def Eexp (T' U : ℝ) : ℂ := e0 T' * U + (Φ ((T' : ℂ) * I) U + Stirling.theta (((T' : ℂ) * I + U) / 2))

/-- The bracket `Q_N(U) = I_N(U + iT') / (ω_N a^{−U})` that `AriasRS` expands. -/
def Qr (N : ℕ) (T' U : ℝ) : ℂ := IN N ((U : ℂ) + T' * I) / (ωN N T' * ((aOf T' ^ (-U) : ℝ) : ℂ))

lemma half_log_iT {T' : ℝ} (hT : 0 < T') :
    1 / 2 * log ((T' : ℂ) * I / (2 * Real.pi)) = (Real.log (aOf T') : ℂ) + π / 4 * I := by
  have e : (T' : ℂ) * I / (2 * Real.pi) = ((T' / (2 * π) : ℝ) : ℂ) * I := by push_cast; ring
  rw [e, log_ofReal_mul (by positivity) I_ne_zero, log_I, aOf, Real.log_sqrt (by positivity)]
  push_cast; ring

/-- `α(iT') = log a + iπ/4 + e₀` with `e₀ = 1/(2iT') + 1/(iT' − 1)`. -/
lemma e0_eq {T' : ℝ} (hT : 0 < T') : e0 T' = 1 / (2 * ((T' : ℂ) * I)) + 1 / ((T' : ℂ) * I - 1) := by
  unfold e0 α; rw [half_log_iT hT]; ring

/-- `‖e₀‖ ≤ 3/(2T')`. -/
lemma norm_e0_le {T' : ℝ} (hT : 0 < T') : ‖e0 T'‖ ≤ 3 / (2 * T') := by
  rw [e0_eq hT]
  have h1 : ‖1 / (2 * ((T' : ℂ) * I))‖ = 1 / (2 * T') := by
    rw [norm_div, norm_one, norm_mul, norm_mul, Complex.norm_two, norm_I, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hT, mul_one]
  have h2 : ‖1 / ((T' : ℂ) * I - 1)‖ ≤ 1 / T' := by
    rw [norm_div, norm_one]
    have : T' ≤ ‖(T' : ℂ) * I - 1‖ := by
      have := abs_im_le_norm ((T' : ℂ) * I - 1)
      simp only [sub_im, mul_im, ofReal_re, I_im, ofReal_im, I_re, mul_zero, add_zero, one_im, sub_zero,
        mul_one] at this
      rwa [abs_of_pos hT] at this
    exact one_div_le_one_div_of_le hT this
  calc _ ≤ ‖1 / (2 * ((T' : ℂ) * I))‖ + ‖1 / ((T' : ℂ) * I - 1)‖ := norm_add_le _ _
    _ ≤ 1 / (2 * T') + 1 / T' := by rw [h1]; linarith
    _ = 3 / (2 * T') := by field_simp; ring

lemma im_iT_ne {T' : ℝ} (hT : 0 < T') : ((T' : ℂ) * I).im ≠ 0 := by simp [hT.ne']

/-- `𝓜(iT' + U) = M₀(iT') exp(α(iT')U + Φ(U) + θ((iT'+U)/2))` (`Summand.r0_line` at `n = 1`). -/
lemma Mcal_line {T' : ℝ} (hT : 0 < T') (U : ℝ) :
    Mcal ((T' : ℂ) * I + U) = M0 ((T' : ℂ) * I) *
      cexp (α ((T' : ℂ) * I) * U + (Φ ((T' : ℂ) * I) U + Stirling.theta (((T' : ℂ) * I + U) / 2))) := by
  have := r0_line (im_iT_ne hT) (le_refl 1) U
  simpa [r0] using this

lemma aOf_pos {T' : ℝ} (hT : 0 < T') : 0 < aOf T' := Real.sqrt_pos.2 (by positivity)

lemma ωN_ne (N : ℕ) (T' : ℝ) : ωN N T' ≠ 0 := by
  unfold ωN
  exact mul_ne_zero (zpow_ne_zero _ (by norm_num)) (Complex.exp_ne_zero _)

lemma arpow_eq {T' : ℝ} (hT : 0 < T') (U : ℝ) :
    ((aOf T' ^ (-U) : ℝ) : ℂ) = cexp (-(U : ℂ) * (Real.log (aOf T') : ℂ)) := by
  rw [Real.rpow_def_of_pos (aOf_pos hT), ofReal_exp]; push_cast; ring_nf

/-- **`a^{−U}` cancels exactly**: `R₀_N(U + iT') = ω_N M₀(iT') e^{iπU/4} e^{E(U)} Q_N(U)`. -/
theorem R0_line {T' : ℝ} (hT : 0 < T') (N : ℕ) (U : ℝ) :
    R0 N ((U : ℂ) + T' * I) =
      ωN N T' * M0 ((T' : ℂ) * I) * cexp ((π * U / 4 : ℝ) * I) * cexp (Eexp T' U) * Qr N T' U := by
  have hω := ωN_ne N T'
  have ha : ((aOf T' ^ (-U) : ℝ) : ℂ) ≠ 0 := by
    rw [arpow_eq hT]; exact Complex.exp_ne_zero _
  have hIN : IN N ((U : ℂ) + T' * I) = Qr N T' U * (ωN N T' * ((aOf T' ^ (-U) : ℝ) : ℂ)) := by
    unfold Qr; field_simp
  have hIN' : IN N ((T' : ℂ) * I + U) = Qr N T' U * (ωN N T' * ((aOf T' ^ (-U) : ℝ) : ℂ)) := by
    rw [← hIN, add_comm]
  unfold R0
  rw [show (U : ℂ) + T' * I = (T' : ℂ) * I + U by ring, Mcal_line hT U, hIN', arpow_eq hT]
  have key : cexp (α ((T' : ℂ) * I) * U + (Φ ((T' : ℂ) * I) U + Stirling.theta (((T' : ℂ) * I + U) / 2))) *
      cexp (-(U : ℂ) * (Real.log (aOf T') : ℂ)) = cexp ((π * U / 4 : ℝ) * I) * cexp (Eexp T' U) := by
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    unfold Eexp e0
    push_cast
    ring
  calc M0 ((T' : ℂ) * I) * cexp (α ((T' : ℂ) * I) * U + (Φ ((T' : ℂ) * I) U +
          Stirling.theta (((T' : ℂ) * I + U) / 2))) * (Qr N T' U * (ωN N T' * cexp (-(U : ℂ) *
          (Real.log (aOf T') : ℂ))))
      = ωN N T' * M0 ((T' : ℂ) * I) * (cexp (α ((T' : ℂ) * I) * U + (Φ ((T' : ℂ) * I) U +
          Stirling.theta (((T' : ℂ) * I + U) / 2))) * cexp (-(U : ℂ) * (Real.log (aOf T') : ℂ))) *
          Qr N T' U := by ring
    _ = _ := by rw [key]; ring

/-- The exponent error on the line `Im = T'`, every real `U`. -/
lemma norm_Eexp_le {T' : ℝ} (hT : 0 < T') (U : ℝ) :
    ‖Eexp T' U‖ ≤ 3 / (2 * T') * |U| + ((1 / (2 * T') + 6 / (2 * T') ^ 2) * U ^ 2 / 2 +
      (1 / (3 * (2 * T')) + 2 / (3 * (2 * T') ^ 2))) := by
  have h1 : ‖e0 T' * U‖ ≤ 3 / (2 * T') * |U| := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (norm_e0_le hT) (abs_nonneg _)
  have h2 := norm_err_line (s0 := (T' : ℂ) * I) (x := 2 * T') (by positivity) (by simp) U
  exact (norm_add_le _ _).trans (add_le_add h1 h2)

/-- **HB's exponent bound** `‖E(U)‖ ≤ (U² + 1)/A`, `A = T − 3 = x/2 − 3`, whenever `T' ≥ x/2` and `x ≥ 100`. -/
theorem norm_Eexp_le_A {T' x : ℝ} (hx : 100 ≤ x) (hTx : x / 2 ≤ T') (U : ℝ) :
    ‖Eexp T' U‖ ≤ (U ^ 2 + 1) / (x / 2 - 3) := by
  have hT : 0 < T' := by linarith
  refine (norm_Eexp_le hT U).trans ?_
  set y := 2 * T' with hy
  have hyx : x ≤ y := by linarith
  have hy0 : 0 < y := by linarith
  have hy100 : 100 ≤ y := by linarith
  have hU : 3 * |U| ≤ 1.45 * U ^ 2 + 1.5518 := by
    have := sq_nonneg (1.45 * |U| - 1.5)
    have hsq : |U| ^ 2 = U ^ 2 := sq_abs U
    nlinarith [abs_nonneg U]
  -- everything times y
  have e6 : 6 / y ^ 2 ≤ 0.06 / y := by
    rw [div_le_div_iff₀ (by positivity) hy0]; nlinarith
  have e2 : 2 / (3 * y ^ 2) ≤ 0.007 / y := by
    rw [div_le_div_iff₀ (by positivity) hy0]; nlinarith
  have step : 3 / y * |U| + ((1 / y + 6 / y ^ 2) * U ^ 2 / 2 + (1 / (3 * y) + 2 / (3 * y ^ 2)))
      ≤ 2 * (U ^ 2 + 1) / y := by
    have hU2 : 0 ≤ U ^ 2 := sq_nonneg U
    have a1 : 3 / y * |U| = (3 * |U|) / y := by ring
    have a2 : (1 / y + 6 / y ^ 2) * U ^ 2 / 2 ≤ (1 / y + 0.06 / y) * U ^ 2 / 2 := by
      have := mul_le_mul_of_nonneg_right (add_le_add_left e6 (1 / y)) hU2
      linarith
    have a3 : (1 / y + 0.06 / y) * U ^ 2 / 2 = 0.53 * U ^ 2 / y := by ring
    have a4 : 1 / (3 * y) = (1 / 3) / y := by ring
    have a5 : 3 * |U| / y ≤ (1.45 * U ^ 2 + 1.5518) / y := div_le_div_of_nonneg_right hU hy0.le
    have a6 : (1.45 * U ^ 2 + 1.5518) / y + 0.53 * U ^ 2 / y + (1 / 3) / y + 0.007 / y
        = (1.98 * U ^ 2 + (1.5518 + 1 / 3 + 0.007)) / y := by ring
    have a7 : (1.98 * U ^ 2 + (1.5518 + 1 / 3 + 0.007)) / y ≤ 2 * (U ^ 2 + 1) / y :=
      div_le_div_of_nonneg_right (by nlinarith) hy0.le
    have hT2 : 3 / (2 * T') = 3 / y := by rw [hy]
    linarith
  have hfin : 2 * (U ^ 2 + 1) / y ≤ (U ^ 2 + 1) / (x / 2 - 3) := by
    rw [div_le_div_iff₀ hy0 (by linarith)]
    have : 0 ≤ U ^ 2 + 1 := by positivity
    nlinarith
  have hT2 : 3 / (2 * T') = 3 / y := by rw [hy]
  rw [hT2]
  exact step.trans hfin

/-- **HB's "gives exactly" display** (main.tex:411-422): with `T = x/2`, `T' = Tp t x`, `U = σ + √t v`,
`R_{t,N}(σ + iT) = ω_N e^{iπσ/4} e^{tπ²/64} M₀(iT') · π^{−1/2} ∫ e^{−v²} e^{E(U)} Q_N(U) dv`. -/
theorem Rt_ratio {t : ℝ} (ht : 0 < t) (N : ℕ) (σ : ℝ) {x : ℝ} (hx : 4 ≤ x) :
    Rt t N (σ + (x / 2 : ℝ) * I) = ωN N (Tp t x) * cexp ((π * σ / 4 : ℝ) * I) *
      (Real.exp (t * π ^ 2 / 64) : ℂ) * M0 ((Tp t x : ℂ) * I) * (((Real.sqrt π : ℝ) : ℂ)⁻¹ *
        ∫ v : ℝ, cexp (-(v : ℂ) ^ 2) * (cexp (Eexp (Tp t x) (σ + Real.sqrt t * v)) *
          Qr N (Tp t x) (σ + Real.sqrt t * v))) := by
  have hT : 0 < Tp t x := by unfold Tp; positivity
  rw [Shift.Rt_shift_Tp ht N σ hx]
  set K : ℂ := ωN N (Tp t x) * cexp ((π * σ / 4 : ℝ) * I) * M0 ((Tp t x : ℂ) * I) with hK
  have hpt : ∀ v : ℝ, cexp (-(v : ℂ) ^ 2) * cexp (-((Real.sqrt t * v * (π / 4) : ℝ) : ℂ) * I) *
      R0 N (((σ + Real.sqrt t * v : ℝ) : ℂ) + (Tp t x : ℂ) * I) =
      K * (cexp (-(v : ℂ) ^ 2) * (cexp (Eexp (Tp t x) (σ + Real.sqrt t * v)) *
        Qr N (Tp t x) (σ + Real.sqrt t * v))) := by
    intro v
    rw [R0_line hT N (σ + Real.sqrt t * v)]
    have ph : cexp (-((Real.sqrt t * v * (π / 4) : ℝ) : ℂ) * I) *
        cexp ((π * (σ + Real.sqrt t * v) / 4 : ℝ) * I) = cexp ((π * σ / 4 : ℝ) * I) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    calc _ = cexp (-(v : ℂ) ^ 2) * (cexp (-((Real.sqrt t * v * (π / 4) : ℝ) : ℂ) * I) *
          cexp ((π * (σ + Real.sqrt t * v) / 4 : ℝ) * I)) * ωN N (Tp t x) * M0 ((Tp t x : ℂ) * I) *
          (cexp (Eexp (Tp t x) (σ + Real.sqrt t * v)) * Qr N (Tp t x) (σ + Real.sqrt t * v)) := by ring
      _ = _ := by rw [ph, hK]; ring
  simp_rw [hpt]
  rw [integral_const_mul]
  ring

end DbnConverse.HeatFlow.Phase
