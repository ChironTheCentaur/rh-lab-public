import LeanClassics.PiSharp

/-!
# von Koch's criteria in their sharp form

* `riemannHypothesis_iff_psi_sharp`: RH ⇔ `ψ(x) = x + O(√x log² x)`;
* `riemannHypothesis_iff_theta_sharp`: RH ⇔ `θ(x) = x + O(√x log² x)`;
* `riemannHypothesis_iff_primeCounting_sharp`: RH ⇔ `π(x) = Li(x) + O(√x log x)`,
  `Li(x) = ∫₂ˣ dt/log t`.

The forward directions are `VonKochSharp` and `PiSharp`. Conversely `√x logᵏ x = O(x^{1/2+ε})` for
every `ε > 0` (`log x ≤ x^δ/δ` with `δ = ε/(k + 1)`), so each sharp bound gives the `ε`-form, and the
ψ, θ and π criteria (`VonKoch`, `PiCriterion`) give RH.
-/

open Filter Asymptotics

noncomputable section

namespace LeanClassics.SharpIff

/-- `√x logᵏ x = O(x^{1/2+ε})` for every `ε > 0`. -/
lemma sqrt_mul_log_pow_isBigO (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    (fun x : ℝ => Real.sqrt x * Real.log x ^ k) =O[atTop]
      fun x : ℝ => x ^ ((1 : ℝ) / 2 + ε) := by
  set δ : ℝ := ε / (k + 1) with hδ
  have hδ0 : 0 < δ := by positivity
  have hδk : δ * k ≤ ε := by
    rw [hδ, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  refine IsBigO.of_bound (1 / δ ^ k) ?_
  filter_upwards [eventually_ge_atTop 1] with x hx
  have hx0 : 0 < x := by linarith
  have hl0 : 0 ≤ Real.log x := Real.log_nonneg hx
  have hl : Real.log x ≤ x ^ δ / δ := Real.log_le_rpow_div hx0.le hδ0
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
  have hpow : Real.log x ^ k ≤ (x ^ δ / δ) ^ k := pow_le_pow_left₀ hl0 hl k
  have hxk : (x ^ δ / δ) ^ k = x ^ (δ * k) / δ ^ k := by
    rw [div_pow, ← Real.rpow_natCast, ← Real.rpow_mul hx0.le]
  have hxe : x ^ (δ * k) ≤ x ^ ε := Real.rpow_le_rpow_of_exponent_le hx hδk
  rw [Real.sqrt_eq_rpow]
  calc x ^ ((1 : ℝ) / 2) * Real.log x ^ k ≤ x ^ ((1 : ℝ) / 2) * (x ^ ε / δ ^ k) := by
        refine mul_le_mul_of_nonneg_left (hpow.trans ?_) (by positivity)
        rw [hxk]
        exact div_le_div_of_nonneg_right hxe (by positivity)
    _ = 1 / δ ^ k * x ^ ((1 : ℝ) / 2 + ε) := by
        rw [Real.rpow_add hx0]; ring

/-- **RH ⇔ `ψ(x) = x + O(√x log² x)`** (von Koch 1901). -/
theorem riemannHypothesis_iff_psi_sharp :
    RiemannHypothesis ↔ (fun x : ℝ => Chebyshev.psi x - x) =O[atTop]
      fun x : ℝ => Real.sqrt x * Real.log x ^ 2 :=
  ⟨VonKochSharp.psi_sub_isBigO_of_riemannHypothesis, fun h =>
    VonKoch.riemannHypothesis_iff_psi_bound.2 fun _ hε => h.trans (sqrt_mul_log_pow_isBigO 2 hε)⟩

/-- **RH ⇔ `θ(x) = x + O(√x log² x)`.** -/
theorem riemannHypothesis_iff_theta_sharp :
    RiemannHypothesis ↔ (fun x : ℝ => Chebyshev.theta x - x) =O[atTop]
      fun x : ℝ => Real.sqrt x * Real.log x ^ 2 := by
  refine ⟨fun hRH => ?_, fun h =>
    PiCriterion.riemannHypothesis_iff_theta_bound.2 fun _ hε =>
      h.trans (sqrt_mul_log_pow_isBigO 2 hε)⟩
  obtain ⟨C, -, hC⟩ := PiSharp.theta_sharp_global hRH
  refine IsBigO.of_bound C ?_
  filter_upwards [eventually_ge_atTop 2] with x hx
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
  exact hC x hx

/-- **RH ⇔ `π(x) = Li(x) + O(√x log x)`** (von Koch 1901), `Li(x) = ∫₂ˣ dt/log t`. -/
theorem riemannHypothesis_iff_primeCounting_sharp :
    RiemannHypothesis ↔
      (fun x : ℝ => (Nat.primeCounting ⌊x⌋₊ : ℝ) - ∫ t in (2 : ℝ)..x, 1 / Real.log t)
        =O[atTop] fun x : ℝ => Real.sqrt x * Real.log x := by
  refine ⟨PiSharp.primeCounting_sub_Li_isBigO_of_riemannHypothesis, fun h =>
    PiCriterion.riemannHypothesis_iff_primeCounting_bound.2 fun _ hε => ?_⟩
  refine h.trans ((sqrt_mul_log_pow_isBigO 1 hε).congr_left fun x => ?_)
  rw [pow_one]

end LeanClassics.SharpIff
