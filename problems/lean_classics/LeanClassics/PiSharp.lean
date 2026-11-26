import LeanClassics.VonKochSharp
import LeanClassics.PiCriterion
import LeanClassics.PrimeGaps

open Filter Asymptotics MeasureTheory Set

/-!
# Sharp prime counting under RH

* `theta_sharp_global`: under RH, `|θ(t) − t| ≤ C √t log² t` for every `t ≥ 2`.
* `primeCounting_sub_Li_isBigO_of_riemannHypothesis`: under RH, `π(x) = Li(x) + O(√x log x)`,
  with `Li(x) = ∫₂ˣ dt/log t` (von Koch 1901).
* `exists_prime_between_sharp_of_riemannHypothesis`: under RH, every large `x` has a prime in
  `(x, x + C √x log² x]` (one log weaker than Cramér's 1920 bound `√x log x`).

Proof. `θ` from `ψ` (`VonKochSharp.psi_sharp_explicit`) and `ψ − θ = O(√x)` (Mathlib). For `π`, the
identity `π − Li = (θ − x)/log x + ∫₂ˣ (θ(t) − t)/(t log² t) dt + 2/log 2` of `PiCriterion`; the
integrand is `O(t^(−1/2))`. For the gap, if `(x, y]` with `y = x + C√x log² x` has no prime then
`θ(y) = θ(x)`, so `y − x ≤ |θ(y) − y| + |θ(x) − x| ≤ 9C₀ √x log² x`, using `y ≤ 2x`.
-/

noncomputable section

namespace LeanClassics.PiSharp

lemma f_nonneg (t : ℝ) : 0 ≤ Real.sqrt t * Real.log t ^ 2 :=
  mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg _)

lemma f_mono {s t : ℝ} (hs : 1 ≤ s) (hst : s ≤ t) :
    Real.sqrt s * Real.log s ^ 2 ≤ Real.sqrt t * Real.log t ^ 2 := by
  have hl : 0 ≤ Real.log s := Real.log_nonneg hs
  have hl' : Real.log s ≤ Real.log t := Real.log_le_log (by linarith) hst
  exact mul_le_mul (Real.sqrt_le_sqrt hst) (pow_le_pow_left₀ hl hl' 2) (sq_nonneg _)
    (Real.sqrt_nonneg _)

lemma f_two_pos : 0 < Real.sqrt 2 * Real.log 2 ^ 2 := by
  have := Real.log_pos (show (1 : ℝ) < 2 by norm_num)
  positivity

/-- Under RH, `|θ(t) − t| ≤ C √t log² t` for all `t ≥ 2`. -/
theorem theta_sharp_global (hRH : RiemannHypothesis) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 2 ≤ t →
      |Chebyshev.theta t - t| ≤ C * (Real.sqrt t * Real.log t ^ 2) := by
  obtain ⟨Cψ, hψ⟩ := VonKochSharp.psi_sharp_explicit hRH
  obtain ⟨C₁, hC₁⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  set B := Chebyshev.theta 16 + 16 with hB
  set f2 := Real.sqrt 2 * Real.log 2 ^ 2 with hf2
  have hf2 : 0 < f2 := f_two_pos
  have hB0 : 0 ≤ B := by have := Chebyshev.theta_nonneg 16; linarith
  refine ⟨|Cψ| + |C₁| + B / f2, by positivity, fun t ht => ?_⟩
  have hft : 0 ≤ Real.sqrt t * Real.log t ^ 2 := f_nonneg t
  rcases le_or_gt 16 t with h16 | h16
  · have h1 := hψ t h16
    have h2 := hC₁ t
    have h3 := Chebyshev.theta_le_psi t
    have hlog : 1 ≤ Real.log t := by
      rw [Real.le_log_iff_exp_le (by linarith)]
      have := Real.exp_one_lt_d9; linarith
    have hsq : Real.sqrt t ≤ Real.sqrt t * Real.log t ^ 2 :=
      le_mul_of_one_le_right (Real.sqrt_nonneg _) (one_le_pow₀ hlog)
    have hC₁' : C₁ * Real.sqrt t ≤ |C₁| * (Real.sqrt t * Real.log t ^ 2) :=
      (mul_le_mul_of_nonneg_right (le_abs_self C₁) (Real.sqrt_nonneg _)).trans
        (mul_le_mul_of_nonneg_left hsq (abs_nonneg _))
    have hCψ : Cψ * (Real.sqrt t * Real.log t ^ 2) ≤ |Cψ| * (Real.sqrt t * Real.log t ^ 2) :=
      mul_le_mul_of_nonneg_right (le_abs_self _) hft
    have hBt : 0 ≤ B / f2 * (Real.sqrt t * Real.log t ^ 2) := by positivity
    rw [abs_le] at h1 ⊢
    constructor <;> nlinarith [abs_nonneg C₁]
  · have hθ := Chebyshev.theta_mono h16.le
    have hθ0 := Chebyshev.theta_nonneg t
    have hbound : |Chebyshev.theta t - t| ≤ B := by
      rw [abs_le]; constructor <;> linarith
    have hmono : f2 ≤ Real.sqrt t * Real.log t ^ 2 := f_mono (by norm_num) ht
    have : B ≤ B / f2 * (Real.sqrt t * Real.log t ^ 2) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hf2]
      exact mul_le_mul_of_nonneg_left hmono hB0
    have hrest : 0 ≤ (|Cψ| + |C₁|) * (Real.sqrt t * Real.log t ^ 2) := by positivity
    nlinarith

/-- Under RH, `|π(x) − Li(x)| ≤ K √x log x` for all `x ≥ 2`. -/
theorem primeCounting_sharp_explicit (hRH : RiemannHypothesis) :
    ∃ K : ℝ, ∀ x : ℝ, 2 ≤ x →
      |(Nat.primeCounting ⌊x⌋₊ : ℝ) - ∫ t in (2 : ℝ)..x, 1 / Real.log t|
        ≤ K * (Real.sqrt x * Real.log x) := by
  obtain ⟨C, hC0, hC⟩ := theta_sharp_global hRH
  set l2 := Real.log 2 with hl2
  have hl20 : 0 < l2 := Real.log_pos (by norm_num)
  refine ⟨C + 2 * C / l2 + 2 / l2 ^ 2, fun x hx => ?_⟩
  have hx0 : 0 < x := by linarith
  have hlx : l2 ≤ Real.log x := Real.log_le_log (by norm_num) hx
  have hlx0 : 0 < Real.log x := hl20.trans_le hlx
  have hsx : 1 ≤ Real.sqrt x := by rw [Real.one_le_sqrt]; linarith
  have hθi : IntervalIntegrable (fun t => Chebyshev.theta t / (t * Real.log t ^ 2)) volume 2 x :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hx).mpr
      (Chebyshev.integrableOn_theta_div_id_mul_log_sq x)
  have hi2 := Chebyshev.intervalIntegrable_one_div_log_sq (a := 2) (b := x) (by norm_num)
    (by linarith)
  have hid : (Nat.primeCounting ⌊x⌋₊ : ℝ) - ∫ t in (2 : ℝ)..x, 1 / Real.log t
      = (Chebyshev.theta x - x) / Real.log x
        + (∫ t in (2 : ℝ)..x, (Chebyshev.theta t / (t * Real.log t ^ 2) - 1 / Real.log t ^ 2))
        + 2 / l2 := by
    rw [Chebyshev.primeCounting_eq_theta_div_log_add_integral hx, PiCriterion.Li_eq hx,
      intervalIntegral.integral_sub hθi hi2, sub_div]
    ring
  rw [hid]
  refine (PiCriterion.abs_add3_le _ _ _).trans ?_
  have hA : |(Chebyshev.theta x - x) / Real.log x| ≤ C * (Real.sqrt x * Real.log x) := by
    rw [abs_div, abs_of_pos hlx0, div_le_iff₀ hlx0]
    calc |Chebyshev.theta x - x| ≤ C * (Real.sqrt x * Real.log x ^ 2) := hC x hx
      _ = C * (Real.sqrt x * Real.log x) * Real.log x := by ring
  have hB : |∫ t in (2 : ℝ)..x, (Chebyshev.theta t / (t * Real.log t ^ 2) - 1 / Real.log t ^ 2)|
      ≤ 2 * C * Real.sqrt x := by
    have := PiCriterion.integral_bound (C := C) (r := -1 / 2) (by norm_num) hC0 hx
      (hθi.sub hi2) (fun t ht => by
        have ht0 : 0 < t := by linarith [ht.1]
        have hlt0 : 0 < Real.log t := hl20.trans_le (Real.log_le_log (by norm_num) ht.1)
        have e : Chebyshev.theta t / (t * Real.log t ^ 2) - 1 / Real.log t ^ 2
            = (Chebyshev.theta t - t) / (t * Real.log t ^ 2) := by field_simp
        have e2 : t ^ (-1 / 2 : ℝ) = Real.sqrt t / t := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_sub_one ht0.ne']; norm_num
        rw [e, abs_div, abs_of_pos (show 0 < t * Real.log t ^ 2 by positivity), e2,
          div_le_iff₀ (by positivity)]
        calc |Chebyshev.theta t - t| ≤ C * (Real.sqrt t * Real.log t ^ 2) := hC t ht.1
          _ = C * (Real.sqrt t / t) * (t * Real.log t ^ 2) := by field_simp)
    have e3 : x ^ (-1 / 2 + 1 : ℝ) = Real.sqrt x := by
      rw [Real.sqrt_eq_rpow]; norm_num
    rw [e3] at this
    calc _ ≤ C / (-1 / 2 + 1) * Real.sqrt x := this
      _ = 2 * C * Real.sqrt x := by ring
  have hB' : 2 * C * Real.sqrt x ≤ 2 * C / l2 * (Real.sqrt x * Real.log x) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hl20]
    have : 0 ≤ 2 * C * Real.sqrt x := by positivity
    calc 2 * C * Real.sqrt x * l2 ≤ 2 * C * Real.sqrt x * Real.log x :=
          mul_le_mul_of_nonneg_left hlx this
      _ = 2 * C * (Real.sqrt x * Real.log x) := by ring
  have hC2 : |2 / l2| ≤ 2 / l2 ^ 2 * (Real.sqrt x * Real.log x) := by
    rw [abs_of_pos (by positivity)]
    have : l2 ≤ Real.sqrt x * Real.log x := by nlinarith
    calc 2 / l2 = 2 / l2 ^ 2 * l2 := by field_simp
      _ ≤ 2 / l2 ^ 2 * (Real.sqrt x * Real.log x) :=
          mul_le_mul_of_nonneg_left this (by positivity)
  have e : (C + 2 * C / l2 + 2 / l2 ^ 2) * (Real.sqrt x * Real.log x)
      = C * (Real.sqrt x * Real.log x) + 2 * C / l2 * (Real.sqrt x * Real.log x)
        + 2 / l2 ^ 2 * (Real.sqrt x * Real.log x) := by ring
  rw [e]; linarith

/-- **von Koch (1901): under RH, `π(x) = Li(x) + O(√x log x)`, `Li(x) = ∫₂ˣ dt/log t`.** -/
theorem primeCounting_sub_Li_isBigO_of_riemannHypothesis (hRH : RiemannHypothesis) :
    (fun x : ℝ => (Nat.primeCounting ⌊x⌋₊ : ℝ) - ∫ t in (2 : ℝ)..x, 1 / Real.log t)
      =O[atTop] fun x : ℝ => Real.sqrt x * Real.log x := by
  obtain ⟨K, hK⟩ := primeCounting_sharp_explicit hRH
  refine IsBigO.of_bound K ?_
  filter_upwards [eventually_ge_atTop 2] with x hx
  have : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
  exact hK x hx

/-- **Under RH there is `C` such that every large `x` has a prime in `(x, x + C √x log² x]`.**
(Cramér's 1920 theorem is stronger, with `√x log x`; this is the direct corollary of the θ bound.) -/
theorem exists_prime_between_sharp_of_riemannHypothesis (hRH : RiemannHypothesis) :
    ∃ C : ℝ, ∀ᶠ x : ℝ in atTop, ∃ p : ℕ, p.Prime ∧ x < p ∧
      (p : ℝ) ≤ x + C * (Real.sqrt x * Real.log x ^ 2) := by
  obtain ⟨C₀, hC₀0, hC₀⟩ := theta_sharp_global hRH
  set C := 9 * C₀ + 1 with hC
  have hCpos : 0 < C := by positivity
  refine ⟨C, ?_⟩
  -- C log² x ≤ √x for large x
  have hsmall : ∀ᶠ x : ℝ in atTop, C * Real.log x ^ 2 ≤ Real.sqrt x := by
    have h := (isLittleO_log_rpow_rpow_atTop 2 (by norm_num : (0 : ℝ) < 1 / 2)).bound
      (inv_pos.mpr hCpos)
    filter_upwards [h, eventually_ge_atTop 1] with x hx hx1
    have hl : 0 ≤ Real.log x := Real.log_nonneg hx1
    rw [Real.norm_eq_abs, Real.norm_eq_abs, Real.rpow_two, abs_of_nonneg (sq_nonneg _),
      abs_of_nonneg (Real.rpow_nonneg (by linarith) _), ← Real.sqrt_eq_rpow] at hx
    calc C * Real.log x ^ 2 ≤ C * (C⁻¹ * Real.sqrt x) := mul_le_mul_of_nonneg_left hx hCpos.le
      _ = Real.sqrt x := by field_simp
  filter_upwards [hsmall, eventually_ge_atTop 2] with x hsx hx
  have hx0 : 0 < x := by linarith
  have hl0 : 0 < Real.log x := Real.log_pos (by linarith)
  have hsx0 : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
  set f := Real.sqrt x * Real.log x ^ 2 with hf
  have hf0 : 0 < f := by positivity
  set y := x + C * f with hy
  have hxy : x ≤ y := by have : 0 < C * f := by positivity
                         linarith
  have hy2 : y ≤ 2 * x := by
    have : C * f ≤ x := by
      calc C * f = (C * Real.log x ^ 2) * Real.sqrt x := by rw [hf]; ring
        _ ≤ Real.sqrt x * Real.sqrt x := mul_le_mul_of_nonneg_right hsx hsx0.le
        _ = x := Real.mul_self_sqrt hx0.le
    linarith
  -- f(y) ≤ 8 f(x)
  have hfy : Real.sqrt y * Real.log y ^ 2 ≤ 8 * f := by
    have hs : Real.sqrt y ≤ 2 * Real.sqrt x := by
      calc Real.sqrt y ≤ Real.sqrt (2 * x) := Real.sqrt_le_sqrt hy2
        _ = Real.sqrt 2 * Real.sqrt x := Real.sqrt_mul (by norm_num) x
        _ ≤ 2 * Real.sqrt x := by
          refine mul_le_mul_of_nonneg_right ?_ hsx0.le
          rw [Real.sqrt_le_left (by norm_num)]; norm_num
    have hly0 : 0 ≤ Real.log y := Real.log_nonneg (by linarith)
    have hly : Real.log y ≤ 2 * Real.log x := by
      calc Real.log y ≤ Real.log (2 * x) := Real.log_le_log (by linarith) hy2
        _ = Real.log 2 + Real.log x := Real.log_mul (by norm_num) hx0.ne'
        _ ≤ Real.log x + Real.log x := by
          linarith [Real.log_le_log (by norm_num : (0 : ℝ) < 2) hx]
        _ = 2 * Real.log x := by ring
    have hly2 : Real.log y ^ 2 ≤ 4 * Real.log x ^ 2 := by
      calc Real.log y ^ 2 ≤ (2 * Real.log x) ^ 2 := pow_le_pow_left₀ hly0 hly 2
        _ = 4 * Real.log x ^ 2 := by ring
    calc Real.sqrt y * Real.log y ^ 2 ≤ (2 * Real.sqrt x) * (4 * Real.log x ^ 2) :=
          mul_le_mul hs hly2 (sq_nonneg _) (by positivity)
      _ = 8 * f := by rw [hf]; ring
  by_contra hno
  push Not at hno
  have hθ : Chebyshev.theta y = Chebyshev.theta x := by
    refine PrimeGaps.theta_eq_of_no_prime hxy fun p hp hpx => ?_
    have h1 : x < p := (Nat.floor_lt hx0.le).mp hpx
    exact (Nat.floor_lt (by linarith)).mpr (hno p hp h1)
  have bx := hC₀ x hx
  have byy := hC₀ y (by linarith)
  rw [hθ] at byy
  have h8 : C₀ * (Real.sqrt y * Real.log y ^ 2) ≤ C₀ * (8 * f) :=
    mul_le_mul_of_nonneg_left hfy hC₀0
  rw [abs_le] at bx byy
  have : C * f ≤ 9 * C₀ * f := by nlinarith
  nlinarith

end LeanClassics.PiSharp
