import LaguerrePolya

/-!
PLANTED CONTROL: each theorem below reuses a real proof on a wrong statement and MUST fail to
elaborate. `controls/statement_plant.sh` checks that `lean` reports at least one error inside each
planted theorem (compared as a set of theorem names) and none outside them.
-/

open Polynomial Complex Filter LaguerrePolya DeBruijnNewman

namespace StatementPlant

/-- Real zeros persist BACKWARD in time (the down-set claim). -/
theorem downSet {t₀ t : ℝ} (h₀ : t₀ ∈ deBruijnNewmanSet) (h : t ≤ t₀) : t ∈ deBruijnNewmanSet :=
  mem_deBruijnNewmanSet_of_le h₀ h

/-- Every `t ≥ t₀` in the set, with no hypothesis on `t₀`. -/
theorem noHypothesis {t₀ t : ℝ} (h : t₀ ≤ t) : t ∈ deBruijnNewmanSet :=
  mem_deBruijnNewmanSet_of_le (t₀ := t₀) (by assumption) h

/-- `1 − aD²` with `a ≤ 0`, i.e. `1 + |a| D²`. -/
theorem negativeA {p : ℝ[X]} (hp : RealRooted p) {a : ℝ} (ha : a ≤ 0) :
    RealRooted (p - C a * derivative (derivative p)) :=
  hp.sub_C_mul_derivative_derivative ha

/-- `p + a p''` for `a ≥ 0` (sign flipped). -/
theorem plusSign {p : ℝ[X]} (hp : RealRooted p) {a : ℝ} (ha : 0 ≤ a) :
    RealRooted (p + C a * derivative (derivative p)) :=
  hp.sub_C_mul_derivative_derivative ha

/-- Zeros of a member of the class are real, without `f ≢ 0`. -/
theorem noNonzero {f : ℂ → ℂ} (hf : IsLaguerrePolya f) {w₀ : ℂ} (hw₀ : f w₀ = 0) : w₀.im = 0 :=
  hf.im_eq_zero (by assumption) hw₀

/-- The product step at order exactly 2 (`ρ ≤ 1` instead of `ρ < 1`). -/
theorem orderTwo {f : ℂ → ℂ} (hf : Differentiable ℂ f) (he : ∀ z, f (-z) = f z)
    {K ρ : ℝ} (hK : 0 < K) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (hb : ∀ z, ‖f z‖ ≤ Real.exp (K * (1 + ‖z‖ ^ 2) ^ ρ))
    (h0 : f 0 ≠ 0) (h0im : (f 0).im = 0) (hreal : ∀ z, f z = 0 → z.im = 0) :
    IsLaguerrePolya f :=
  isLaguerrePolya_of_even hf he hK hρ0 hρ1 hb h0 h0im hreal

/-- The monotonicity reversed. -/
theorem monoReversed {p : ℝ[X]} (hp : RealRooted p) (x y y' : ℝ) (hy : |y'| ≤ |y|) :
    ‖aeval ((x : ℂ) + y * I) p‖ ≤ ‖aeval ((x : ℂ) + y' * I) p‖ :=
  hp.norm_aeval_mono x y y' hy

/-- The limit is `H_{t−s}` (forward heat flow). -/
theorem wrongLimit (t s : ℝ) (hs : 0 ≤ s) (z : ℂ) :
    Tendsto (fun n : ℕ => Hq t ((1 + C (s / n) * X) ^ n) z) atTop (nhds (H (t - s) z)) :=
  tendsto_Hq t s hs z

/-- `Hq t q + a ∂² Hq t q = Hq t ((1 + aX) q)` (sign flipped). -/
theorem wrongStep (t : ℝ) (q : ℝ[X]) (a : ℝ) (z : ℂ) :
    Hq t q z + a * deriv (deriv (Hq t q)) z = Hq t ((1 + C a * X) * q) z :=
  Hq_step t q a z

/-- `H_t` of order `≤ 1` (exponent 1/2 in place of 3/4). -/
theorem wrongGrowth (t : ℝ) :
    ∃ K > 0, ∀ z : ℂ, ‖H t z‖ ≤ Real.exp (K * (1 + ‖z‖ ^ 2) ^ (1 / 2 : ℝ)) :=
  norm_H_le t

/-- `Λ ≤ t ⇒ t ∈ set` (needs closedness, not proved here). -/
theorem atConstant {t : ℝ} (h : deBruijnNewmanConstant ≤ t) : t ∈ deBruijnNewmanSet :=
  mem_deBruijnNewmanSet_of_constant_lt h

/-- `H_t(0) = 0`. -/
theorem hZeroZero (t : ℝ) : H t 0 = 0 :=
  H_zero_ne t

end StatementPlant
