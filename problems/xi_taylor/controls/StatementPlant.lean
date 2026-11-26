import XiTaylor

/-!
PLANTED CONTROL: each theorem below reuses a real proof on a wrong statement and MUST fail to
elaborate. `controls/statement_plant.sh` checks that `lean` reports at least one error inside each
planted theorem (compared as a set of theorem names) and none outside them.
-/

open Complex XiTaylor DeBruijnNewman
open scoped Nat

namespace StatementPlant

/-- `γ(n)` negative. -/
theorem gammaNeg (n : ℕ) : JensenPolya.xiGamma n < 0 := xiGamma_pos n

/-- The moment formula with `32` in place of `64`. -/
theorem constant32 (n : ℕ) :
    JensenPolya.xiGamma n = 32 * 4 ^ n * n ! / (2 * n) ! * moment (2 * n) := xiGamma_eq_moment n

/-- The moment formula with `2ⁿ` in place of `4ⁿ`. -/
theorem power2 (n : ℕ) :
    JensenPolya.xiGamma n = 64 * 2 ^ n * n ! / (2 * n) ! * moment (2 * n) := xiGamma_eq_moment n

/-- The moment formula with the odd moment. -/
theorem oddMoment (n : ℕ) :
    JensenPolya.xiGamma n = 64 * 4 ^ n * n ! / (2 * n) ! * moment (2 * n + 1) := xiGamma_eq_moment n

/-- A negative moment of `Φ`. -/
theorem momentNeg (k : ℕ) : moment k < 0 := moment_pos k

/-- `H_0^{(2n)} = I_{2n}` with the sign `(−1)ⁿ` dropped. -/
theorem noSign (n : ℕ) : iteratedDeriv (2 * n) (H 0) = fun z => cosFam (2 * n) z :=
  iteratedDeriv_H_zero n

/-- `8 ξ(1/2 + w) = 8 H_0(−2iw)` (wrong constant). -/
theorem xiShift8 (w : ℂ) : JensenPolya.xiShift w = 8 * H 0 (-2 * I * w) := xiShift_eq_H w

/-- An odd derivative of `ξShift` at 0 equal to a positive moment (it is 0). -/
theorem oddDeriv (n : ℕ) :
    iteratedDeriv (2 * n + 1) JensenPolya.xiShift 0 = 64 * 4 ^ n * ((moment (2 * n + 1) : ℝ) : ℂ) :=
  iteratedDeriv_xiShift_eq n

/-- `ξ(1/2) < 0`. -/
theorem xiHalfNeg : (riemannXi (1 / 2)).re < 0 ∧ (riemannXi (1 / 2)).im = 0 := riemannXi_half_pos

/-- A Jensen polynomial of `γ` equal to zero. -/
theorem jensenZero (d n : ℕ) : JensenPolya.jensenPoly JensenPolya.xiGamma d n = 0 :=
  jensenPoly_xiGamma_ne_zero d n

end StatementPlant
