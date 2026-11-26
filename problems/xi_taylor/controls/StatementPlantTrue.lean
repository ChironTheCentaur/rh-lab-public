import XiTaylor

/-!
SELF-PLANT: the true forms of controls/StatementPlant.lean with the same proof terms; MUST compile.
-/

open Complex XiTaylor DeBruijnNewman
open scoped Nat

namespace StatementPlantTrue

/-- `γ(n)` negative. -/
theorem gammaNeg (n : ℕ) : 0 < JensenPolya.xiGamma n := xiGamma_pos n

/-- The moment formula with `32` in place of `64`. -/
theorem constant32 (n : ℕ) :
    JensenPolya.xiGamma n = 64 * 4 ^ n * n ! / (2 * n) ! * moment (2 * n) := xiGamma_eq_moment n

/-- The moment formula with `2ⁿ` in place of `4ⁿ`. -/
theorem power2 (n : ℕ) :
    JensenPolya.xiGamma n = 64 * 4 ^ n * n ! / (2 * n) ! * moment (2 * n) := xiGamma_eq_moment n

/-- The moment formula with the odd moment. -/
theorem oddMoment (n : ℕ) :
    JensenPolya.xiGamma n = 64 * 4 ^ n * n ! / (2 * n) ! * moment (2 * n) := xiGamma_eq_moment n

/-- A negative moment of `Φ`. -/
theorem momentNeg (k : ℕ) : 0 < moment k := moment_pos k

/-- `H_0^{(2n)} = I_{2n}` with the sign `(−1)ⁿ` dropped. -/
theorem noSign (n : ℕ) : iteratedDeriv (2 * n) (H 0) = fun z => (-1 : ℂ) ^ n * cosFam (2 * n) z :=
  iteratedDeriv_H_zero n

/-- `8 ξ(1/2 + w) = 8 H_0(−2iw)` (wrong constant). -/
theorem xiShift8 (w : ℂ) : JensenPolya.xiShift w = 64 * H 0 (-2 * I * w) := xiShift_eq_H w

/-- An odd derivative of `ξShift` at 0 equal to a positive moment (it is 0). -/
theorem oddDeriv (n : ℕ) :
    iteratedDeriv (2 * n) JensenPolya.xiShift 0 = 64 * 4 ^ n * ((moment (2 * n) : ℝ) : ℂ) :=
  iteratedDeriv_xiShift_eq n

/-- `ξ(1/2) < 0`. -/
theorem xiHalfNeg : 0 < (riemannXi (1 / 2)).re ∧ (riemannXi (1 / 2)).im = 0 := riemannXi_half_pos

/-- A Jensen polynomial of `γ` equal to zero. -/
theorem jensenZero (d n : ℕ) : JensenPolya.jensenPoly JensenPolya.xiGamma d n ≠ 0 :=
  jensenPoly_xiGamma_ne_zero d n

end StatementPlantTrue
