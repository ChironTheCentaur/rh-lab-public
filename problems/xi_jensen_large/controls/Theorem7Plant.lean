import XiJensenLarge

/-!
PLANTED CONTROL for the Theorem 7 route: each theorem below reuses a real proof on a wrong statement
(12 of them) and MUST fail to elaborate. `controls/theorem7_plant.sh` checks that `lean` reports at least one
error inside each planted theorem (compared as a set of theorem names) and none outside them.
-/

open Real MeasureTheory Polynomial Finset Filter Topology Asymptotics JensenPolya XiJensenLarge
  DeBruijnNewman

namespace Theorem7Plant

/-- The two kernel constants swapped. -/
theorem kernelSwap {u : ℝ} (hu : 0 ≤ u) : Cω * ω u ≤ Φ u := cω_mul_ω_le_Φ hu

/-- A faster geometric rate than the termwise bound gives. -/
theorem phiTermRate {u : ℝ} (hu : 0 ≤ u) (m : ℕ) :
    phiTerm m u ≤ 48 * exp 1 * π ^ 2 * exp (-6) ^ m * ω u := phiTerm_le hu m

/-- The saddle equation with `8u₀` for `9u₀`. -/
theorem saddleEight {s : ℝ} (hs : 0 ≤ s) :
    4 * π * u0 s * exp (4 * u0 s) = s + 1 + 8 * u0 s := u0_eq hs

/-- The exact identity with the sign of the `E` term flipped. -/
theorem identitySign {s : ℝ} (hs : 0 ≤ s) (z : ℝ) :
    Fs s (y0 s + z) - Fs s (y0 s) = π * exp (4 * u0 s) * expRem (4 * u0 s * (exp z - 1)) -
      (s + 1) * expRem z := Fs_sub hs z

/-- A decay rate twice the proved one. -/
theorem decayTwice {s : ℝ} (hs : 0 ≤ s) (hu : 1 / 4 ≤ u0 s) (z : ℝ) :
    Fs s (y0 s + z) - Fs s (y0 s) ≤ 1 / 4 - Real.sqrt (lam s) / 5 * |z| := Fs_sub_le hs hu z

/-- A sharper lower bound near the saddle. -/
theorem nearSaddle {s : ℝ} (hs : 0 ≤ s) (hu : 1 / 4 ≤ u0 s) {z : ℝ}
    (hz : |z| ≤ 1 / Real.sqrt (320 * lam s)) :
    -(1 / 4) ≤ Fs s (y0 s + z) - Fs s (y0 s) := Fs_sub_ge hs hu hz

/-- Concentration one power of `λ^{−1/2}` too strong. -/
theorem concOneMore {s : ℝ} (hs : 0 ≤ s) (hu : 1 / 4 ≤ u0 s) (k : ℕ) {T : ℝ} (hT0 : 0 ≤ T)
    (hT : T ≤ bS s / 4) :
    ∫ y, momInt s k T y ≤ Kc k * (1 / Real.sqrt (lam s)) ^ (k + 1) * ∫ y, wΦ s y :=
  concentration hs hu k hT0 hT

/-- The product formula without the inverse. -/
theorem combNoInverse (n j : ℕ) :
    combFactor (n + j) / combFactor n = ∏ i ∈ range j, ((n : ℝ) + i + 1 / 2) := combFactor_add n j

/-- The combinatorial expansion with `+δ²j²`. -/
theorem combGaussSign (d : ℕ) {j : ℕ} (hj : j ≤ d) :
    (fun n : ℕ => Real.log (combFactor (n + j) / combFactor n) -
      (-(j : ℝ) * Real.log n + δX n ^ 2 * (j : ℝ) ^ 2 + (Gc d n).eval (j : ℝ))) =o[atTop]
        (fun n => δX n ^ d) := log_comb_expansion d hj

/-- The two scales the wrong way round. -/
theorem scalesSwapped : δX =o[atTop] εN := εN_isLittleO

/-- (15) for the wrong sequence. -/
theorem wrongSequence (d : ℕ) : HasGORZExpansion (fun n => xiGamma (2 * n)) d :=
  xiGamma_hasGORZExpansion d

/-- Hyperbolicity for every `n` instead of all large `n`. -/
theorem everyN (d n : ℕ) : IsHyperbolic (jensenPoly xiGamma d n) :=
  xiGamma_eventually_isHyperbolic d n

end Theorem7Plant
