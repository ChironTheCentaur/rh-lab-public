import XiTuran

/-!
PLANTED CONTROL: each theorem below reuses a real proof (or a kernel evaluation) on a wrong statement
and MUST fail to elaborate. `controls/statement_plant.sh` checks that `lean` reports at least one error
inside each planted theorem (compared as a set of theorem names) and none outside them.
Two of them (`cellFalse0`, `cellFalseD`) are false cell certificates: the kernel must refuse them.
-/

open Set XiTuran LeanCert.Core

namespace StatementPlant

/-- The Turán inequality reversed. -/
theorem turanReversed (m : ℕ) :
    JensenPolya.xiGamma (m + 1) ^ 2 ≤ JensenPolya.xiGamma m * JensenPolya.xiGamma (m + 2) :=
  xiGamma_turan m

/-- The moment form with the constants `2m+1`, `2m+3` swapped. -/
theorem constantsSwapped (m : ℕ) :
    (2 * m + 3) * XiTaylor.moment (2 * m) * XiTaylor.moment (2 * m + 4) ≤
      (2 * m + 1) * XiTaylor.moment (2 * m + 2) ^ 2 := moment_turan m

/-- `Φ³(log Φ)''' > 0`. -/
theorem N3Pos {u : ℝ} (hu : 0 < u) : 0 < N3 u := N3_neg hu

/-- `ψ` nonincreasing instead of nondecreasing. -/
theorem psiAntitone : AntitoneOn (fun t => -phiD 1 t / (t * DeBruijnNewman.Φ t)) (Ioi 0) :=
  monotoneOn_psi

/-- The dominant-term bound claimed from `1/10` instead of `3/10`. -/
theorem tailFromTenth {u : ℝ} (hu : 1 / 10 ≤ u) : N3 u < 0 := N3_neg_of_ge hu

/-- A false cell certificate: the cell `[0, 1/32]` contains `0`, where `N3 = 0`. -/
theorem cellFalse0 : cellOK N3I dN3I 0 (1 / 32) = true := by decide +kernel

/-- A false cell certificate: `N3'` changes sign near `0.067`, inside `[1/16, 1/8]`. -/
theorem cellFalseD : cellOK dN3I ddN3I (1 / 16) (1 / 8) = true := by decide +kernel

/-- Degree-3 hyperbolicity from the degree-2 theorem. -/
theorem degreeThree (n : ℕ) :
    JensenPolya.IsHyperbolic (JensenPolya.jensenPoly JensenPolya.xiGamma 3 n) :=
  isHyperbolic_jensenPoly_two n

/-- `dN3 < 0` on `[0, 1/16]` from the certificate for `[0, 1/32]`. -/
theorem dN3Wide : ∀ u ∈ Icc ((0 : ℚ) : ℝ) ((1 / 16 : ℚ) : ℝ), dN3 u < 0 := dN3_neg_small

/-- The Turán inequality with `γ(m+3)` in place of `γ(m+2)`. -/
theorem turanShift (m : ℕ) :
    JensenPolya.xiGamma m * JensenPolya.xiGamma (m + 3) ≤ JensenPolya.xiGamma (m + 1) ^ 2 :=
  xiGamma_turan m

end StatementPlant
