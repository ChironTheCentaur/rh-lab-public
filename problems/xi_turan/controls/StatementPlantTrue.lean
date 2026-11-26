import XiTuran

/-!
SELF-PLANT: the true forms of controls/StatementPlant.lean with the same proof terms; MUST compile.
-/

open Set XiTuran LeanCert.Core

namespace StatementPlantTrue

theorem turanReversed (m : ℕ) :
    JensenPolya.xiGamma m * JensenPolya.xiGamma (m + 2) ≤ JensenPolya.xiGamma (m + 1) ^ 2 :=
  xiGamma_turan m

theorem constantsSwapped (m : ℕ) :
    (2 * m + 1) * XiTaylor.moment (2 * m) * XiTaylor.moment (2 * m + 4) ≤
      (2 * m + 3) * XiTaylor.moment (2 * m + 2) ^ 2 := moment_turan m

theorem N3Pos {u : ℝ} (hu : 0 < u) : N3 u < 0 := N3_neg hu

theorem psiAntitone : MonotoneOn (fun t => -phiD 1 t / (t * DeBruijnNewman.Φ t)) (Ioi 0) :=
  monotoneOn_psi

theorem tailFromTenth {u : ℝ} (hu : 3 / 10 ≤ u) : N3 u < 0 := N3_neg_of_ge hu

theorem cellFalse0 : cellOK N3I dN3I (1 / 32) (363 / 10240) = true := by decide +kernel

theorem cellFalseD : cellOK dN3I ddN3I 0 (1 / 256) = true := by decide +kernel

theorem degreeThree (n : ℕ) :
    JensenPolya.IsHyperbolic (JensenPolya.jensenPoly JensenPolya.xiGamma 2 n) :=
  isHyperbolic_jensenPoly_two n

theorem dN3Wide : ∀ u ∈ Icc ((0 : ℚ) : ℝ) ((1 / 32 : ℚ) : ℝ), dN3 u < 0 := dN3_neg_small

theorem turanShift (m : ℕ) :
    JensenPolya.xiGamma m * JensenPolya.xiGamma (m + 2) ≤ JensenPolya.xiGamma (m + 1) ^ 2 :=
  xiGamma_turan m

end StatementPlantTrue
