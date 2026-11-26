import LeanClassics.ThetaPiSharpB
-- Control for ThetaPiSharpB: every example before "Positive controls" MUST fail
-- (lines pinned in controls/plant_theta_pi_sharp_b.sh); the positive controls after it MUST NOT.
open Filter Asymptotics LeanClassics.ThetaPiSharpB LeanClassics.QuasiRH LeanClassics.SBMGen

-- 1. π at exponent b − 1/8
example {b : ℝ} (hb : ZeroFreeRight b) :
    (fun x : ℝ => (Nat.primeCounting ⌊x⌋₊ : ℝ) - ∫ t in (2 : ℝ)..x, 1 / Real.log t) =O[atTop] fun x : ℝ => x ^ (b - 1 / 8) * Real.log x :=
  primeCounting_sub_Li_isBigO_of_zeroFreeRight hb
-- 2. π with no log factor
example {b : ℝ} (hb : ZeroFreeRight b) :
    (fun x : ℝ => (Nat.primeCounting ⌊x⌋₊ : ℝ) - ∫ t in (2 : ℝ)..x, 1 / Real.log t)
      =O[atTop] fun x : ℝ => x ^ b :=
  primeCounting_sub_Li_isBigO_of_zeroFreeRight hb
-- 3. π at exponent 13/16 from OpenAI's 7/8
example (H : OAIQuasiRH) :
    (fun x : ℝ => (Nat.primeCounting ⌊x⌋₊ : ℝ) - ∫ t in (2 : ℝ)..x, 1 / Real.log t)
      =O[atTop] fun x : ℝ => x ^ (13 / 16 : ℝ) * Real.log x :=
  primeCounting_sharp_of_oai H
-- 4. explicit θ bound for b > 1 (the lemma needs b ≤ 1)
example {b : ℝ} (hb : ZeroFreeRight b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 2 ≤ t → |Chebyshev.theta t - t| ≤ C * (t ^ b * Real.log t ^ 2) :=
  theta_sharp_global_b hb
-- 5. no zero-free hypothesis
example {b : ℝ} :
    (fun x : ℝ => (Nat.primeCounting ⌊x⌋₊ : ℝ) - ∫ t in (2 : ℝ)..x, 1 / Real.log t) =O[atTop] fun x : ℝ => x ^ b * Real.log x :=
  primeCounting_sub_Li_isBigO_of_zeroFreeRight

-- Positive controls: the true statements, retyped, are accepted.
example {b : ℝ} (hb : ZeroFreeRight b) :
    (fun x : ℝ => (Nat.primeCounting ⌊x⌋₊ : ℝ) - ∫ t in (2 : ℝ)..x, 1 / Real.log t) =O[atTop] fun x : ℝ => x ^ b * Real.log x :=
  primeCounting_sub_Li_isBigO_of_zeroFreeRight hb
example (H : OAIQuasiRH) :
    (fun x : ℝ => (Nat.primeCounting ⌊x⌋₊ : ℝ) - ∫ t in (2 : ℝ)..x, 1 / Real.log t)
      =O[atTop] fun x : ℝ => x ^ (7 / 8 : ℝ) * Real.log x :=
  primeCounting_sharp_of_oai H
