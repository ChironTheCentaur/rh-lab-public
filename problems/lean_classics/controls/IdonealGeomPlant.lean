import LeanClassics.IdonealGeom
-- Control for IdonealEllipse + IdonealGeom: every example before "Positive controls" MUST fail (lines are pinned in
-- controls/plant_idoneal_geom.sh); the positive controls after it MUST NOT. Each is a near miss restated with the
-- same proof term.
open Filter Topology LeanClassics.IdonealEllipse LeanClassics.IdonealGeom LeanClassics.IdonealDirichlet
  LeanClassics.IdonealList

-- 1. the ellipse count with π in place of 2π
example {a b c : ℝ} (ha : 0 < a) (hD : 0 < 4 * a * c - b ^ 2) :
    Tendsto (fun X : ℝ => (Nat.card {v : ℤ × ℤ |
        a * (v.1 : ℝ) ^ 2 + b * (v.1 : ℝ) * (v.2 : ℝ) + c * (v.2 : ℝ) ^ 2 ≤ X} : ℝ) / X) atTop
      (𝓝 (Real.pi / Real.sqrt (4 * a * c - b ^ 2))) :=
  tendsto_card_qf_le ha hD -- miss
-- 2. the geometric count without the density factor P
example (n : ℕ) [NeZero n] :
    Tendsto (fun N : ℕ ↦ (∑ m ∈ Finset.Icc 1 N, coprimeRep n m) / (N : ℝ)) atTop
      (𝓝 ((formClassNumber n : ℝ) * Real.pi / Real.sqrt n)) :=
  geometricCount n -- miss
-- 3. Cox 2.25 without primitivity
example (a b c : ℤ) (M : ℕ) (hM : M ≠ 0) :
    ∃ x y : ℤ, Int.gcd x y = 1 ∧ Int.gcd (a * x ^ 2 + b * x * y + c * y ^ 2) M = 1 :=
  exists_coprime_value a b c M hM -- miss
-- 4. the lower bound with no input at all
example : DirichletLowerForms :=
  dirichletLower_of_repLower -- miss

-- Positive controls
example {a b c : ℝ} (ha : 0 < a) (hD : 0 < 4 * a * c - b ^ 2) :
    Tendsto (fun X : ℝ => (Nat.card {v : ℤ × ℤ |
        a * (v.1 : ℝ) ^ 2 + b * (v.1 : ℝ) * (v.2 : ℝ) + c * (v.2 : ℝ) ^ 2 ≤ X} : ℝ) / X) atTop
      (𝓝 (2 * Real.pi / Real.sqrt (4 * a * c - b ^ 2))) :=
  tendsto_card_qf_le ha hD
example (n : ℕ) [NeZero n] : GeometricCount n := geometricCount n
example (H : LeanClassics.SiegelExplicit.OAIDirichletSevenEighths)
    (hA : ∀ (n : ℕ) [NeZero n], 2 ≤ n → RepLower n) (hN : IdonealNumericCover) (hS : IdonealSearchCertificate)
    {n : ℕ} (hn : IsIdoneal n) : n ∈ LeanClassics.IdonealConsts.idonealList65 :=
  idoneal_mem_list65_of_repLower H hA hN hS hn
