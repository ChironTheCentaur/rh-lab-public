import Erdos50FC
open scoped Nat
open Erdos50 Erdos50.AtE Erdos50.Cont Erdos50.Sing Filter Topology MeasureTheory
-- Each `example` before the "true restatements" marker is a near miss of a proved R4b statement and must be
-- REJECTED (one error each). The examples after the marker are true restatements and must be ACCEPTED.
example (f : ℝ → ℝ) (hf : IsDistributionOfPhiRatio f) : IsPurelySingularOn f (Set.Icc 0 2) := erdos_50_singular f hf
example (f : ℝ → ℝ) : IsPurelySingularOn f (Set.Icc 0 1) := erdos_50_singular f
example (f : ℝ → ℝ) (hf : IsDistributionOfPhiRatio f) : ∀ x ∈ Set.Icc (0 : ℝ) 1, derivWithin f (Set.Icc 0 1) x = 0 := ae_derivWithin_eq_zero f hf
example : ∀ᵉ (f : ℝ → ℝ) (hf : IsDistributionOfPhiRatio f), ¬∃ x ∈ Set.Icc (0 : ℝ) 1, ∃ y > 0, HasDerivWithinAt f y (Set.Icc 0 1) x := fun f hf => erdos_50_singular f hf
example (f : ℝ → ℝ) (hf : IsDistributionOfPhiRatio f) : ∀ᵐ x ∂(volume.restrict (Set.Icc (0 : ℝ) 1)), derivWithin f (Set.Icc 0 1) x = 1 := ae_derivWithin_eq_zero f hf
example {f : ℝ → ℝ} (hmono : MonotoneOn f (Set.Icc 0 1)) (hcov : ∀ ε > 0, ∃ U ⊆ Set.Ioo (0 : ℝ) 1, MeasurableSet U ∧ volume U ≤ ENNReal.ofReal ε ∧ 0 * (∫ x in Set.Ioo (0 : ℝ) 1, deriv f x) - ε ≤ ∫ x in U, deriv f x) : ∀ᵐ x ∂(volume.restrict (Set.Icc (0 : ℝ) 1)), derivWithin f (Set.Icc 0 1) x = 0 := ae_zero_of_covers hmono (c := 0) (by norm_num) hcov
example {N : ℕ} (hN : 2 ≤ N) (hS : ∀ c : ℝ, ∃ v, (S c).HasDensity v) {η : ℝ} (hη : 0 < η) : G N (1 - η) ≤ 1 / (N * η) := G_tail hN hS hη
example {y : ℕ} (hy : 1000 ≤ y) : (3 / 4) * (1 / rho y) ≤ ∑ T ∈ (primesTo y).powerset.filter (fun T => L T ≤ 4 * Real.log y), 1 / w T := good_mass hy
example (P : Finset ℕ) : ∑ T ∈ P.powerset, 1 / w T = 1 / Q P := sum_inv_w P
example (f : ℝ → ℝ) (hf : IsDistributionOfPhiRatio f) : MonotoneOn f (Set.Icc 0 2) := monotoneOn_f f hf

-- true restatements (accepted)

example (f : ℝ → ℝ) (hf : IsDistributionOfPhiRatio f) : IsPurelySingularOn f (Set.Icc 0 1) := erdos_50_singular f hf
example (f : ℝ → ℝ) (hf : IsDistributionOfPhiRatio f) :
    ∀ᵐ x ∂(volume.restrict (Set.Icc (0 : ℝ) 1)), derivWithin f (Set.Icc 0 1) x = 0 := ae_derivWithin_eq_zero f hf
example {N : ℕ} (hN : 2 ≤ N) (hS : ∀ c : ℝ, ∃ v, (S c).HasDensity v) {η : ℝ} (hη : 0 < η) :
    G N (1 - η) ≤ 2 / (N * η) := G_tail hN hS hη
example {y : ℕ} (hy : 1000 ≤ y) : (1 / 2) * (1 / rho y) ≤
    ∑ T ∈ (primesTo y).powerset.filter (fun T => L T ≤ 4 * Real.log y), 1 / w T := good_mass hy
example (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) : ∑ T ∈ P.powerset, 1 / w T = 1 / Q P := sum_inv_w P hP
example {f : ℝ → ℝ} (hmono : MonotoneOn f (Set.Icc 0 1))
    (hcov : ∀ ε > 0, ∃ U ⊆ Set.Ioo (0 : ℝ) 1, MeasurableSet U ∧ volume U ≤ ENNReal.ofReal ε ∧
      1 / 2 * (∫ x in Set.Ioo (0 : ℝ) 1, deriv f x) - ε ≤ ∫ x in U, deriv f x) :
    ∀ᵐ x ∂(volume.restrict (Set.Icc (0 : ℝ) 1)), derivWithin f (Set.Icc 0 1) x = 0 :=
  ae_zero_of_covers hmono (c := 1 / 2) (by norm_num) hcov
example {ι : Type*} (I : Finset ι) (a h : ι → ℝ) {G : ℝ → ℝ} (hG : Monotone G)
    (hG1 : ∀ x y : ℝ, 1 < x → 1 < y → G x = G y) (hh : ∀ i ∈ I, 0 < h i) (hh1 : ∀ i ∈ I, h i ≤ 1) :
    ∫ x in (0 : ℝ)..1, deriv (fun y => ∑ i ∈ I, a i * G (y / h i)) x =
      (∑ i ∈ I, a i) * ∫ x in (0 : ℝ)..1, deriv G x :=
  integral_F I a h hG hG1 hh hh1
example {ι : Type*} (I : Finset ι) (a h : ι → ℝ) {G : ℝ → ℝ} (hG : Monotone G) (hh : ∀ i ∈ I, 0 < h i)
    (hh1 : ∀ i ∈ I, h i ≤ 1) (ha : ∀ i ∈ I, 0 ≤ a i) (good : Finset ι) (hgood : good ⊆ I) (η : ι → ℝ)
    (hη0 : ∀ i ∈ good, 0 ≤ η i) (hη1 : ∀ i ∈ good, η i < 1) :
    ∑ i ∈ good, a i * ((∫ x in (0 : ℝ)..1, deriv G x) - (G (1 - η i) - G 0)) ≤
      ∫ x in U good h η, deriv (fun y => ∑ i ∈ I, a i * G (y / h i)) x :=
  cover_ineq I a h hG hh hh1 ha good hgood η hη0 hη1
