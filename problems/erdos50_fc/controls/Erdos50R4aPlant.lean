import Erdos50FC
open scoped Nat
open Erdos50 Erdos50.AtE Erdos50.Cont Filter Topology
-- Each `example` before the "true restatements" marker is a near miss of a proved R4a statement and must be
-- REJECTED (one error each). The examples after the marker are true restatements and must be ACCEPTED.
example (f : ℝ → ℝ) (hf : IsDistributionOfPhiRatio f) : ContinuousOn f (Set.Icc 0 2) := continuousOn f hf
example (f : ℝ → ℝ) (hf : IsDistributionOfPhiRatio f) : Continuous f := continuousOn f hf
example (f : ℝ → ℝ) (hf : IsDistributionOfPhiRatio f) : IsPurelySingularOn f (Set.Icc 0 1) := (singular_iff_ae f hf).mpr
example (f : ℝ → ℝ) (hf : IsDistributionOfPhiRatio f) : ContinuousOn f (Set.Icc 0 1) := (singular_iff_ae f hf).mp
example : ∀ᵉ (f : ℝ → ℝ) (hf : IsDistributionOfPhiRatio f), ¬∃ x ∈ Set.Icc (0 : ℝ) 1, ∃ y > 0, HasDerivWithinAt f y (Set.Icc 0 1) x := fun f hf => continuousOn f hf
example {W U : Set ℕ} {p : ℕ} (hp : 2 ≤ p) (hW : ∀ n, n ∈ W ↔ p ∣ n ∧ (n / p ∈ W ∨ n / p ∈ U)) (hd : Disjoint W U) {u : ℝ} (hU : U.HasDensity u) : W.HasDensity (u / p) := hd_selfsim hp hW hd hU
example {W U : Set ℕ} {p : ℕ} (hp : 1 ≤ p) (hW : ∀ n, n ∈ W ↔ p ∣ n ∧ (n / p ∈ W ∨ n / p ∈ U)) (hd : Disjoint W U) {u : ℝ} (hU : U.HasDensity u) : W.HasDensity (u / ((p : ℝ) - 1)) := hd_selfsim hp hW hd hU
example (Y : ℕ) (hY : 1 ≤ Y) {ε v : ℝ} (hε : ε ≤ rho Y) (hv : (S ε).HasDensity v) : v ≤ 4 / Y := hd_S_small Y hY hε hv
example (Y : ℕ) (hY : 1 ≤ Y) {ε v : ℝ} (hε : ε ≤ rho Y / 2) (hv : (S ε).HasDensity v) : v ≤ 2 / Y := hd_S_small Y hY hε hv
example {N : ℕ} (hN : 2 ≤ N) (hS : ∀ c : ℝ, ∃ v, (S c).HasDensity v) : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∑ T ∈ (primesTo N).powerset, (G N ((0 + ε) / h T) - G N ((0 - ε) / h T)) ≤ rho N := band_le hN hS (c := 0) le_rfl
example {T T' : Finset ℕ} (heq : h T = h T') : T = T' := h_inj heq
example (N : ℕ) : (C0 N).HasDensity (rho (N + 1)) := hd_C0 N

-- true restatements (accepted)

example (f : ℝ → ℝ) (hf : IsDistributionOfPhiRatio f) : ContinuousOn f (Set.Icc 0 1) := continuousOn f hf
example (f : ℝ → ℝ) (hf : IsDistributionOfPhiRatio f) : ContinuousOn f (Set.Icc (1 / 4) (1 / 2)) :=
  (continuousOn f hf).mono (Set.Icc_subset_Icc (by norm_num) (by norm_num))
example (f : ℝ → ℝ) (hf : IsDistributionOfPhiRatio f) : ContinuousWithinAt f (Set.Icc 0 1) 1 :=
  continuousOn f hf 1 ⟨zero_le_one, le_rfl⟩
example (f : ℝ → ℝ) (hf : IsDistributionOfPhiRatio f) : IsPurelySingularOn f (Set.Icc 0 1) ↔
    ∀ᵐ x ∂(MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)), derivWithin f (Set.Icc 0 1) x = 0 :=
  singular_iff_ae f hf
example {W U : Set ℕ} {p : ℕ} (hp : 2 ≤ p) (hW : ∀ n, n ∈ W ↔ p ∣ n ∧ (n / p ∈ W ∨ n / p ∈ U))
    (hd : Disjoint W U) {u : ℝ} (hU : U.HasDensity u) : W.HasDensity (u / ((p : ℝ) - 1)) := hd_selfsim hp hW hd hU
example (N : ℕ) : (C0 N).HasDensity (rho N) := hd_C0 N
