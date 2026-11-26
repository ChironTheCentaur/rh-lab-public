import LeanClassics.Salem
-- Control for Salem.lean: lines 9, 13, 18, 21 and 27 MUST each fail; the positive controls after line 28 MUST NOT.
-- Each failing example states a near miss of a proved statement or of a definition.
open Complex MeasureTheory LeanClassics.Salem

-- 1. The Mellin transform of 1/(e^u + 1) with (1 − 2^{−s}) in place of (1 − 2^{1−s})
example {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) :
    mellin g s = Gamma s * (1 - 2 ^ (-s)) * riemannZeta s :=
  mellin_g hs hs1

-- 2. Salem's condition asked only for 1/2 < σ < 3/4
example (h : ∀ σ : ℝ, 1 / 2 < σ → σ < 3 / 4 → SalemCondition σ) : RiemannHypothesis :=
  riemannHypothesis_of_salem h

-- 3. The alternating zeta series with (1 − 2^{−s})
example {s : ℂ} (hs : 1 < s.re) :
    ∑' n : ℕ, (-1 : ℂ) ^ n / (n + 1 : ℂ) ^ s = (1 - 2 ^ (-s)) * riemannZeta s :=
  tsum_alternating hs

-- 4. The kernel is 1/(e^u − 1), not 1/(e^u + 1)
example (u : ℝ) : g u = ((Real.exp u - 1)⁻¹ : ℝ) := rfl

-- 5. Salem's condition with e^{+σy}
example (σ : ℝ) : SalemCondition σ ↔ ∀ f : ℝ → ℂ, AEStronglyMeasurable f volume → (∃ C, ∀ y, ‖f y‖ ≤ C) →
    (∀ x : ℝ, ∫ y : ℝ, (Real.exp (σ * y) : ℂ) * f y / ((Real.exp (Real.exp (x - y)) + 1 : ℝ) : ℂ) = 0) →
    f =ᵐ[volume] 0 :=
  Iff.rfl

-- Positive controls: the true statements and definitions, retyped, are accepted.
example {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) :
    mellin g s = Gamma s * (1 - 2 ^ (1 - s)) * riemannZeta s :=
  mellin_g hs hs1
example (h : ∀ σ : ℝ, 1 / 2 < σ → σ < 1 → SalemCondition σ) : RiemannHypothesis :=
  riemannHypothesis_of_salem h
example {s : ℂ} (hs : 1 < s.re) :
    ∑' n : ℕ, (-1 : ℂ) ^ n / (n + 1 : ℂ) ^ s = (1 - 2 ^ (1 - s)) * riemannZeta s :=
  tsum_alternating hs
example (u : ℝ) : g u = ((Real.exp u + 1)⁻¹ : ℝ) := rfl
example (σ : ℝ) : SalemCondition σ ↔ ∀ f : ℝ → ℂ, AEStronglyMeasurable f volume → (∃ C, ∀ y, ‖f y‖ ≤ C) →
    (∀ x : ℝ, ∫ y : ℝ, (Real.exp (-σ * y) : ℂ) * f y / ((Real.exp (Real.exp (x - y)) + 1 : ℝ) : ℂ) = 0) →
    f =ᵐ[volume] 0 :=
  Iff.rfl
example (u : ℝ) : mellin g u = ∫ t in Set.Ioi (0 : ℝ), (t : ℂ) ^ ((u : ℂ) - 1) • g t := rfl
