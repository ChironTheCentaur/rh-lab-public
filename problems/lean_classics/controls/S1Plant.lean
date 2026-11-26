import LeanClassics.S1Count
-- Control for S1: every example before "Positive controls" MUST fail
-- (lines pinned in controls/plant_s1.sh); the positive controls after it MUST NOT.
open Complex Filter Asymptotics MeasureTheory LeanClassics.S1 Zeta23 Zeta23.RvM

-- 1. the horizontal segment starts at σ = 1 instead of 1/2
example : (fun T : ℝ => ∫ t in (0 : ℝ)..T, (I * (∫ u in (0 : ℝ)..t,
      deriv riemannZeta (2 + u * I) / riemannZeta (2 + u * I))
    - ∫ σ in (1 : ℝ)..2, deriv riemannZeta (σ + t * I) / riemannZeta (σ + t * I)).im
      / Real.pi) =O[atTop] Real.log := littlewood_S1.2
-- 2. the factor i on the vertical side dropped
example : (fun T : ℝ => ∫ t in (0 : ℝ)..T, ((∫ u in (0 : ℝ)..t,
      deriv riemannZeta (2 + u * I) / riemannZeta (2 + u * I))
    - ∫ σ in (1 / 2 : ℝ)..2, deriv riemannZeta (σ + t * I) / riemannZeta (σ + t * I)).im
      / Real.pi) =O[atTop] Real.log := littlewood_S1.2
-- 3. the horizontal side added instead of subtracted
example : (fun T : ℝ => ∫ t in (0 : ℝ)..T, (I * (∫ u in (0 : ℝ)..t,
      deriv riemannZeta (2 + u * I) / riemannZeta (2 + u * I))
    + ∫ σ in (1 / 2 : ℝ)..2, deriv riemannZeta (σ + t * I) / riemannZeta (σ + t * I)).im
      / Real.pi) =O[atTop] Real.log := littlewood_S1.2
-- 4. S₁ bounded (O(1) instead of O(log T))
example : (fun T : ℝ => ∫ t in (0 : ℝ)..T, S t) =O[atTop] (fun _ => (1 : ℝ)) := S1_isBigO
-- 5. the explicit bound without the log
example : ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T → |∫ t in (0 : ℝ)..T, S t| ≤ C := S1_bound
-- 6. integrability without 0 ≤ T
example (T : ℝ) : IntervalIntegrable S volume 0 T := intervalIntegrable_S
-- 7. the zero count with + ∫ μ
example {T₁ T₂ : ℝ} (h1 : 1 ≤ T₁) (h12 : T₁ < T₂) (hg1 : GoodHeight T₁) (hg2 : GoodHeight T₂) :
    S T₂ - S T₁ = (Ncount T₁ T₂ : ℝ) + ∫ t in T₁..T₂, mu t := S_sub_S_eq h1 h12 hg1 hg2
-- 8. S without the factor 1/π
example (t : ℝ) : S t = (I * (∫ u in (0 : ℝ)..t,
      deriv riemannZeta (2 + u * I) / riemannZeta (2 + u * I))
    - ∫ σ in (1 / 2 : ℝ)..2, deriv riemannZeta (σ + t * I) / riemannZeta (σ + t * I)).im := S_eq t

-- Positive controls: the true statements, retyped, are accepted.
example : (fun T : ℝ => ∫ t in (0 : ℝ)..T, (I * (∫ u in (0 : ℝ)..t,
      deriv riemannZeta (2 + u * I) / riemannZeta (2 + u * I))
    - ∫ σ in (1 / 2 : ℝ)..2, deriv riemannZeta (σ + t * I) / riemannZeta (σ + t * I)).im
      / Real.pi) =O[atTop] Real.log := littlewood_S1.2
example (T : ℝ) (hT : 0 ≤ T) : IntervalIntegrable (fun t : ℝ => (I * (∫ u in (0 : ℝ)..t,
      deriv riemannZeta (2 + u * I) / riemannZeta (2 + u * I))
    - ∫ σ in (1 / 2 : ℝ)..2, deriv riemannZeta (σ + t * I) / riemannZeta (σ + t * I)).im
      / Real.pi) volume 0 T := littlewood_S1.1 T hT
example : (fun T : ℝ => ∫ t in (0 : ℝ)..T, S t) =O[atTop] Real.log := S1_isBigO
example : ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T → |∫ t in (0 : ℝ)..T, S t| ≤ C * Real.log T := S1_bound
example (T : ℝ) (hT : 0 ≤ T) : IntervalIntegrable S volume 0 T := intervalIntegrable_S hT
example {T₁ T₂ : ℝ} (h1 : 1 ≤ T₁) (h12 : T₁ < T₂) (hg1 : GoodHeight T₁) (hg2 : GoodHeight T₂) :
    S T₂ - S T₁ = (Ncount T₁ T₂ : ℝ) - ∫ t in T₁..T₂, mu t := S_sub_S_eq h1 h12 hg1 hg2
example (t : ℝ) : S t = (I * (∫ u in (0 : ℝ)..t,
      deriv riemannZeta (2 + u * I) / riemannZeta (2 + u * I))
    - ∫ σ in (1 / 2 : ℝ)..2, deriv riemannZeta (σ + t * I) / riemannZeta (σ + t * I)).im
      / Real.pi := S_eq t
