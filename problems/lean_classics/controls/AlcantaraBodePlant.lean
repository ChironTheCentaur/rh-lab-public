import LeanClassics.AlcantaraBode
-- Control for AlcantaraBode: every example before "Positive controls" MUST fail
-- (lines pinned in controls/plant_alcantara_bode.sh); the positive controls after it MUST NOT.
open MeasureTheory Set LeanClassics.AlcantaraBode

-- 1. continuity of A f at θ₀ = 0 (false: f = 1, A f θ → ∫₀¹ 1 = 1 as θ → 0⁻, but A f 0 = 0)
example {f : ℝ → ℂ} (hf : IntegrableOn f (Ioc 0 1)) : ContinuousAt (A f) 0 :=
  continuousAt_A hf le_rfl
-- 2. {θ/x} f integrable with no hypothesis on f (false: f = 1/x, θ = 1/2)
example (f : ℝ → ℂ) (θ : ℝ) :
    IntegrableOn (fun x => ((Int.fract (θ / x) : ℝ) : ℂ) * f x) (Ioc 0 1) :=
  integrableOn_fract_mul (by assumption) θ
-- 3. A (f − g) = A f − A g with no integrability (false: f = 1/x, g = 1/x + 1)
example (f g : ℝ → ℂ) : A (f - g) = A f - A g := A_sub (by assumption) (by assumption)
-- 4. A respects a.e. equality on (0, 1/2] only (false: f = 1 on (3/4, 1], g = 0, θ = 1)
example {f g : ℝ → ℂ} (h : f =ᵐ[volume.restrict (Ioc (0 : ℝ) (1 / 2))] g) : A f = A g :=
  A_congr_ae h
-- 5. the kernel form with f = 0 everywhere on (0, 1] instead of a.e. (under RH, f = indicator
--    of {1/2} has A f = 0 but f(1/2) = 1, so this statement is equivalent to ¬RH)
example (hRH : RiemannHypothesis) {f : ℝ → ℂ} (hf : MemLp f 2 (volume.restrict (Ioc (0 : ℝ) 1)))
    (hA : A f =ᵐ[volume.restrict (Ioc (0 : ℝ) 1)] 0) : ∀ x ∈ Ioc (0 : ℝ) 1, f x = 0 :=
  ae_eq_zero_of_riemannHypothesis hRH hf hA

-- Positive controls: the true statements, retyped
example : RiemannHypothesis ↔ ∀ f : ℝ → ℂ, MemLp f 2 (volume.restrict (Ioc (0 : ℝ) 1)) →
    (fun θ : ℝ => ∫ x in Ioc (0 : ℝ) 1, ((Int.fract (θ / x) : ℝ) : ℂ) * f x)
      =ᵐ[volume.restrict (Ioc (0 : ℝ) 1)] 0 → f =ᵐ[volume.restrict (Ioc (0 : ℝ) 1)] 0 :=
  riemannHypothesis_iff_ker_eq_zero
example : RiemannHypothesis ↔ ∀ f g : Lp ℂ 2 (volume.restrict (Ioc (0 : ℝ) 1)),
    (fun θ : ℝ => ∫ x in Ioc (0 : ℝ) 1, ((Int.fract (θ / x) : ℝ) : ℂ) * f x)
      =ᵐ[volume.restrict (Ioc (0 : ℝ) 1)]
    (fun θ : ℝ => ∫ x in Ioc (0 : ℝ) 1, ((Int.fract (θ / x) : ℝ) : ℂ) * g x) → f = g :=
  riemannHypothesis_iff_injective
example (hRH : ¬RiemannHypothesis) :
    ∃ f : ℝ → ℂ, MemLp f 2 (volume.restrict (Ioc (0 : ℝ) 1)) ∧
      (∀ θ ∈ Ioc (0 : ℝ) 1, ∫ x in Ioc (0 : ℝ) 1, ((Int.fract (θ / x) : ℝ) : ℂ) * f x = 0) ∧
      ¬f =ᵐ[volume.restrict (Ioc (0 : ℝ) 1)] 0 :=
  exists_kernel_of_not_riemannHypothesis hRH
example {f : ℝ → ℂ} (hf : IntegrableOn f (Ioc 0 1)) {θ₀ : ℝ} (h : 0 < θ₀) :
    ContinuousAt (A f) θ₀ := continuousAt_A hf h
