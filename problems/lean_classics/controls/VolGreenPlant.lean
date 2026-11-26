import LeanClassics.VolGreen
-- Control for VolGreen: every example before "Positive controls" MUST fail (lines are pinned in
-- controls/plant_volgreen.sh); the positive controls after it MUST NOT. Each failing example is a near miss.
open Complex Set Filter Topology MeasureTheory Polynomial LeanClassics.Volchkov.Green

variable {f g : ℂ → ℂ} {ψ : ℂ → ℝ} {Dψ : ℂ → ℂ →L[ℝ] ℝ} {D2ψ : ℂ → ℂ →L[ℝ] ℂ →L[ℝ] ℝ}
  {x₀ x₁ y₀ y₁ : ℝ}

-- 1. Green's identity with π in place of 2π
example (hψ : ∀ s, HasFDerivAt ψ (Dψ s) s) (hDψ : ∀ s, HasFDerivAt Dψ (D2ψ s) s)
    (hD2c : Continuous D2ψ) (hx : x₀ ≤ x₁) (hy : y₀ ≤ y₁)
    (hf : AnalyticOnNhd ℂ f (Rectangle (x₀ + y₀ * I) (x₁ + y₁ * I)))
    (hborder : ∀ s ∈ RectangleBorder (x₀ + y₀ * I) (x₁ + y₁ * I), f s ≠ 0)
    (Z : Finset ℂ) (hZ : ∀ s ∈ Rectangle (x₀ + y₀ * I) (x₁ + y₁ * I), f s = 0 ↔ s ∈ Z)
    (hZsub : (Z : Set ℂ) ⊆ Rectangle (x₀ + y₀ * I) (x₁ + y₁ * I)) :
    (∫ x in x₀..x₁, ∫ y in y₀..y₁, Real.log ‖f (x + y * I)‖
        * (D2ψ (x + y * I) 1 1 + D2ψ (x + y * I) I I))
      = Real.pi * ∑ ρ ∈ Z, (analyticOrderNatAt f ρ : ℝ) * ψ ρ
        + flux (fun s => Real.log ‖f s‖) (fun s => (logDeriv f s).re)
            (fun s => -(logDeriv f s).im) ψ (fun s => Dψ s 1) (fun s => Dψ s I) x₀ x₁ y₀ y₁ :=
  green_rect hψ hDψ hD2c hx hy hf hborder Z hZ hZsub
-- 2. Green's identity with the flux subtracted
example (hψ : ∀ s, HasFDerivAt ψ (Dψ s) s) (hDψ : ∀ s, HasFDerivAt Dψ (D2ψ s) s)
    (hD2c : Continuous D2ψ) (hx : x₀ ≤ x₁) (hy : y₀ ≤ y₁)
    (hf : AnalyticOnNhd ℂ f (Rectangle (x₀ + y₀ * I) (x₁ + y₁ * I)))
    (hborder : ∀ s ∈ RectangleBorder (x₀ + y₀ * I) (x₁ + y₁ * I), f s ≠ 0)
    (Z : Finset ℂ) (hZ : ∀ s ∈ Rectangle (x₀ + y₀ * I) (x₁ + y₁ * I), f s = 0 ↔ s ∈ Z)
    (hZsub : (Z : Set ℂ) ⊆ Rectangle (x₀ + y₀ * I) (x₁ + y₁ * I)) :
    (∫ x in x₀..x₁, ∫ y in y₀..y₁, Real.log ‖f (x + y * I)‖
        * (D2ψ (x + y * I) 1 1 + D2ψ (x + y * I) I I))
      = 2 * Real.pi * ∑ ρ ∈ Z, (analyticOrderNatAt f ρ : ℝ) * ψ ρ
        - flux (fun s => Real.log ‖f s‖) (fun s => (logDeriv f s).re)
            (fun s => -(logDeriv f s).im) ψ (fun s => Dψ s 1) (fun s => Dψ s I) x₀ x₁ y₀ y₁ :=
  green_rect hψ hDψ hD2c hx hy hf hborder Z hZ hZsub
-- 3. Green's identity without the border zero-free hypothesis
example (hψ : ∀ s, HasFDerivAt ψ (Dψ s) s) (hDψ : ∀ s, HasFDerivAt Dψ (D2ψ s) s)
    (hD2c : Continuous D2ψ) (hx : x₀ ≤ x₁) (hy : y₀ ≤ y₁)
    (hf : AnalyticOnNhd ℂ f (Rectangle (x₀ + y₀ * I) (x₁ + y₁ * I)))
    (Z : Finset ℂ) (hZ : ∀ s ∈ Rectangle (x₀ + y₀ * I) (x₁ + y₁ * I), f s = 0 ↔ s ∈ Z)
    (hZsub : (Z : Set ℂ) ⊆ Rectangle (x₀ + y₀ * I) (x₁ + y₁ * I)) :
    (∫ x in x₀..x₁, ∫ y in y₀..y₁, Real.log ‖f (x + y * I)‖
        * (D2ψ (x + y * I) 1 1 + D2ψ (x + y * I) I I))
      = 2 * Real.pi * ∑ ρ ∈ Z, (analyticOrderNatAt f ρ : ℝ) * ψ ρ
        + flux (fun s => Real.log ‖f s‖) (fun s => (logDeriv f s).re)
            (fun s => -(logDeriv f s).im) ψ (fun s => Dψ s 1) (fun s => Dψ s I) x₀ x₁ y₀ y₁ :=
  green_rect hψ hDψ hD2c hx hy hf (fun _ _ => by simp) Z hZ hZsub
-- 4. The harmonic-weight flux with the sign flipped
example (hx : x₀ ≤ x₁) (hy : y₀ ≤ y₁)
    (hf : AnalyticOnNhd ℂ f (Rectangle (x₀ + y₀ * I) (x₁ + y₁ * I)))
    (hg : AnalyticOnNhd ℂ g (Rectangle (x₀ + y₀ * I) (x₁ + y₁ * I)))
    (hborder : ∀ s ∈ RectangleBorder (x₀ + y₀ * I) (x₁ + y₁ * I), f s ≠ 0)
    (Z : Finset ℂ) (hZ : ∀ s ∈ Rectangle (x₀ + y₀ * I) (x₁ + y₁ * I), f s = 0 ↔ s ∈ Z)
    (hZsub : (Z : Set ℂ) ⊆ Rectangle (x₀ + y₀ * I) (x₁ + y₁ * I)) :
    flux (fun s => Real.log ‖f s‖) (fun s => (logDeriv f s).re) (fun s => -(logDeriv f s).im)
      (fun s => (g s).re) (fun s => (deriv g s).re) (fun s => -(deriv g s).im) x₀ x₁ y₀ y₁
      = 2 * Real.pi * ∑ ρ ∈ Z, (analyticOrderNatAt f ρ : ℝ) * (g ρ).re :=
  flux_re_analytic hx hy hf hg hborder Z hZ hZsub
-- 5. Hermite interpolation claimed with the derivative condition replaced by a second value condition
example (Z : Finset ℂ) (a b : ℂ → ℂ) :
    ∃ P : ℂ[X], ∀ ρ ∈ Z, P.eval ρ = a ρ ∧ P.eval ρ = b ρ :=
  exists_hermite Z a b
-- 6. |log r| ≤ r⁻¹ claimed up to r ≤ 2
example {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 2) : |Real.log r| ≤ 1 * r ^ (-1 : ℝ) :=
  abs_log_le_rpow_neg_one hr0 hr1
-- 7. integrability of log‖f‖ without the finite-order hypothesis
example {R : Set ℂ} (hRc : IsCompact R) (hf : AnalyticOnNhd ℂ f R) :
    IntegrableOn (fun s => Real.log ‖f s‖) R :=
  integrableOn_log_norm hRc hf (fun _ _ _ => by simp)

-- Positive controls: the true statements, retyped, are accepted.
example (hψ : ∀ s, HasFDerivAt ψ (Dψ s) s) (hDψ : ∀ s, HasFDerivAt Dψ (D2ψ s) s)
    (hD2c : Continuous D2ψ) (hx : x₀ ≤ x₁) (hy : y₀ ≤ y₁)
    (hf : AnalyticOnNhd ℂ f (Rectangle (x₀ + y₀ * I) (x₁ + y₁ * I)))
    (hborder : ∀ s ∈ RectangleBorder (x₀ + y₀ * I) (x₁ + y₁ * I), f s ≠ 0)
    (Z : Finset ℂ) (hZ : ∀ s ∈ Rectangle (x₀ + y₀ * I) (x₁ + y₁ * I), f s = 0 ↔ s ∈ Z)
    (hZsub : (Z : Set ℂ) ⊆ Rectangle (x₀ + y₀ * I) (x₁ + y₁ * I)) :
    (∫ x in x₀..x₁, ∫ y in y₀..y₁, Real.log ‖f (x + y * I)‖
        * (D2ψ (x + y * I) 1 1 + D2ψ (x + y * I) I I))
      = 2 * Real.pi * ∑ ρ ∈ Z, (analyticOrderNatAt f ρ : ℝ) * ψ ρ
        + flux (fun s => Real.log ‖f s‖) (fun s => (logDeriv f s).re)
            (fun s => -(logDeriv f s).im) ψ (fun s => Dψ s 1) (fun s => Dψ s I) x₀ x₁ y₀ y₁ :=
  green_rect hψ hDψ hD2c hx hy hf hborder Z hZ hZsub
example (hx : x₀ ≤ x₁) (hy : y₀ ≤ y₁)
    (hf : AnalyticOnNhd ℂ f (Rectangle (x₀ + y₀ * I) (x₁ + y₁ * I)))
    (hg : AnalyticOnNhd ℂ g (Rectangle (x₀ + y₀ * I) (x₁ + y₁ * I)))
    (hborder : ∀ s ∈ RectangleBorder (x₀ + y₀ * I) (x₁ + y₁ * I), f s ≠ 0)
    (Z : Finset ℂ) (hZ : ∀ s ∈ Rectangle (x₀ + y₀ * I) (x₁ + y₁ * I), f s = 0 ↔ s ∈ Z)
    (hZsub : (Z : Set ℂ) ⊆ Rectangle (x₀ + y₀ * I) (x₁ + y₁ * I)) :
    flux (fun s => Real.log ‖f s‖) (fun s => (logDeriv f s).re) (fun s => -(logDeriv f s).im)
      (fun s => (g s).re) (fun s => (deriv g s).re) (fun s => -(deriv g s).im) x₀ x₁ y₀ y₁
      = -(2 * Real.pi * ∑ ρ ∈ Z, (analyticOrderNatAt f ρ : ℝ) * (g ρ).re) :=
  flux_re_analytic hx hy hf hg hborder Z hZ hZsub
example (Z : Finset ℂ) (a b : ℂ → ℂ) :
    ∃ P : ℂ[X], ∀ ρ ∈ Z, P.eval ρ = a ρ ∧ (derivative P).eval ρ = b ρ :=
  exists_hermite Z a b
example {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) : |Real.log r| ≤ 1 * r ^ (-1 : ℝ) :=
  abs_log_le_rpow_neg_one hr0 hr1
example {R : Set ℂ} (hRc : IsCompact R) (hf : AnalyticOnNhd ℂ f R)
    (htop : ∀ ρ ∈ R, f ρ = 0 → analyticOrderAt f ρ ≠ ⊤) :
    IntegrableOn (fun s => Real.log ‖f s‖) R :=
  integrableOn_log_norm hRc hf htop
