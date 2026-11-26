import LeanClassics.WeylDirichlet
-- Control for WeylPrimes / WeylDirichlet: every example before "Positive controls" MUST fail (lines pinned in
-- controls/plant_weyl.sh); the positive controls after it MUST NOT.
open Filter Set MeasureTheory Complex Topology UnitAddTorus LeanClassics.WeylPrimes LeanClassics.WeylDirichlet

-- 1. Weyl for {2, 4} (false: conj(e(x_2))² e(x_4) is 1 along the flow, since 4^{-iτ} = (2^{-iτ})², but has Haar mean 0)
example (F : C(UnitAddTorus ({2, 4} : Finset ℕ), ℂ)) : Tendsto (fun T : ℝ => (T : ℂ)⁻¹ * ∫ τ in (0 : ℝ)..T, F (ang {2, 4} τ)) atTop (𝓝 (∫ x, F x ∂haarTorus {2, 4})) := weyl_primes {2, 4} (by decide) F
-- 2. the limit is the value at the origin instead of the Haar mean (false for F = e(x_2): mean 0, value 1)
example (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime) (F : C(UnitAddTorus Q, ℂ)) : Tendsto (fun T : ℝ => (T : ℂ)⁻¹ * ∫ τ in (0 : ℝ)..T, F (ang Q τ)) atTop (𝓝 (F 0)) := weyl_primes Q hQ F
-- 3. unique factorisation for {2, 4} (false: m = (2, −1) has λ_m = −2 log 2 + log 4 = 0)
example (m : ({2, 4} : Finset ℕ) → ℤ) (hm : m ≠ 0) : lamZ {2, 4} m ≠ 0 := lamZ_ne_zero (by decide) hm
-- 4. n^{-iτ} as a monomial when a prime factor of n is outside Q (false: n = 3, Q = {2} gives 3^{-iτ} = 1)
example (τ : ℝ) : ((3 : ℕ) : ℂ) ^ (-(τ : ℂ) * I) = mFourier (vexp {2} 3) (ang {2} τ) := cpow_eq_mFourier (by norm_num) (by intro p hp; have h := Nat.dvd_of_mem_primeFactors hp; have hp' := Nat.prime_of_mem_primeFactors hp; have : p ≤ 3 := Nat.le_of_dvd (by norm_num) h; interval_cases p <;> simp_all <;> norm_num at *) τ
-- 5. the limit theorem for D_N without the 1/T normalisation (false: for Φ = 1 the integral is T → ∞)
example (N : ℕ) (K : Set ℂ) (Φ : C(K, ℂ) → ℂ) (hΦ : Continuous Φ) : Tendsto (fun T : ℝ => ∫ τ in (0 : ℝ)..T, Φ (shift N K τ)) atTop (𝓝 (∫ x, Φ (DT N K x) ∂haarTorus (primesLe N))) := limit_D N K Φ hΦ
-- 6. the integral of a non-constant monomial is 1 (false: it is 0)
example : ∫ x, mFourier (fun _ => (1 : ℤ)) x ∂haarTorus ({2} : Finset ℕ) = 1 := by rw [integral_mFourier, if_neg (fun h => absurd (congrFun h ⟨2, by simp⟩) (by simp))]

-- Positive controls: the true statements, retyped
example (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime) (F : C(UnitAddTorus Q, ℂ)) :
    Tendsto (fun T : ℝ => (T : ℂ)⁻¹ * ∫ τ in (0 : ℝ)..T, F (ang Q τ)) atTop
      (𝓝 (∫ x, F x ∂haarTorus Q)) :=
  weyl_primes Q hQ F
example (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime) (f : (Q → ℂ) → ℂ) (hf : Continuous f) :
    Tendsto (fun T : ℝ => (T : ℂ)⁻¹ * ∫ τ in (0 : ℝ)..T, f fun p => (p : ℂ) ^ (-(τ : ℂ) * I))
      atTop (𝓝 (∫ x, f (fun p => fourier 1 (x p)) ∂haarTorus Q)) :=
  weyl_primes_phase Q hQ f hf
example (N : ℕ) (K : Set ℂ) (Φ : C(K, ℂ) → ℂ) (hΦ : Continuous Φ) :
    Tendsto (fun T : ℝ => (T : ℂ)⁻¹ * ∫ τ in (0 : ℝ)..T, Φ (shift N K τ)) atTop
      (𝓝 (∫ x, Φ (DT N K x) ∂haarTorus (primesLe N))) :=
  limit_D N K Φ hΦ
example (m : ({2, 3} : Finset ℕ) → ℤ) (hm : m ≠ 0) : lamZ {2, 3} m ≠ 0 :=
  lamZ_ne_zero (by decide) hm
example (τ : ℝ) : ((6 : ℕ) : ℂ) ^ (-(τ : ℂ) * I) = mFourier (vexp {2, 3} 6) (ang {2, 3} τ) :=
  cpow_eq_mFourier (by norm_num) (by intro p hp; have h := Nat.dvd_of_mem_primeFactors hp; have hp' := Nat.prime_of_mem_primeFactors hp; have : p ≤ 6 := Nat.le_of_dvd (by norm_num) h; interval_cases p <;> simp_all <;> norm_num at *) τ
example : ∫ x, mFourier (0 : ({2} : Finset ℕ) → ℤ) x ∂haarTorus ({2} : Finset ℕ) = 1 := by
  rw [integral_mFourier]; simp
