import LeanClassics.MertensExplicit
open LeanClassics.MertensExplicit LeanClassics.MertensExplicitSmooth LeanClassics.MertensExplicitG
open LeanClassics.MertensB LeanClassics.MertensRH LeanClassics.SBMGen Complex
open scoped ArithmeticFunction.Moebius
-- Control for MertensExplicit{G,Smooth,}: every example before "Positive controls" MUST fail
-- (lines pinned in controls/plant_mertens_explicit.sh); the positive controls after it MUST NOT.
-- 1. low-height G constant 21 -> 20
example {b : ℝ} (hH : ZeroFreeRight b) (hb₀ : 1 / 2 ≤ b) (hb₁ : b < 1) {δ : ℝ} (hδ0 : 0 < δ)
    (hδ : δ ≤ (1 - b) / 4) {σ t : ℝ} (ht : |t| ≤ 6) (hσ0 : b + 2 * δ ≤ σ) (hσ1 : σ ≤ 2) :
    ‖G (σ + t * I)‖ ≤ 20 * Real.exp (6 * Real.log 900 / δ) := by
  have := G_low hH hb₀ hb₁ hδ0 hδ ht hσ0 hσ1; linarith
-- 2. Mellin sup bound 3A -> 2A
example {ν : ℝ → ℝ} (suppν : ν.support ⊆ Set.Icc (1 / 2) 2) {A : ℝ} (hA : ∀ x, |ν x| ≤ A)
    {w : ℂ} (hw0 : 0 ≤ w.re) (hw2 : w.re ≤ 2) : ‖mellin (fun x ↦ (ν x : ℂ)) w‖ ≤ 2 * A := by
  have := mellin_nu_le suppν hA hw0 hw2; linarith
-- 3. Mellin derivative bound 6A' -> 5A'
example {ν : ℝ → ℝ} (diffν : ContDiff ℝ 1 ν) (suppν : ν.support ⊆ Set.Icc (1 / 2) 2)
    {A' : ℝ} (hA' : ∀ x, |deriv ν x| ≤ A') {w : ℂ} (hw0 : 0 < w.re) (hw2 : w.re ≤ 2) :
    ‖mellin (fun x ↦ (ν x : ℂ)) w‖ ≤ 5 * A' * ‖w‖⁻¹ := by
  have := mellin_nu_deriv_le diffν suppν hA' hw0 hw2; linarith
-- 4. the integral 2/η -> 3/η
example {η : ℝ} (hη : 0 < η) : ∫ t : ℝ, (1 + |t|) ^ (-(1 + η)) = 3 / η := by
  rw [integral_one_add_abs_rpow hη]
-- 5. bump sup 7/4 -> 3/2
example (x : ℝ) : |nuB x| ≤ 3 / 2 := by
  have := nuB_le x; linarith
-- 6. bump derivative 13440 -> 13439
example (x : ℝ) : |deriv nuB x| ≤ 13439 := by
  have := deriv_nuB_le x; linarith
-- 7. Mertens exponent b + ε -> b + ε/2
example {b : ℝ} (hH : ZeroFreeRight b) (hb₀ : 1 / 2 ≤ b) (hb₁ : b < 1) {ε : ℝ} (hε : 0 < ε)
    (hε1 : ε ≤ 1 - b) (n : ℕ) (hn : 1 ≤ n) :
    ‖∑ k ∈ Finset.Icc 1 n, (μ k : ℂ)‖ ≤ Cmertens b ε * (n : ℝ) ^ (b + ε / 2) :=
  mertens_explicit hH hb₀ hb₁ hε hε1 n hn
-- 8. no zero-free hypothesis
example {b : ℝ} (hb₀ : 1 / 2 ≤ b) (hb₁ : b < 1) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1 - b) (n : ℕ)
    (hn : 1 ≤ n) : ‖∑ k ∈ Finset.Icc 1 n, (μ k : ℂ)‖ ≤ Cmertens b ε * (n : ℝ) ^ (b + ε) :=
  mertens_explicit (by assumption) hb₀ hb₁ hε hε1 n hn
-- 9. ε up to 2(1 − b)
example {b : ℝ} (hH : ZeroFreeRight b) (hb₀ : 1 / 2 ≤ b) (hb₁ : b < 1) {ε : ℝ} (hε : 0 < ε)
    (hε1 : ε ≤ 2 * (1 - b)) (n : ℕ) (hn : 1 ≤ n) :
    ‖∑ k ∈ Finset.Icc 1 n, (μ k : ℂ)‖ ≤ Cmertens b ε * (n : ℝ) ^ (b + ε) :=
  mertens_explicit hH hb₀ hb₁ hε hε1 n hn
-- 10. the 7/8 instance at 3/4
example (H : LeanClassics.QuasiRH.OAIQuasiRH) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1 / 8) (n : ℕ) (hn : 1 ≤ n) :
    ‖∑ k ∈ Finset.Icc 1 n, (μ k : ℂ)‖ ≤ Cmertens (3 / 4) ε * (n : ℝ) ^ ((3 / 4 : ℝ) + ε) :=
  mertens_explicit_oai H hε hε1 n hn
-- Positive controls (MUST be accepted): the true statements, retyped.
example {b : ℝ} (hH : ZeroFreeRight b) (hb₀ : 1 / 2 ≤ b) (hb₁ : b < 1) {ε : ℝ} (hε : 0 < ε)
    (hε1 : ε ≤ 1 - b) (n : ℕ) (hn : 1 ≤ n) :
    ‖∑ k ∈ Finset.Icc 1 n, (μ k : ℂ)‖ ≤ Cmertens b ε * (n : ℝ) ^ (b + ε) :=
  mertens_explicit hH hb₀ hb₁ hε hε1 n hn
example (H : LeanClassics.QuasiRH.OAIQuasiRH) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1 / 8) (n : ℕ) (hn : 1 ≤ n) :
    ‖∑ k ∈ Finset.Icc 1 n, (μ k : ℂ)‖ ≤ Cmertens (7 / 8) ε * (n : ℝ) ^ ((7 / 8 : ℝ) + ε) :=
  mertens_explicit_oai H hε hε1 n hn
example (x : ℝ) : |deriv nuB x| ≤ 13440 := deriv_nuB_le x
example {η : ℝ} (hη : 0 < η) : ∫ t : ℝ, (1 + |t|) ^ (-(1 + η)) = 2 / η := integral_one_add_abs_rpow hη
example : Cmertens (7 / 8) (1 / 8) = Kphi (7 / 8) (1 / 8 / 8) (1 / 8 / 4) (7 / 4) 13440 / (Real.pi * (1 / 8 / 4)) +
    3 * Real.log 2 + 1 := rfl
