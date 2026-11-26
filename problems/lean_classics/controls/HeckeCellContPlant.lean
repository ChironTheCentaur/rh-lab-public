import LeanClassics.Hecke.CellCont
open HeckeInfType Complex OAI.SevenEighths.HeckeFamily HeckeBridge
-- Planted control for H-23 rung 5e: the four wrong statements must be rejected (errors at lines 7, 10, 13, 16);
-- the four retyped true statements after them must be accepted.
-- wrong shift: the series at s - l instead of s - l/2
example (χ : AngChar) {l : ℕ} (hℓ : χ.ell = l) (s : ℂ) {z : O} (hz : z ≠ 0) : Complex.Gamma s * (χ.residue (Ideal.Quotient.mk χ.modulus z) * χ.emb z ^ l) / ((Real.pi * ‖χ.emb z‖ ^ 2 : ℝ) : ℂ) ^ s = 6 * Complex.Gamma s * (Real.pi : ℂ) ^ (-s) * term χ (s - l) z :=
  mellin_term_eqL χ hℓ s hz
-- wrong root: sqrt 2
example (φ : K →+* ℂ) : ∃ σ : ℤ, (σ = 1 ∨ σ = -1) ∧ 2 * φ ((omega : O) : K) + 1 = σ * (I * Real.sqrt 2) :=
  two_emb_omega_add_one φ
-- wrong pair weight
example {N : ℕ} [NeZero N] (w : Fin N × Fin N → ℂ) (σ : ℤ) (l : ℕ) (hl : 1 ≤ l) : (pairL w σ l hl).k = l :=
  pairL_k w σ l hl
-- wrong orientation: the theta is the pair of -sigma
example (χ : AngChar) [NeZero (periodOf χ)] {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) (hσc : 2 * χ.emb ((omega : O) : K) + 1 = σ * (I * Real.sqrt 3)) (l : ℕ) (hl : 1 ≤ l) {x : ℝ} (hx : 0 < x) : HasSum (fun z : O => χ.residue (Ideal.Quotient.mk χ.modulus z) * χ.emb z ^ l * (Real.exp (-(Real.pi * ‖χ.emb z‖ ^ 2) * x) : ℂ)) ((pairL (gridWeight χ) (-σ) l hl).f x) :=
  hasSum_thetaL_O χ hσ hσc l hl hx
-- true statements, retyped
example (χ : AngChar) {l : ℕ} (hℓ : χ.ell = l) (s : ℂ) {z : O} (hz : z ≠ 0) : Complex.Gamma s * (χ.residue (Ideal.Quotient.mk χ.modulus z) * χ.emb z ^ l) / ((Real.pi * ‖χ.emb z‖ ^ 2 : ℝ) : ℂ) ^ s = 6 * Complex.Gamma s * (Real.pi : ℂ) ^ (-s) * term χ (s - l / 2) z :=
  mellin_term_eqL χ hℓ s hz
-- true
example (φ : K →+* ℂ) : ∃ σ : ℤ, (σ = 1 ∨ σ = -1) ∧ 2 * φ ((omega : O) : K) + 1 = σ * (I * Real.sqrt 3) :=
  two_emb_omega_add_one φ
-- true
example (χ : AngChar) : HasContinuation χ :=
  hasContinuation_all χ
-- true
example (h1 : ∀ ℓ, GapPartI ℓ) (h2 : ∀ ℓ, GapPartII ℓ) (χ : AngChar) : ∃ L : ℂ → ℂ, IsContinuation χ L ∧ (∀ s : ℂ, 1 < s.re → HasSum (term χ s) (L s)) ∧ (∀ G, IsContinuation χ G → Set.EqOn G L ({0, 1} : Set ℂ)ᶜ) ∧ (∀ s : ℂ, (7 / 8 : ℝ) < s.re → s ≠ 1 → L s ≠ 0) :=
  sevenEighths_of_parts h1 h2 χ
