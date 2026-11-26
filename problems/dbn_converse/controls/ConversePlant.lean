import DbnConverse
-- Control for Converse.lean: the lines marked FAIL must each fail; nothing else may.
open DeBruijnNewman DbnConverse

-- 1. strict Λ < 0 in place of Λ ≤ 0 in the iff
example : RiemannHypothesis ↔ deBruijnNewmanConstant < 0 := riemannHypothesis_iff_deBruijnNewmanConstant_le_zero -- FAIL
-- 2. Λ ≤ 1 in place of Λ ≤ 0
example (h : deBruijnNewmanConstant ≤ 1) : RiemannHypothesis := riemannHypothesis_of_deBruijnNewmanConstant_le_zero h -- FAIL
-- 3. the up-set reversed (a down-set): not what Pólya's theorem gives
example : ∀ s t : ℝ, t ∈ deBruijnNewmanSet → s ≤ t → s ∈ deBruijnNewmanSet := fun _ _ h hst => LaguerrePolya.mem_deBruijnNewmanSet_of_le h hst -- FAIL
-- 4. the iff with ¬RH
example : ¬ RiemannHypothesis ↔ deBruijnNewmanConstant ≤ 0 := riemannHypothesis_iff_deBruijnNewmanConstant_le_zero -- FAIL

-- Positive controls: the true statements, retyped, are accepted.
example : RiemannHypothesis ↔ deBruijnNewmanConstant ≤ 0 := riemannHypothesis_iff_deBruijnNewmanConstant_le_zero
example (h : deBruijnNewmanConstant ≤ 0) : RiemannHypothesis := riemannHypothesis_of_deBruijnNewmanConstant_le_zero h

-- De Bruijn's bound (Strip.lean, Bound.lean).
-- 5. Λ ≤ 1/4 in place of Λ ≤ 1/2
example : deBruijnNewmanConstant ≤ ((1 / 4 : ℝ) : EReal) := deBruijnNewmanConstant_le_half -- FAIL
-- 6. 1/4 in place of 1/2 in the set
example : (1 / 4 : ℝ) ∈ deBruijnNewmanSet := half_mem_deBruijnNewmanSet -- FAIL
-- 7. the strip shrinking by a in place of a²
example {a : ℝ} (ha : 0 < a) (k : ℕ) : ∀ w, G a k w = 0 → w.im = 0 ∨ w.im ^ 2 ≤ 1 - k * a := G_zeros ha k -- FAIL
-- 8. the averaging step with + in place of − in the second shift
example (a : ℝ) (k : ℕ) (z : ℂ) : G a (k + 1) z = (G a k (z + a * Complex.I) + G a k (z + a * Complex.I)) / 2 := G_succ a k z -- FAIL
-- 9. the strip lemma without the shift: D in place of D − a²
example {f : ℂ → ℂ} (hf : Differentiable ℂ f) (he : ∀ z, f (-z) = f z)
    (hr : ∀ z, f ((starRingEnd ℂ) z) = (starRingEnd ℂ) (f z)) {K ρ : ℝ} (hK : 0 < K) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hb : ∀ z, ‖f z‖ ≤ Real.exp (K * (1 + ‖z‖ ^ 2) ^ ρ)) (h0 : f 0 ≠ 0) {D a : ℝ} (ha : 0 < a)
    (hz : ∀ w, f w = 0 → w.im = 0 ∨ w.im ^ 2 ≤ D) (z : ℂ) (hz0 : f (z + a * Complex.I) + f (z - a * Complex.I) = 0) :
    z.im = 0 ∨ z.im ^ 2 ≤ D - 2 * a ^ 2 := strip_step hf he hr hK hρ0 hρ1 hb h0 ha hz z hz0 -- FAIL
-- positive controls
example : deBruijnNewmanConstant ≤ ((1 / 2 : ℝ) : EReal) := deBruijnNewmanConstant_le_half
example {t : ℝ} (ht : 1 / 2 ≤ t) : t ∈ deBruijnNewmanSet := mem_deBruijnNewmanSet_of_half_le ht

-- Newman's bound (NewmanSeries/Smooth/Cert, Newman.lean).
open DbnConverse.Newman in
-- 10. Λ = −∞ in place of Λ ≠ −∞
example : deBruijnNewmanConstant = ⊥ := deBruijnNewmanConstant_ne_bot -- FAIL
open DbnConverse.Newman in
-- 11. strict t > Λ in place of t ≥ Λ in the characterization
example : ∃ Λ : ℝ, deBruijnNewmanConstant = Λ ∧ Λ ≤ 1 / 2 ∧ ∀ t : ℝ, t ∈ deBruijnNewmanSet ↔ Λ < t := exists_deBruijnNewmanConstant_real -- FAIL
open DbnConverse.Newman in
-- 12. every H_t real-rooted (the negation of Newman's bound)
example : ∀ t : ℝ, t ∈ deBruijnNewmanSet := fun t => (exists_not_mem_deBruijnNewmanSet).elim fun _ h => h -- FAIL
open DbnConverse.Newman in
-- 13. the zero of Φ on the imaginary axis (Re w₀ = 0) in place of off it
example : ∃ w₀ : ℂ, Φc w₀ = 0 ∧ w₀.re = 0 ∧ |w₀.im| < Real.pi / 8 := exists_zero_Φc -- FAIL
open DbnConverse.Newman in
-- the numeric check discriminates: it is proved FALSE at a centre shifted by 1/100 (no zero within r)
example : certOKAt (cx + 1 / 100) cy = false := by decide +kernel
open DbnConverse.Newman in
-- positive: the certificate also holds at the conjugate centre (f(X̄) is the conjugate of f(X))
example : certOKAt cx (-cy) = true := by decide +kernel
open DbnConverse.Newman in
-- ... and FALSE at 1 + 5i (far from every zero)
example : certOKAt 1 5 = false := by decide +kernel
open DbnConverse.Newman in
-- 14. the certificate claimed at the shifted centre: must fail
example : certOKAt (cx + 1 / 100) cy = true := by decide +kernel -- FAIL
open DbnConverse.Newman in
-- positive controls
example : deBruijnNewmanConstant ≠ ⊥ := deBruijnNewmanConstant_ne_bot
open DbnConverse.Newman in
example : certOKAt cx cy = true := by decide +kernel
