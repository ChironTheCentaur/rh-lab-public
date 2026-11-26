import LeanClassics.Hecke.InfType
-- Control for HeckeInfType: every example before "Positive controls" MUST fail (lines pinned in
-- controls/plant_hecke_inftype.sh); the positive controls after it MUST NOT.
open HeckeInfType OAI.SevenEighths.HeckeFamily
open scoped ComplexConjugate

-- 1. exceptional type e = 0 (conjugation cannot leave type 0)
example (hgap : GapNonExceptional 0) (χ : AngChar) : ZeroFreeAbove (7 / 8) χ := sevenEighths_allTypes (by decide) hgap χ
-- 2. conjugation without conjugating s
example (χ : AngChar) (s : ℂ) : series (conjChar χ) s = conj (series χ s) := series_conjChar χ s
-- 3. orientation used in the wrong direction
example (b : ℝ) (χ : AngChar) (h : ZeroFreeAbove b χ) : ZeroFreeAbove b (conjChar χ) := zeroFreeAbove_of_conj h
-- 4. OpenAI's statement claimed to give 3/4
example (H : ∀ (χ : Character) {s : ℂ}, (7 / 8 : ℝ) < s.re → ¬ (χ.residue = 1 ∧ s = 1) → LFunction χ s ≠ 0) (χ : Character) (φ : K →+* ℂ) : ZeroFreeAbove (3 / 4) (ofOAI χ φ) := zeroFreeAbove_ofOAI H χ φ
-- 5. OpenAI's characters given infinity type 1
example (χ : Character) (φ : K →+* ℂ) : (ofOAI χ φ).ell = 1 := rfl
-- 6. the conditional theorem claimed at 1/2
example (hgap : GapNonExceptional 1) (χ : AngChar) : ZeroFreeAbove (1 / 2) χ := sevenEighths_allTypes (by decide) hgap χ
-- 7. conjugate type claimed equal to the type
example (χ : AngChar) : (conjChar χ).ell = χ.ell := rfl

-- Positive controls (retyped true statements; MUST be accepted)
example (hgap : GapNonExceptional 1) (χ : AngChar) : ZeroFreeAbove (7 / 8) χ := sevenEighths_allTypes (by decide) hgap χ
example (χ : AngChar) (s : ℂ) : series (conjChar χ) (conj s) = conj (series χ s) := series_conjChar χ s
example (b : ℝ) (χ : AngChar) (h : ZeroFreeAbove b (conjChar χ)) : ZeroFreeAbove b χ := zeroFreeAbove_of_conj h
example (χ : AngChar) : (conjChar χ).ell = -χ.ell := rfl
