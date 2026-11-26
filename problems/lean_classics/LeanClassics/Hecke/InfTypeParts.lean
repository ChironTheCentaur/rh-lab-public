import LeanClassics.Hecke.InfType

/-!
# H-23 rung 2: the bounded-type class `C_ℓ` and the Part I / Part II split of the gap

Rung 1 (`LeanClassics.Hecke.InfType`) took the whole extension as one hypothesis `GapNonExceptional e`. The
readings behind this rung (: REVIEW3-6, REFLECTION_K, PARTI_MARGINS,
FINAL_PASS with its section-5 errata, SECOND_A-D, THIRD_ORIENT) locate the gap more exactly:

* `β_*` must be taken over the class `C_ℓ` of characters of infinity type in `{0, ℓ, -ℓ}` (`InClass ℓ`), never over
  all types: the detector family `X_u'` and every auxiliary L-function stay inside it, and the margins of Part I are
  independent of the type only over a bounded set of types;
* Part I (the 11/12 bound) is run over `C_ℓ` with no input bound (`GapPartI ℓ`);
* Part II (11/12 ⇒ 7/8) consumes the Part I bound over the whole class and concludes for every target of the class
  whose infinity type is not the exceptional `+1` (the type where the k-derivative cubic reflection has `k = 0`)
  (`GapPartII ℓ`). The type `+1` targets are reached by conjugation, which preserves `C_ℓ`.

What this file proves (no new analysis, no `sorry`): `C_ℓ` is closed under conjugation; Part I and Part II give
`ZeroFreeAbove (7/8)` for every member of `C_ℓ` (`sevenEighths_class`); the two Props for every `ℓ` give rung 1's
hypothesis `GapNonExceptional 1` (`gapNonExceptional_of_parts`) and so `ZeroFreeAbove (7/8)` for every character
(`sevenEighths_allTypes_of_parts`).

What the Props stand for (not proved here; reading-level only, see FINAL_PASS s.4-5 for the 37+ text repairs):
`GapPartI ℓ` = Hecke's functional equation and strip growth for angular characters (type `ℓ` Gamma factor), the
completed cubic reflection with `k = |1 - ℓ'|` derivatives (both `∂_z̄^k` and `∂_z^k` variants, constant
`(-i)^k/81`, kernel `R_k`), the restricted detector `X_u'` with `4|T̂|` labels (the wider label set
`Θ' × {±1}` FAILS for `|ℓ| = 1`), and the 11/12 bootstrap over `C_ℓ`. `GapPartII ℓ` = the marked reflection with
phase `ᾱ(c)^{2k}`, the marked inverse moment with `ν = ν_ang · ν_fin`, the fourth moment with `Θ = ⟨F, ν⟩`, and the
7/8 bootstrap, with the target run in its type `≠ +1` orientation. `ZeroFreeAbove` is vacuous where no continuation
exists (rung 1, gap G1); this rung does not change that.
-/

namespace HeckeInfType

/-- The bounded-infinity-type class `C_ℓ`: infinity type `0`, `ℓ` or `-ℓ`. -/
def InClass (ℓ : ℤ) (χ : AngChar) : Prop := χ.ell = 0 ∨ χ.ell = ℓ ∨ χ.ell = -ℓ

/-- `C_ℓ` is closed under conjugation (types `ℓ ↔ -ℓ`). -/
lemma InClass.conjChar {ℓ : ℤ} {χ : AngChar} (h : InClass ℓ χ) : InClass ℓ (conjChar χ) := by
  unfold InClass at *
  show -χ.ell = 0 ∨ -χ.ell = ℓ ∨ -χ.ell = -ℓ
  omega

/-- Every character lies in the class of its own type. -/
lemma inClass_self (χ : AngChar) : InClass χ.ell χ := Or.inr (Or.inl rfl)

/-- `β_*(ℓ) ≤ b`: every member of `C_ℓ` is zero-free above `b`. -/
def ClassZeroFree (ℓ : ℤ) (b : ℝ) : Prop := ∀ χ : AngChar, InClass ℓ χ → ZeroFreeAbove b χ

/-- **Gap, Part I.** The 11/12 bound over the class `C_ℓ` (no input bound). -/
def GapPartI (ℓ : ℤ) : Prop := ClassZeroFree ℓ (11 / 12)

/-- **Gap, Part II.** From the 11/12 bound over `C_ℓ`, the 7/8 bound for every member of `C_ℓ` of type `≠ +1`. -/
def GapPartII (ℓ : ℤ) : Prop :=
  ClassZeroFree ℓ (11 / 12) → ∀ χ : AngChar, InClass ℓ χ → χ.ell ≠ 1 → ZeroFreeAbove (7 / 8) χ

/-- Part I and Part II give the 7/8 bound for every member of `C_ℓ`, the exceptional type `+1` by conjugation. -/
theorem sevenEighths_class {ℓ : ℤ} (h1 : GapPartI ℓ) (h2 : GapPartII ℓ) :
    ClassZeroFree ℓ (7 / 8) := by
  intro χ hχ
  by_cases he : χ.ell = 1
  · apply zeroFreeAbove_of_conj
    apply h2 h1 _ hχ.conjChar
    show -χ.ell ≠ 1
    omega
  · exact h2 h1 χ hχ he

/-- The two Props for every `ℓ` give rung 1's hypothesis, with exceptional type `+1`. -/
theorem gapNonExceptional_of_parts (h1 : ∀ ℓ, GapPartI ℓ) (h2 : ∀ ℓ, GapPartII ℓ) :
    GapNonExceptional 1 :=
  fun χ _ => sevenEighths_class (h1 χ.ell) (h2 χ.ell) χ (inClass_self χ)

/-- **Conditional 7/8 for every infinity type, from the two parts.** -/
theorem sevenEighths_allTypes_of_parts (h1 : ∀ ℓ, GapPartI ℓ) (h2 : ∀ ℓ, GapPartII ℓ) (χ : AngChar) :
    ZeroFreeAbove (7 / 8) χ :=
  sevenEighths_allTypes one_ne_zero (gapNonExceptional_of_parts h1 h2) χ

end HeckeInfType
