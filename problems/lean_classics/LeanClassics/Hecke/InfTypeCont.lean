import LeanClassics.Hecke.InfTypeSeries

/-!
# H-23 rung 4a: the continuation for infinity type 0, for modulus 0, and under conjugation

Rung 3 (`LeanClassics.Hecke.InfTypeSeries`) named the remaining part of gap G1 as `HasContinuation χ`. This file
discharges it, with no hypothesis, in three cases that need no new analysis:

* `hasContinuation_of_conj`: a continuation for `conjChar χ` gives one for `χ` (`w ↦ conj (G (conj w))`), so the
  infinity type `-ℓ` follows from `ℓ`;
* `hasContinuation_of_modulus_eq_bot`: for modulus `0` the residue character vanishes off the six units, where
  `|φ z| = 1`, so `series χ` is constant;
* `hasContinuation_of_ell_eq_zero`: for infinity type `0` and modulus `𝔪 ≠ 0`, `χ` is one of OpenAI's finite-order
  characters (period `N(𝔪)`, which lies in `𝔪`), and `HeckeBridge.hasSum_LFunction` with
  `HeckeBridge.differentiableAt_LFunction` gives the continuation (`LFunction`, built from Mathlib's Hurwitz kernels).

Together: `hasContinuation_of_ell_eq_zero'` (every infinity-type-0 character). The type `±1` case is rung 4b-4d.
-/

namespace HeckeInfType

open OAI.SevenEighths.HeckeFamily HeckeBridge Complex Set
open scoped ComplexConjugate

noncomputable section

/-! ## Conjugation -/

/-- A continuation of the conjugate character's series gives one of the character's own. -/
theorem isContinuation_of_conj {χ : AngChar} {G : ℂ → ℂ} (h : IsContinuation (conjChar χ) G) :
    IsContinuation χ (fun w => conj (G (conj w))) := by
  have hdom : ∀ w : ℂ, w ∈ ({0, 1} : Set ℂ)ᶜ ↔ conj w ∈ ({0, 1} : Set ℂ)ᶜ := by
    intro w
    simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro hw (h0 | h1)
      · exact hw (Or.inl (by simpa using congrArg conj h0))
      · exact hw (Or.inr (by simpa using congrArg conj h1))
    · rintro hw (h0 | h1)
      · exact hw (Or.inl (by simp [h0]))
      · exact hw (Or.inr (by simp [h1]))
  have hopen : IsOpen (({0, 1} : Set ℂ)ᶜ) := (Set.toFinite _).isClosed.isOpen_compl
  refine ⟨fun w hw => ?_, fun w hw => ?_⟩
  · have hcw : conj w ∈ ({0, 1} : Set ℂ)ᶜ := (hdom w).mp hw
    have hd : DifferentiableAt ℂ G (conj w) := (h.1 _ hcw).differentiableAt (hopen.mem_nhds hcw)
    have := hd.conj_conj
    rw [Complex.conj_conj] at this
    exact this.differentiableWithinAt
  · have hcw : 1 < (conj w).re := by simpa using hw
    show conj (G (conj w)) = _
    rw [h.2 _ hcw, series_conjChar, Complex.conj_conj]

theorem hasContinuation_of_conj {χ : AngChar} (h : HasContinuation (conjChar χ)) : HasContinuation χ :=
  let ⟨G, hG⟩ := h
  ⟨_, isContinuation_of_conj hG⟩

/-! ## Modulus `0` -/

/-- A unit of `O` has `|φ u|² = 1`. -/
lemma normSq_emb_unit (φ : K →+* ℂ) (u : Oˣ) : ‖φ (u : O)‖ ^ 2 = 1 := by
  have h1 := one_le_normSq_emb φ u.ne_zero
  have h2 := one_le_normSq_emb φ (u⁻¹ : Oˣ).ne_zero
  have hprod : ‖φ (u : O)‖ ^ 2 * ‖φ ((u⁻¹ : Oˣ) : O)‖ ^ 2 = 1 := by
    rw [← mul_pow, ← norm_mul, ← map_mul]
    have : ((u : O) : K) * (((u⁻¹ : Oˣ) : O) : K) = 1 := by
      have h := congrArg (fun x : O => (x : K)) (Units.mul_inv u)
      simpa using h
    rw [this, map_one, norm_one, one_pow]
  nlinarith

/-- For modulus `0`, a nonzero coefficient sits at a unit. -/
lemma isUnit_of_coeff_ne_zero {χ : AngChar} (hm : χ.modulus = ⊥) {z : O} (hz : coeff χ z ≠ 0) : IsUnit z := by
  by_contra hu
  apply hz
  unfold coeff
  split_ifs with h0
  · rfl
  have hn : ¬ IsUnit (Ideal.Quotient.mk χ.modulus z) := by
    intro h
    apply hu
    have hinj : Function.Injective (Ideal.Quotient.mk χ.modulus) := by
      rw [injective_iff_map_eq_zero]
      intro x hx
      rw [Ideal.Quotient.eq_zero_iff_mem, hm, Ideal.mem_bot] at hx
      exact hx
    let e : O ≃+* O ⧸ χ.modulus := RingEquiv.ofBijective _ ⟨hinj, Ideal.Quotient.mk_surjective⟩
    have h' := h.map e.symm
    rwa [show e.symm (Ideal.Quotient.mk χ.modulus z) = z from e.symm_apply_apply z] at h'
  rw [χ.residue.map_nonunit hn, zero_mul]

/-- For modulus `0` each term is independent of `s`. -/
lemma term_eq_of_modulus_eq_bot {χ : AngChar} (hm : χ.modulus = ⊥) (s t : ℂ) (z : O) :
    term χ s z = term χ t z := by
  unfold term
  split_ifs with hz
  · rfl
  by_cases hc : coeff χ z = 0
  · simp [hc]
  obtain ⟨u, rfl⟩ := isUnit_of_coeff_ne_zero hm hc
  rw [normSq_emb_unit]
  simp

/-- **Modulus `0`.** The series is constant, so it is its own continuation. -/
theorem hasContinuation_of_modulus_eq_bot {χ : AngChar} (hm : χ.modulus = ⊥) : HasContinuation χ :=
  ⟨fun _ => series χ 2, differentiableOn_const _, fun s _ => by
    simp only [series]
    exact tsum_congr (fun z => term_eq_of_modulus_eq_bot hm 2 s z)⟩

/-! ## Infinity type `0`: OpenAI's characters -/

/-- An infinity-type-`0` character with modulus `𝔪 ≠ 0`, as one of OpenAI's characters of period `N(𝔪)`. -/
def toOAI (χ : AngChar) (hℓ : χ.ell = 0) (hm : χ.modulus ≠ ⊥) : Character where
  modulus := χ.modulus
  modulus_ne_bot := hm
  residue := χ.residue
  unit_trivial u := by simpa [hℓ] using χ.unit_trivial u
  period := Ideal.absNorm χ.modulus
  period_pos := Nat.pos_of_ne_zero (fun h => hm (Ideal.absNorm_eq_zero_iff.mp h))
  period_mem := Ideal.absNorm_mem χ.modulus

open scoped Classical in
lemma term_eq_toOAI (χ : AngChar) (hℓ : χ.ell = 0) (hm : χ.modulus ≠ ⊥) (s : ℂ) (z : O) :
    term χ s z = (if z = 0 then 0 else
      elementCoeff (toOAI χ hℓ hm) z * ((‖χ.emb z‖ ^ 2 : ℝ) : ℂ) ^ (-s)) / 6 := by
  unfold term coeff
  split_ifs with hz
  · rfl
  · rw [hℓ, zpow_zero, mul_one]
    rfl

/-- **Infinity type `0`, modulus `≠ 0`.** OpenAI's `LFunction` is the continuation. -/
theorem hasContinuation_of_ell_eq_zero {χ : AngChar} (hℓ : χ.ell = 0) (hm : χ.modulus ≠ ⊥) :
    HasContinuation χ := by
  refine ⟨LFunction (toOAI χ hℓ hm), fun s hs => ?_, fun s hs => ?_⟩
  · simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or] at hs
    exact (differentiableAt_LFunction _ hs.1 hs.2).differentiableWithinAt
  · have h := hasSum_LFunction (toOAI χ hℓ hm) χ.emb hs
    rw [series, tsum_congr (term_eq_toOAI χ hℓ hm s)]
    exact h.tsum_eq.symm

/-- **Every infinity-type-`0` character has a continuation.** -/
theorem hasContinuation_of_ell_eq_zero' {χ : AngChar} (hℓ : χ.ell = 0) : HasContinuation χ := by
  by_cases hm : χ.modulus = ⊥
  · exact hasContinuation_of_modulus_eq_bot hm
  · exact hasContinuation_of_ell_eq_zero hℓ hm

end

end HeckeInfType
