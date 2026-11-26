import LeanClassics.Hecke.Bridge

/-!
# Hecke characters of `ℚ(ζ₃)` of every infinity type: statement and the orientation reduction

Ledger item H-23 (`problems/hecke_infinite_type/notes.md`). OpenAI's 7/8 theorem is stated for
finite-order Hecke characters of `K = ℚ(ζ₃)`. This file states the extension to unitary Hecke characters of
every infinity type `ℓ`, on elements: `χ(z) = χ_f(z mod 𝔪) · (φ z / |φ z|)^ℓ`, and proves the parts of the
reduction that need no new analysis.

* `AngChar`: a residue character `χ_f` modulo `𝔪`, an exponent `ℓ : ℤ` and a complex embedding `φ`, with
  `χ_f(u) · (φ u / |φ u|)^ℓ = 1` for every unit `u` (so the coefficient is a function of the ideal).
* `series χ s = (1/6) ∑_{z ≠ 0} χ(z) |φ z|^(−2s)`, the Hecke L-series, and its convergence for `Re s > 1`.
* `ZeroFreeAbove b χ`: every function differentiable on `ℂ ∖ {0, 1}` that equals `series χ` on `Re s > 1` has
  no zero with `Re s > b`, `s ≠ 1`. For `ℓ ≠ 0` the existence of such a continuation is NOT proved here (gap G1
  below); without one, the statement holds vacuously, and this file says so rather than hiding it.
* `conj χ` (`χ_f` conjugated, `ℓ ↦ −ℓ`) has `series (conj χ) (conj s) = conj (series χ s)`, so
  `ZeroFreeAbove b (conj χ) → ZeroFreeAbove b χ` (`zeroFreeAbove_of_conj`).
* `zeroFreeAbove_all_of_ne`: for any single exceptional exponent `e ≠ 0`, zero-freeness for every character with
  `ℓ ≠ e` gives it for every character. This is the orientation step of the notes (row 6): the k-derivative
  reflection fails at exactly one infinity type (where the target cancels the angular factor of the cubic
  theta coefficients), and its conjugate is not exceptional.
* `zeroFreeAbove_ofOAI`: OpenAI's statement (taken as a hypothesis, verbatim as in `HeckeBridge`) gives
  `ZeroFreeAbove (7/8)` for the `ℓ = 0` characters built from OpenAI's `Character`.

Gaps, stated as the single `Prop` hypothesis of `sevenEighths_allTypes` (never `sorry`):
G1 continuation, functional equation and growth for `ℓ ≠ 0` (notes rows 2, 9, 10); G2 the completed cubic
reflection with `k = |1 − ℓ|` derivatives (row 5); G3 re-running the 7/8 chain over the extended family (rows 1,
3, 4, 8), with the detector restricted to the row-6 family, `β_*` redefined over a bounded-infinity-type class and
the 11/12 Part I re-run for it (second reading, notes section 00). Together they are `GapNonExceptional e`.
-/

namespace HeckeInfType

open OAI.SevenEighths.HeckeFamily HeckeBridge Complex
open scoped ComplexConjugate

noncomputable section

/-- The angle `φ z / |φ z|` of an element under a complex embedding (`0` at `z = 0`). -/
def angle (φ : K →+* ℂ) (z : O) : ℂ := φ z / ((‖φ z‖ : ℝ) : ℂ)

lemma norm_angle (φ : K →+* ℂ) {z : O} (hz : z ≠ 0) : ‖angle φ z‖ = 1 := by
  have h : φ (z : K) ≠ 0 := by
    rw [map_ne_zero]
    exact_mod_cast hz
  rw [angle, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_norm, div_self (norm_ne_zero_iff.mpr h)]

/-- A unitary Hecke character of `ℚ(ζ₃)` of infinity type `ell`, presented on elements. -/
structure AngChar where
  modulus : Ideal O
  residue : MulChar (O ⧸ modulus) ℂ
  ell : ℤ
  emb : K →+* ℂ
  unit_trivial : ∀ u : Oˣ,
    residue (Ideal.Quotient.mk modulus (u : O)) * angle emb (u : O) ^ ell = 1

open scoped Classical in
/-- The coefficient `χ(z) = χ_f(z) · angle(z)^ℓ` of a nonzero element, and `0` at `z = 0`. -/
def coeff (χ : AngChar) (z : O) : ℂ :=
  if z = 0 then 0 else χ.residue (Ideal.Quotient.mk χ.modulus z) * angle χ.emb z ^ χ.ell

lemma conj_eq_inv_of_norm_eq_one {a : ℂ} (ha : ‖a‖ = 1) : conj a = a⁻¹ := by
  rw [Complex.inv_def, Complex.normSq_eq_norm_sq, ha]
  simp

open scoped Classical in
/-- The summand of the Hecke L-series, with the `1/6` for the six units. -/
def term (χ : AngChar) (s : ℂ) (z : O) : ℂ :=
  (if z = 0 then 0 else coeff χ z * ((‖χ.emb z‖ ^ 2 : ℝ) : ℂ) ^ (-s)) / 6

/-- The Hecke L-series `(1/6) ∑_{z ≠ 0} χ(z) |φ z|^(−2s)`. -/
def series (χ : AngChar) (s : ℂ) : ℂ := ∑' z, term χ s z

/-- Every function differentiable on `ℂ ∖ {0, 1}` that equals the series on `Re s > 1` is zero-free on
`Re s > b`, `s ≠ 1`. Vacuous if no such continuation exists (not proved here for `ℓ ≠ 0`: gap G1). -/
def ZeroFreeAbove (b : ℝ) (χ : AngChar) : Prop :=
  ∀ G : ℂ → ℂ, DifferentiableOn ℂ G ({0, 1} : Set ℂ)ᶜ →
    (∀ s : ℂ, 1 < s.re → G s = series χ s) →
    ∀ s : ℂ, b < s.re → s ≠ 1 → G s ≠ 0

/-! ## Conjugation -/

/-- The conjugate character: `χ_f` conjugated, infinity type negated, same embedding. -/
def conjChar (χ : AngChar) : AngChar where
  modulus := χ.modulus
  residue := χ.residue.ringHomComp (starRingEnd ℂ)
  ell := -χ.ell
  emb := χ.emb
  unit_trivial u := by
    have h := χ.unit_trivial u
    have hu : (u : O) ≠ 0 := u.ne_zero
    have ha : ‖angle χ.emb (u : O)‖ = 1 := norm_angle χ.emb hu
    have hinv : angle χ.emb (u : O) ^ (-χ.ell) = conj (angle χ.emb (u : O) ^ χ.ell) := by
      rw [map_zpow₀, conj_eq_inv_of_norm_eq_one ha, inv_zpow']
    rw [MulChar.ringHomComp_apply, hinv, ← map_mul, h, map_one]

lemma coeff_conjChar (χ : AngChar) (z : O) : coeff (conjChar χ) z = conj (coeff χ z) := by
  unfold coeff
  split_ifs with hz
  · simp
  · have ha : ‖angle χ.emb z‖ = 1 := norm_angle χ.emb hz
    have hinv : angle χ.emb z ^ (-χ.ell) = conj (angle χ.emb z ^ χ.ell) := by
      rw [map_zpow₀, conj_eq_inv_of_norm_eq_one ha, inv_zpow']
    simp only [conjChar, map_mul, hinv]
    rfl

lemma ofReal_cpow_conj {r : ℝ} (hr : 0 ≤ r) (s : ℂ) :
    ((r : ℂ) ^ (-conj s)) = conj ((r : ℂ) ^ (-s)) := by
  rw [← map_neg, Complex.cpow_conj]
  · simp
  · rw [Complex.arg_ofReal_of_nonneg hr]; exact Real.pi_pos.ne

lemma term_conjChar (χ : AngChar) (s : ℂ) (z : O) :
    term (conjChar χ) (conj s) z = conj (term χ s z) := by
  unfold term
  split_ifs with hz
  · simp
  · rw [map_div₀, map_mul, coeff_conjChar, ofReal_cpow_conj (by positivity)]
    simp [conjChar, map_ofNat]

lemma series_conjChar (χ : AngChar) (s : ℂ) :
    series (conjChar χ) (conj s) = conj (series χ s) := by
  simp only [series, term_conjChar]
  exact (Complex.conj_tsum _).symm

/-- **Orientation.** Zero-freeness of the conjugate character gives it for the character. -/
theorem zeroFreeAbove_of_conj {b : ℝ} {χ : AngChar} (h : ZeroFreeAbove b (conjChar χ)) :
    ZeroFreeAbove b χ := by
  intro G hG hGs s hs hs1
  set G' : ℂ → ℂ := fun w => conj (G (conj w)) with hG'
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
  have hG'd : DifferentiableOn ℂ G' ({0, 1} : Set ℂ)ᶜ := by
    intro w hw
    have hcw : conj w ∈ ({0, 1} : Set ℂ)ᶜ := (hdom w).mp hw
    have hd : DifferentiableAt ℂ G (conj w) :=
      (hG _ hcw).differentiableAt (hopen.mem_nhds hcw)
    have := hd.conj_conj
    rw [Complex.conj_conj] at this
    exact this.differentiableWithinAt
  have hG's : ∀ w : ℂ, 1 < w.re → G' w = series (conjChar χ) w := by
    intro w hw
    have hcw : 1 < (conj w).re := by simpa using hw
    show conj (G (conj w)) = _
    rw [hGs _ hcw, ← series_conjChar, Complex.conj_conj]
  have hcs : b < (conj s).re := by simpa using hs
  have hcs1 : conj s ≠ 1 := by
    intro h1; apply hs1; simpa using congrArg conj h1
  have := h G' hG'd hG's (conj s) hcs hcs1
  intro h0
  apply this
  simp [hG', h0]

/-- **The orientation reduction (notes row 6).** If one infinity type `e ≠ 0` is exceptional, zero-freeness
for every character of any other type gives it for every character: for `ℓ = e` pass to the conjugate, whose type
`−e` is not `e`. -/
theorem zeroFreeAbove_all_of_ne {b : ℝ} {e : ℤ} (he : e ≠ 0)
    (H : ∀ χ : AngChar, χ.ell ≠ e → ZeroFreeAbove b χ) (χ : AngChar) : ZeroFreeAbove b χ := by
  by_cases hχ : χ.ell = e
  · apply zeroFreeAbove_of_conj
    apply H
    show -χ.ell ≠ e
    omega
  · exact H χ hχ

/-! ## The finite-order sub-family: OpenAI's characters -/

/-- OpenAI's finite-order character as an `AngChar` of infinity type `0`, for a chosen embedding. -/
def ofOAI (χ : Character) (φ : K →+* ℂ) : AngChar where
  modulus := χ.modulus
  residue := χ.residue
  ell := 0
  emb := φ
  unit_trivial u := by simpa using χ.unit_trivial u

open scoped Classical in
lemma term_ofOAI (χ : Character) (φ : K →+* ℂ) (s : ℂ) (z : O) :
    term (ofOAI χ φ) s z =
      (if z = 0 then 0 else elementCoeff χ z * ((‖φ z‖ ^ 2 : ℝ) : ℂ) ^ (-s)) / 6 := by
  unfold term coeff
  split_ifs with hz
  · simp
  · simp only [ofOAI, elementCoeff, zpow_zero, mul_one]
    rfl

/-- OpenAI's 7/8 statement (the hypothesis `H`, verbatim as in `HeckeBridge.continuation_ne_zero_of_oai`) gives
`ZeroFreeAbove (7/8)` for every infinity-type-0 character built from OpenAI's `Character`. -/
theorem zeroFreeAbove_ofOAI
    (H : ∀ (χ : Character) {s : ℂ}, (7 / 8 : ℝ) < s.re → ¬ (χ.residue = 1 ∧ s = 1) →
      LFunction χ s ≠ 0)
    (χ : Character) (φ : K →+* ℂ) : ZeroFreeAbove (7 / 8) (ofOAI χ φ) := by
  intro G hG hGs s hs hs1
  refine continuation_ne_zero_of_oai H χ φ hG (fun w hw => ?_) hs hs1
  have h := hasSum_LFunction χ φ hw
  have hser : series (ofOAI χ φ) w = LFunction χ w := by
    simp only [series, term_ofOAI]
    exact h.tsum_eq
  rw [hGs w hw, hser]
  exact h

/-! ## The conditional theorem -/

/-- The gaps G1-G3 of the notes, as one hypothesis: the 7/8 argument runs for every character whose infinity type
is not the exceptional one `e`. -/
def GapNonExceptional (e : ℤ) : Prop := ∀ χ : AngChar, χ.ell ≠ e → ZeroFreeAbove (7 / 8) χ

/-- **Conditional 7/8 for every infinity type.** Given the gaps for the non-exceptional types, every unitary Hecke
character of `ℚ(ζ₃)` satisfies `ZeroFreeAbove (7/8)`. -/
theorem sevenEighths_allTypes {e : ℤ} (he : e ≠ 0) (hgap : GapNonExceptional e) (χ : AngChar) :
    ZeroFreeAbove (7 / 8) χ :=
  zeroFreeAbove_all_of_ne he hgap χ

end

end HeckeInfType
