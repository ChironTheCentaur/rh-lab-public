import LeanClassics.Hecke.InfTypeParts

/-!
# H-23 rung 3: the convergent half of gap G1, and a non-vacuous conditional theorem

Rungs 1-2 (`LeanClassics.Hecke.InfType`, `LeanClassics.Hecke.InfTypeParts`) state `ZeroFreeAbove b χ` as a
property of every continuation of `series χ`, and say plainly that it holds vacuously when no continuation exists
(gap G1: Hecke's continuation for infinity type `ℓ ≠ 0` is not proved in this repository). This rung separates G1
from the zero-free gaps and proves the parts of G1 that need no new analysis.

Proved here (no `sorry`, no new hypothesis):

* `norm_coeff_le_one`: `‖χ(z)‖ ≤ 1` for every `AngChar` (the residue character is unitary on units of `O / 𝔪`:
  for `𝔪 ≠ 0` because `O / 𝔪` is finite, for `𝔪 = 0` by the unit condition of `AngChar`).
* `summable_norm_term`: for `Re s > 1` the series `(1/6) ∑_{z ≠ 0} χ(z) |φ z|^(−2s)` converges absolutely, so
  `hasSum_series` holds; `differentiableOn_series`: `series χ` is holomorphic on `Re s > 1`.
* `eqOn_of_continuations`: two continuations agree on `ℂ ∖ {0, 1}` (identity theorem), so a continuation, when it
  exists, is unique, and `zeroFreeAbove_iff` reads `ZeroFreeAbove b χ` as a statement about that one function.

The remaining part of G1 is now a separate named hypothesis, `HasContinuation χ` (existence of a continuation to
`ℂ ∖ {0, 1}`; Hecke 1918/1920 on paper, not formalised here). `sevenEighths_continuation` combines it with rung 2's
two Props: under `∀ χ, HasContinuation χ`, `∀ ℓ, GapPartI ℓ` and `∀ ℓ, GapPartII ℓ`, every unitary Hecke character
of `ℚ(ζ₃)` has a continuation, it agrees with the convergent series on `Re s > 1`, it is the only one, and it has no
zero in `Re s > 7/8`, `s ≠ 1`. This is the non-vacuous form of rung 1's conclusion. No claim about `L(E, s)`.
-/

namespace HeckeInfType

open OAI.SevenEighths.HeckeFamily HeckeBridge Complex Set

noncomputable section

/-! ## The coefficients are bounded by 1 -/

/-- A unit of `O / 𝔪` has a residue value of norm `1`. -/
lemma norm_residue_of_isUnit (χ : AngChar) {a : O ⧸ χ.modulus} (ha : IsUnit a) : ‖χ.residue a‖ = 1 := by
  by_cases hm : χ.modulus = ⊥
  · -- `O / 0 ≅ O`: the unit lifts to a unit of `O`, where `AngChar.unit_trivial` fixes the value.
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective a
    have hinj : Function.Injective (Ideal.Quotient.mk χ.modulus) := by
      rw [injective_iff_map_eq_zero]
      intro x hx
      rw [Ideal.Quotient.eq_zero_iff_mem, hm, Ideal.mem_bot] at hx
      exact hx
    let e : O ≃+* O ⧸ χ.modulus := RingEquiv.ofBijective _ ⟨hinj, Ideal.Quotient.mk_surjective⟩
    have hy : IsUnit y := by
      have h := ha.map e.symm
      rwa [show e.symm (Ideal.Quotient.mk χ.modulus y) = y from e.symm_apply_apply y] at h
    have h := χ.unit_trivial hy.unit
    have hy0 : ((hy.unit : Oˣ) : O) ≠ 0 := hy.unit.ne_zero
    have hn := congrArg (‖·‖) h
    simp only [norm_mul, norm_zpow, norm_angle χ.emb hy0, one_zpow, mul_one, norm_one] at hn
    simpa using hn
  · -- `O / 𝔪` is finite, so the unit has finite order and its value is a root of unity.
    have : Finite (O ⧸ χ.modulus) := Ideal.finiteQuotientOfFreeOfNeBot χ.modulus hm
    have : Finite (O ⧸ χ.modulus)ˣ := instFiniteUnits
    obtain ⟨n, hn, hpow⟩ := (isOfFinOrder_of_finite ha.unit).exists_pow_eq_one
    have h1 : χ.residue a ^ n = 1 := by
      have := congrArg (fun u : (O ⧸ χ.modulus)ˣ => χ.residue (u : O ⧸ χ.modulus)) hpow
      simpa [Units.val_pow_eq_pow_val, map_pow] using this
    have h2 : ‖χ.residue a‖ ^ n = 1 := by rw [← norm_pow, h1, norm_one]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hn.ne').mp h2

/-- The residue character is bounded by `1`. -/
lemma norm_residue_le_one (χ : AngChar) (a : O ⧸ χ.modulus) : ‖χ.residue a‖ ≤ 1 := by
  by_cases ha : IsUnit a
  · exact (norm_residue_of_isUnit χ ha).le
  · rw [χ.residue.map_nonunit ha, norm_zero]; exact zero_le_one

/-- **`‖χ(z)‖ ≤ 1`** for every unitary Hecke character presented on elements. -/
lemma norm_coeff_le_one (χ : AngChar) (z : O) : ‖coeff χ z‖ ≤ 1 := by
  unfold coeff
  split_ifs with hz
  · simp
  · rw [norm_mul, norm_zpow, norm_angle χ.emb hz, one_zpow, mul_one]
    exact norm_residue_le_one χ _

/-! ## Absolute convergence for `Re s > 1` -/

/-- `|φ z|² = X² − XY + Y²` is at least `1` at a nonzero element. -/
lemma one_le_normSq_emb (φ : K →+* ℂ) {z : O} (hz : z ≠ 0) : 1 ≤ ‖φ z‖ ^ 2 := by
  obtain ⟨w, rfl⟩ := coordinateElement_bijective.2 z
  have hw : w ≠ 0 := fun h => hz ((coordinateElement_eq_zero_iff w).mpr h)
  rw [norm_sq_coordinateElement]
  exact_mod_cast normForm_pos hw

open scoped Classical in
/-- `∑_{z ≠ 0} (|φ z|²)^(−σ)` converges for `σ > 1`. -/
lemma summable_normSq_rpow (φ : K →+* ℂ) {σ : ℝ} (hσ : 1 < σ) :
    Summable fun z : O => if z = 0 then (0 : ℝ) else (‖φ z‖ ^ 2) ^ (-σ) := by
  let c : ℤ × ℤ → O := fun w => coordinateElement w.1 w.2
  have hc : Function.Bijective c := coordinateElement_bijective
  rw [← (Equiv.ofBijective c hc).summable_iff]
  let v : ℤ × ℤ → (Fin 2 → ℤ) := fun z => ![z.1, z.2]
  have hv : Function.Injective v := by
    intro z z' h
    have h0 := congr_fun h 0
    have h1 := congr_fun h 1
    simp only [v, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    exact Prod.ext h0 h1
  have hsum := ((EisensteinSeries.summable_one_div_norm_rpow (k := 2 * σ) (by linarith)).comp_injective
    hv).mul_left (2 ^ σ)
  refine hsum.of_nonneg_of_le (fun w => ?_) (fun w => ?_)
  · simp only [Function.comp_apply]
    split_ifs
    · exact le_rfl
    · exact Real.rpow_nonneg (by positivity) _
  simp only [Function.comp_apply, Equiv.ofBijective_apply, c]
  by_cases hw : w = 0
  · simp only [(coordinateElement_eq_zero_iff w).mpr hw, ite_true]
    positivity
  have hw' : coordinateElement w.1 w.2 ≠ 0 := fun h => hw ((coordinateElement_eq_zero_iff w).mp h)
  simp only [hw', ite_false]
  rw [norm_sq_coordinateElement]
  have hQ : (0 : ℝ) < normForm w := by exact_mod_cast normForm_pos hw
  have hnorm : ‖v w‖ = max |(w.1 : ℝ)| |(w.2 : ℝ)| := by
    rw [EisensteinSeries.norm_eq_max_natAbs]
    simp [v, Nat.cast_max, Nat.cast_natAbs]
  have hm : 0 < ‖v w‖ := norm_pos_iff.mpr
    (fun h => hw (hv (h.trans (by ext i; fin_cases i <;> simp [v]))))
  have hle : (‖v w‖ ^ 2) ^ σ ≤ (2 * (normForm w : ℝ)) ^ σ := by
    apply Real.rpow_le_rpow (by positivity) _ (by linarith)
    rw [hnorm]; exact sq_max_le_two_mul_normForm w
  have hpow : ‖v w‖ ^ (2 * σ) = (‖v w‖ ^ 2) ^ σ := by
    rw [Real.rpow_mul (norm_nonneg _)]; norm_cast
  have h2 : (2 * (normForm w : ℝ)) ^ σ = 2 ^ σ * (normForm w : ℝ) ^ σ :=
    Real.mul_rpow (by norm_num) hQ.le
  have hpos : 0 < (‖v w‖ ^ 2) ^ σ := by positivity
  have hQσ : 0 < (normForm w : ℝ) ^ σ := Real.rpow_pos_of_pos hQ σ
  rw [Real.rpow_neg hQ.le, Real.rpow_neg (norm_nonneg _), hpow]
  rw [inv_le_iff_one_le_mul₀ hQσ]
  calc (1 : ℝ) = (‖v w‖ ^ 2) ^ σ * ((‖v w‖ ^ 2) ^ σ)⁻¹ := (mul_inv_cancel₀ hpos.ne').symm
    _ ≤ (2 * (normForm w : ℝ)) ^ σ * ((‖v w‖ ^ 2) ^ σ)⁻¹ := by gcongr
    _ = (normForm w : ℝ) ^ σ * (2 ^ σ * ((‖v w‖ ^ 2) ^ σ)⁻¹) := by rw [h2]; ring
    _ = 2 ^ σ * ((‖v w‖ ^ 2) ^ σ)⁻¹ * (normForm w : ℝ) ^ σ := by ring

lemma norm_cpow_neg_of_pos {r : ℝ} (hr : 0 < r) (s : ℂ) : ‖((r : ℂ) ^ (-s))‖ = r ^ (-s.re) := by
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hr]
  simp

open scoped Classical in
/-- The term is bounded by `(1/6) (|φ z|²)^(−σ)` for `Re s ≥ σ`. -/
lemma norm_term_le (χ : AngChar) {s : ℂ} {σ : ℝ} (hs : σ ≤ s.re) (z : O) :
    ‖term χ s z‖ ≤ (if z = 0 then 0 else (‖χ.emb z‖ ^ 2) ^ (-σ)) / 6 := by
  unfold term
  split_ifs with hz
  · simp
  have hr : (1 : ℝ) ≤ ‖χ.emb z‖ ^ 2 := one_le_normSq_emb χ.emb hz
  rw [norm_div, norm_mul, norm_cpow_neg_of_pos (by linarith)]
  simp only [Complex.norm_ofNat]
  gcongr
  calc ‖coeff χ z‖ * (‖χ.emb z‖ ^ 2) ^ (-s.re) ≤ 1 * (‖χ.emb z‖ ^ 2) ^ (-s.re) := by
        gcongr
        exact norm_coeff_le_one χ z
    _ = (‖χ.emb z‖ ^ 2) ^ (-s.re) := one_mul _
    _ ≤ (‖χ.emb z‖ ^ 2) ^ (-σ) := Real.rpow_le_rpow_of_exponent_le hr (by linarith)

/-- **Absolute convergence for `Re s > 1`.** -/
theorem summable_norm_term (χ : AngChar) {s : ℂ} (hs : 1 < s.re) :
    Summable fun z => ‖term χ s z‖ :=
  ((summable_normSq_rpow χ.emb hs).div_const 6).of_nonneg_of_le (fun _ => norm_nonneg _)
    (norm_term_le χ le_rfl)

theorem hasSum_series (χ : AngChar) {s : ℂ} (hs : 1 < s.re) : HasSum (term χ s) (series χ s) :=
  (summable_norm_term χ hs).of_norm.hasSum

/-- **`series χ` is holomorphic on `Re s > 1`.** -/
theorem differentiableOn_series (χ : AngChar) : DifferentiableOn ℂ (series χ) {s : ℂ | 1 < s.re} := by
  intro s hs
  set σ : ℝ := (1 + s.re) / 2 with hσdef
  have hσ1 : 1 < σ := by simp only [mem_ofPred_eq] at hs; linarith
  have hσs : σ < s.re := by simp only [mem_ofPred_eq] at hs; linarith
  have hU : IsOpen {w : ℂ | σ < w.re} := isOpen_lt continuous_const Complex.continuous_re
  have hd : DifferentiableOn ℂ (fun w => ∑' z, term χ w z) {w : ℂ | σ < w.re} := by
    refine differentiableOn_tsum_of_summable_norm ((summable_normSq_rpow χ.emb hσ1).div_const 6)
      (fun z => ?_) hU (fun z w hw => norm_term_le χ (le_of_lt hw) z)
    unfold term
    split_ifs with hz
    · exact differentiableOn_const _
    · have hr : ((‖χ.emb z‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by
        have := one_le_normSq_emb χ.emb hz
        exact_mod_cast (show (‖χ.emb z‖ ^ 2 : ℝ) ≠ 0 by linarith)
      intro w _
      exact (((differentiableAt_id.neg).const_cpow (Or.inl hr)).const_mul _).div_const _
        |>.differentiableWithinAt
  exact (hd.differentiableAt (hU.mem_nhds hσs)).differentiableWithinAt

/-! ## Uniqueness of the continuation -/

/-- A continuation of `series χ` to `ℂ ∖ {0, 1}`. -/
def IsContinuation (χ : AngChar) (G : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ G ({0, 1} : Set ℂ)ᶜ ∧ ∀ s : ℂ, 1 < s.re → G s = series χ s

/-- **Gap G1, remaining part.** `series χ` has a continuation to `ℂ ∖ {0, 1}` (Hecke; not formalised here). -/
def HasContinuation (χ : AngChar) : Prop := ∃ G, IsContinuation χ G

/-- **Uniqueness.** Two continuations agree on `ℂ ∖ {0, 1}`. -/
theorem eqOn_of_continuations {χ : AngChar} {G₁ G₂ : ℂ → ℂ} (h₁ : IsContinuation χ G₁)
    (h₂ : IsContinuation χ G₂) : EqOn G₁ G₂ ({0, 1} : Set ℂ)ᶜ := by
  have hU : IsOpen (({0, 1} : Set ℂ)ᶜ) := (Set.toFinite _).isClosed.isOpen_compl
  have hconn : IsPreconnected (({0, 1} : Set ℂ)ᶜ) :=
    ((Set.toFinite _).countable.isConnected_compl_of_one_lt_rank
      (by rw [Complex.rank_real_complex]; norm_num)).isPreconnected
  have h2 : (2 : ℂ) ∈ ({0, 1} : Set ℂ)ᶜ := by norm_num
  refine (h₁.1.analyticOnNhd hU).eqOn_of_preconnected_of_eventuallyEq (h₂.1.analyticOnNhd hU) hconn h2 ?_
  have hopen : IsOpen {s : ℂ | 1 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  filter_upwards [hopen.mem_nhds (by norm_num : (1 : ℝ) < (2 : ℂ).re)] with s hs
  rw [h₁.2 s hs, h₂.2 s hs]

/-- With a continuation `G` in hand, `ZeroFreeAbove b χ` says exactly that `G` has no zero in `Re s > b`,
`s ≠ 1`, for `b ≥ 0` (so that the excluded point `0` is outside the half-plane). -/
theorem zeroFreeAbove_iff {χ : AngChar} {G : ℂ → ℂ} (hG : IsContinuation χ G) {b : ℝ} (hb : 0 ≤ b) :
    ZeroFreeAbove b χ ↔ ∀ s : ℂ, b < s.re → s ≠ 1 → G s ≠ 0 := by
  constructor
  · intro h
    exact h G hG.1 hG.2
  · intro h G' hG' hG's s hs hs1
    have hs0 : s ≠ 0 := by rintro rfl; simp at hs; linarith
    rw [← eqOn_of_continuations hG ⟨hG', hG's⟩ (by simp [hs0, hs1])]
    exact h s hs hs1

/-- Without a continuation, `ZeroFreeAbove` holds for every `b`: the vacuity that rung 1 states in words. -/
theorem zeroFreeAbove_of_not_hasContinuation {χ : AngChar} (h : ¬ HasContinuation χ) (b : ℝ) :
    ZeroFreeAbove b χ :=
  fun G hG hGs => absurd ⟨G, hG, hGs⟩ h

/-! ## The non-vacuous conditional theorem -/

/-- **Conditional 7/8 for every infinity type, non-vacuous form.** Given the continuation (gap G1) and rung 2's two
Props, every unitary Hecke character of `ℚ(ζ₃)` has a continuation `L` to `ℂ ∖ {0, 1}` that equals the absolutely
convergent series `(1/6) ∑_{z ≠ 0} χ(z) |φ z|^(−2s)` on `Re s > 1`, is the only such function, and has no zero in
`Re s > 7/8`, `s ≠ 1`. -/
theorem sevenEighths_continuation (hG1 : ∀ χ : AngChar, HasContinuation χ) (h1 : ∀ ℓ, GapPartI ℓ)
    (h2 : ∀ ℓ, GapPartII ℓ) (χ : AngChar) :
    ∃ L : ℂ → ℂ, IsContinuation χ L ∧
      (∀ s : ℂ, 1 < s.re → HasSum (term χ s) (L s)) ∧
      (∀ G, IsContinuation χ G → EqOn G L ({0, 1} : Set ℂ)ᶜ) ∧
      (∀ s : ℂ, (7 / 8 : ℝ) < s.re → s ≠ 1 → L s ≠ 0) := by
  obtain ⟨L, hL⟩ := hG1 χ
  refine ⟨L, hL, fun s hs => hL.2 s hs ▸ hasSum_series χ hs, fun G hG => eqOn_of_continuations hG hL, ?_⟩
  exact (zeroFreeAbove_iff hL (by norm_num)).mp (sevenEighths_allTypes_of_parts h1 h2 χ)

end

end HeckeInfType
