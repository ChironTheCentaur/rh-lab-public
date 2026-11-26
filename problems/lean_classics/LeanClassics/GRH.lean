import Mathlib.NumberTheory.LSeries.Nonvanishing
import LeanClassics.TrivialZeros

/-!
# The generalized Riemann hypothesis for Dirichlet `L`-functions, as a statement

Map node `rh:stmt:grh-dirichlet` quotes Conrey–Li §1: "the generalized Riemann hypothesis, that is, the hypothesis
that not only the Riemann zeta function `ζ(s)` but also all the Dirichlet `L`-functions `L(s, χ)` with `χ` primitive
have their nontrivial zeros lying on the critical line `Re s = 1/2`".

`GRHDirichlet` states it with Mathlib's `DirichletCharacter.LFunction`, reading "nontrivial zero" as a zero in the open
strip `0 < Re s < 1`. Nothing here proves GRH. What is proved is what the statement implies:

* `riemannHypothesis_of_grhDirichlet`: GRH ⇒ Mathlib's `RiemannHypothesis` (the character mod 1 is primitive and its
  `L`-function is `ζ`);
* `LFunction_ne_zero_of_grhDirichlet`: GRH ⇒ every Dirichlet `L`-function, primitive or not, has no zero in
  `Re s > 1/2` (pole of the principal character at `s = 1` excepted), through the primitive character and its
  finitely many Euler factors;
* `LFunction_ne_zero_of_seven_eighths_of_grhDirichlet`: in particular the Dirichlet clause of OpenAI's
  `Re s > 7/8` theorem, in the shape of its challenge statement.
-/

open Complex

namespace LeanClassics.GRH

/-- **GRH for Dirichlet `L`-functions** (Conrey–Li §1): for every primitive Dirichlet character `χ`, every zero of
`L(s, χ)` in the open critical strip `0 < Re s < 1` lies on the line `Re s = 1/2`. -/
def GRHDirichlet : Prop :=
  ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive →
    ∀ s : ℂ, 0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2

/-- **GRH ⇒ RH**: the unique character mod 1 is primitive and its `L`-function is `ζ`; a zero of `ζ` that is not
trivial lies in the open strip (`LeanClassics.TrivialZeros.riemannZeta_eq_zero_iff`). -/
theorem riemannHypothesis_of_grhDirichlet (h : GRHDirichlet) : RiemannHypothesis := by
  intro s hs htriv _
  rcases (TrivialZeros.riemannZeta_eq_zero_iff s).1 hs with h1 | ⟨h0, h1, _⟩
  · exact absurd h1 htriv
  · refine h 1 1 DirichletCharacter.isPrimitive_one_level_one s h0 h1 ?_
    rw [DirichletCharacter.LFunction_modOne_eq]
    exact hs

/-- An Euler factor `1 - a p^{-s}` with `‖a‖ ≤ 1`, `p ≥ 2` and `Re s > 0` is not zero. -/
lemma one_sub_mul_cpow_ne_zero {a : ℂ} (ha : ‖a‖ ≤ 1) {p : ℕ} (hp : 2 ≤ p) {s : ℂ} (hs : 0 < s.re) :
    1 - a * (p : ℂ) ^ (-s) ≠ 0 := by
  intro h0
  have h1 : a * (p : ℂ) ^ (-s) = 1 := by linear_combination -h0
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  have hnorm : ‖(p : ℂ) ^ (-s)‖ < 1 := by
    rw [norm_natCast_cpow_of_pos (by omega), neg_re]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast (show 1 < p by omega)) (by linarith)
  have : ‖a * (p : ℂ) ^ (-s)‖ < 1 := by
    rw [norm_mul]
    calc ‖a‖ * ‖(p : ℂ) ^ (-s)‖ ≤ 1 * ‖(p : ℂ) ^ (-s)‖ := by gcongr
      _ < 1 := by rw [one_mul]; exact hnorm
  rw [h1, norm_one] at this
  exact lt_irrefl _ this

/-- **GRH ⇒ no zero right of `1/2`, for every Dirichlet character.** For `χ` of any level, primitive or not, and
`Re s > 1/2`, `L(s, χ) ≠ 0` unless `χ` is principal and `s = 1`. -/
theorem LFunction_ne_zero_of_grhDirichlet (h : GRHDirichlet) {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 1 / 2 < s.re) (hpole : ¬ (χ = 1 ∧ s = 1)) :
    DirichletCharacter.LFunction χ s ≠ 0 := by
  have : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  set ψ := χ.primitiveCharacter with hψ
  have hψχ : ψ ≠ 1 ∨ s ≠ 1 := by
    by_cases hs1 : s = 1
    · left
      intro hψ1
      apply hpole
      refine ⟨?_, hs1⟩
      rw [← χ.changeLevel_primitiveCharacter, ← hψ, hψ1, map_one]
    · exact Or.inr hs1
  rw [← χ.changeLevel_primitiveCharacter, ← hψ,
    DirichletCharacter.LFunction_changeLevel χ.conductor_dvd_level ψ hψχ]
  refine mul_ne_zero ?_ ?_
  · by_cases h1 : 1 ≤ s.re
    · exact DirichletCharacter.LFunction_ne_zero_of_one_le_re ψ hψχ h1
    · intro h0
      have := h χ.conductor ψ χ.primitiveCharacter_isPrimitive s (by linarith) (by linarith) h0
      linarith
  · rw [Finset.prod_ne_zero_iff]
    intro p hp
    exact one_sub_mul_cpow_ne_zero (DirichletCharacter.norm_le_one ψ _)
      (Nat.prime_of_mem_primeFactors hp).two_le (by linarith)

/-- **GRH ⇒ the Dirichlet clause of the `Re s > 7/8` theorem**, in the shape of OpenAI's challenge statement
(every level `q`, every character, pole excluded by `¬ (χ = 1 ∧ s = 1)`). -/
theorem LFunction_ne_zero_of_seven_eighths_of_grhDirichlet (h : GRHDirichlet) {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : (7 / 8 : ℝ) < s.re) (hpole : ¬ (χ = 1 ∧ s = 1)) :
    DirichletCharacter.LFunction χ s ≠ 0 :=
  LFunction_ne_zero_of_grhDirichlet h χ (by linarith) hpole

end LeanClassics.GRH
