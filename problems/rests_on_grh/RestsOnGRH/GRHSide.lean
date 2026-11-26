import LeanClassics
import Main

/-!
# Section 26: the Dirichlet side, from grh-lean's `LFunction_ne_zero_of_half_lt_re`

grh-lean's `LFunction_ne_zero_of_half_lt_re : DirichletLNonvanishingRightOfHalf` (every Dirichlet `L`-function,
every level, is nonzero on `Re s > 1/2`, pole of the principal character at `s = 1` excepted) supplies the
zero-free hypotheses that `LeanClassics.SiegelWalfiszAP` and `LeanClassics.SiegelEffective` take: at `b = 1/2`
directly, and openai/math's `Re s > 7/8` statement as a corollary. grh-lean's
`LFunction_eq_zero_re_of_isPrimitive` is `LeanClassics.GRH.GRHDirichlet` verbatim.
-/

open Complex

namespace RestsOnGRH

/-- grh-lean's primitive-character statement is our `GRHDirichlet`. -/
theorem grhDirichlet_onGRH : LeanClassics.GRH.GRHDirichlet :=
  LFunction_eq_zero_re_of_isPrimitive

/-- `DirichletZeroFree (1/2)`: no Dirichlet `L`-function vanishes on `Re s > 1/2` (pole excepted). -/
theorem dirichletZeroFree_half_onGRH : LeanClassics.SiegelWalfiszAP.DirichletZeroFree (1 / 2) :=
  fun q _ χ s hs hpole => LFunction_ne_zero_of_half_lt_re q χ s hs (not_and_or.1 hpole)

/-- openai/math's Dirichlet clause at `Re s > 7/8`. -/
theorem oaiDirichletSevenEighths_onGRH : LeanClassics.SiegelExplicit.OAIDirichletSevenEighths :=
  fun χ s hs hpole => dirichletZeroFree_half_onGRH _ χ s (by linarith) hpole

/-- Every nonprincipal `χ` has `L(s, χ) ≠ 0` on `Re s > 1/2`. -/
theorem lZeroFreeRight_half_onGRH {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) :
    LeanClassics.SiegelEffective.LZeroFreeRight χ (1 / 2) :=
  fun s hs => dirichletZeroFree_half_onGRH q χ s hs (fun h => hχ h.1)

/-- **Primes in progressions with square-root error**, resting on grh-lean:
`|ψ(x; q, a) − x/φ(q)| ≤ C x^{1/2} log²(qx)` for all `q`, units `a` mod `q`, `x ≥ 16`. -/
theorem psiAP_le_half_onGRH :
    ∃ C : ℝ, ∀ (q : ℕ) [NeZero q] (a : ZMod q), IsUnit a → ∀ x : ℝ, 16 ≤ x →
      |LeanClassics.SiegelWalfiszAP.psiAP q a x - x / q.totient| ≤
        C * (x ^ (1 / 2 : ℝ) * Real.log ((q : ℝ) * x) ^ 2) :=
  LeanClassics.SiegelWalfiszAP.psiAP_le le_rfl (by norm_num) dirichletZeroFree_half_onGRH

/-- The same at `7/8`, through `psiAP_le_of_oai`. -/
theorem psiAP_le_of_oai_onGRH :
    ∃ C : ℝ, ∀ (q : ℕ) [NeZero q] (a : ZMod q), IsUnit a → ∀ x : ℝ, 16 ≤ x →
      |LeanClassics.SiegelWalfiszAP.psiAP q a x - x / q.totient| ≤
        C * (x ^ (7 / 8 : ℝ) * Real.log ((q : ℝ) * x) ^ 2) :=
  LeanClassics.SiegelWalfiszAP.psiAP_le_of_oai oaiDirichletSevenEighths_onGRH

theorem lZeroFreeRight_of_oai_onGRH {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) :
    LeanClassics.SiegelEffective.LZeroFreeRight χ (7 / 8) :=
  LeanClassics.SiegelEffective.lZeroFreeRight_of_oai oaiDirichletSevenEighths_onGRH hχ

/-- **Effective Siegel at 7/8**, resting on grh-lean: ‖L(1, χ)‖ ≥ Csieg (7/8) (1/4) ε · q^{−ε}. -/
theorem norm_LFunction_one_ge_rpow_of_oai_onGRH {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) {ε : ℝ} (hε : 0 < ε) :
    LeanClassics.SiegelEffective.Csieg (7 / 8) (1 / 4) ε * (q : ℝ) ^ (-ε) ≤ ‖χ.LFunction 1‖ :=
  LeanClassics.SiegelEffective.norm_LFunction_one_ge_rpow_of_oai oaiDirichletSevenEighths_onGRH hχ hε

/-- Siegel's ∃-form, resting on grh-lean (witness `Csieg (7/8) (1/4) ε`). -/
theorem exists_siegel_constant_onGRH {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 →
      C * (q : ℝ) ^ (-ε) ≤ ‖χ.LFunction 1‖ :=
  ⟨_, LeanClassics.SiegelEffective.Csieg_pos _ _ _, fun _ _ _ hχ =>
    norm_LFunction_one_ge_rpow_of_oai_onGRH hχ hε⟩

end RestsOnGRH
