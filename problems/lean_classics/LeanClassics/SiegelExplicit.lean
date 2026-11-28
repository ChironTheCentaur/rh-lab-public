/- rh-lab attribution notice: this file contains text from another repository.
* statement text of openai/math theorems: from openai/math (https://github.com/openai/math), commit fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb,
  file `lean/ComparatorChallenges/DirichletSevenEighths.lean`.
  Copyright its authors (openai/math). Licensed under the Apache License, Version 2.0; see NOTICE at the repository root.
Everything else in this file is rh-lab's own (Apache-2.0). -/
/-
**An explicit Landau–Siegel gap from a zero-free half-plane for every Dirichlet L-function.**

openai/math proves (`OAI.SiegelZeros.WeightedTorusJets.exists_absolute_real_zero_gap`, statement copied in
`problems/qrh1/audit/challenge/QRH1Challenge/Statements.lean` as `qrh1Stmt_exists_absolute_real_zero_gap`)

    ∃ c > 0, ∀ q ≥ 3, ∀ χ primitive, real, nonprincipal mod q, ∀ real zero β ∈ (0, 1) of L(s, χ),
      c ≤ (1 − β) log q,

with no value of c. This file gives the same statement with c a named closed-form real, from a zero-free half-plane
`Re s > b` for all Dirichlet L-functions, taken as a hypothesis in the exact form its source states it:

* `OAIDirichletSevenEighths`: openai/math's `OAI.DirichletCharacter.LFunction_ne_zero_of_seven_eighths_lt_re`,
  statement text copied from `lean/ComparatorChallenges/DirichletSevenEighths.lean` at fd4aeeb2 (the same text as
  `qrh1Stmt_LFunction_ne_zero_of_seven_eighths_lt_re`, re-checked by the QRH1 audit and the second kernel K2);
* `LiuDirichletHalfPlane`: the statement of `LiuReplayAudit.liu_dirichlet_halfplane`
  (problems/liu_replay/LiuAudit.lean; Liu, arXiv:2610.12234, not yet refereed) with Liu's
  `CombineV22.limitingBoundary` written out as `(18x+7)/(18x+9)` for the unique root x of Liu's cubic in
  [0.38858, 0.38859], exactly as `LeanClassics.QuasiRH.LiuHalfPlane` does for ζ (`limitingBoundary_eq` there is
  `rfl`). `problems/liu_replay/LiuDirichletBridge.lean` derives it from Liu's two theorems.

Constants (no ∃): `cOAI = (1/8) log 3` and `cLiu = (1 − bLiuD) log 3` with `bLiuD = 874957019420098947/10^18`
(the same literal as `QuasiRH.bLiu`); numerically cLiu = 0.13737375507676708… (1 − bLiuD = 0.125042980579901053).

The mathematics is a two-line remark: β ≤ b by the half-plane, and log q ≥ log 3. Primitivity and reality of χ are
not used (they are kept in the statement only so that it has openai/math's shape); the general forms
`real_zero_le_of_halfPlane` and `real_zero_gap_of_halfPlane` drop them. The value is that the constant is a term.
-/
import Mathlib

open Complex

set_option linter.unusedVariables false

noncomputable section

namespace LeanClassics.SiegelExplicit

/-- openai/math's Dirichlet quasi-Riemann hypothesis, verbatim: no Dirichlet L-function vanishes on Re s > 7/8,
except at the pole of the principal character's L-function at s = 1. -/
def OAIDirichletSevenEighths : Prop :=
  ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : (7 / 8 : ℝ) < s.re)
    (hpole : ¬ (χ = 1 ∧ s = 1)), DirichletCharacter.LFunction χ s ≠ 0

/-- The statement of `LiuReplayAudit.liu_dirichlet_halfplane` with `CombineV22.limitingBoundary` written out as
`(18x+7)/(18x+9)`, x the unique root of Liu's cubic in [0.38858, 0.38859] (the clauses of `liu_zeta_halfplane`). -/
def LiuDirichletHalfPlane : Prop :=
  ∃ x : ℝ, 38858/100000 ≤ x ∧ x ≤ 38859/100000 ∧
      1188*x^3 - 2160*x^2 + 171*x + 190 = 0 ∧
      (∀ y : ℝ, 38858/100000 ≤ y → y ≤ 38859/100000 →
          1188*y^3 - 2160*y^2 + 171*y + 190 = 0 → y = x) ∧
      (874957019420098946/10^18 : ℝ) < (18*x+7)/(18*x+9) ∧
      (18*x+7)/(18*x+9) < 874957019420098947/10^18 ∧
      (18*x+7)/(18*x+9) < 7/8 ∧
      ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ),
        (18*x+7)/(18*x+9) < s.re → ¬(χ = 1 ∧ s = 1) → DirichletCharacter.LFunction χ s ≠ 0

/-- Liu's exponent rounded up to 18 decimals (the literal of `QuasiRH.bLiu`). -/
def bLiuD : ℝ := 874957019420098947 / 10 ^ 18

/-- The explicit Landau–Siegel constant from openai/math's 7/8 half-plane. -/
def cOAI : ℝ := (1 / 8) * Real.log 3

/-- The explicit Landau–Siegel constant from Liu's half-plane: (1 − bLiuD) log 3 = 0.137373755076767… -/
def cLiu : ℝ := (1 - bLiuD) * Real.log 3

/-! ### The general step -/

/-- A real zero β < 1 of any Dirichlet L-function lies at or left of any zero-free half-plane `Re s > b`. -/
theorem real_zero_le_of_halfPlane {b : ℝ}
    (H : ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ),
      b < s.re → ¬(χ = 1 ∧ s = 1) → DirichletCharacter.LFunction χ s ≠ 0)
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {β : ℝ} (hβ1 : β < 1)
    (hz : DirichletCharacter.LFunction χ (β : ℂ) = 0) : β ≤ b := by
  by_contra hlt
  replace hlt := not_le.mp hlt
  refine H q χ (β : ℂ) (by simpa using hlt) ?_ hz
  rintro ⟨-, h⟩
  have : (β : ℂ).re = (1 : ℂ).re := by rw [h]
  simp at this
  linarith

/-- Explicit gap at every modulus q ≥ 3 and every character: (1 − b) log 3 ≤ (1 − β) log q. -/
theorem real_zero_gap_of_halfPlane {b : ℝ}
    (H : ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ),
      b < s.re → ¬(χ = 1 ∧ s = 1) → DirichletCharacter.LFunction χ s ≠ 0)
    {q : ℕ} [NeZero q] (hq : 3 ≤ q) (χ : DirichletCharacter ℂ q) {β : ℝ} (hβ1 : β < 1)
    (hz : DirichletCharacter.LFunction χ (β : ℂ) = 0) :
    (1 - b) * Real.log 3 ≤ (1 - β) * Real.log (q : ℝ) := by
  have hβ := real_zero_le_of_halfPlane H χ hβ1 hz
  have hlog3 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  have hlogq : Real.log 3 ≤ Real.log (q : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hq)
  calc (1 - b) * Real.log 3 ≤ (1 - β) * Real.log 3 :=
        mul_le_mul_of_nonneg_right (by linarith) hlog3
    _ ≤ (1 - β) * Real.log (q : ℝ) := mul_le_mul_of_nonneg_left hlogq (by linarith)

/-! ### The two half-planes -/

theorem halfPlane_of_oai (H : OAIDirichletSevenEighths) :
    ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ),
      (7 / 8 : ℝ) < s.re → ¬(χ = 1 ∧ s = 1) → DirichletCharacter.LFunction χ s ≠ 0 := by
  intro q _ χ s hs hpole
  exact H χ hs hpole

theorem halfPlane_of_liu (H : LiuDirichletHalfPlane) :
    ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ),
      bLiuD < s.re → ¬(χ = 1 ∧ s = 1) → DirichletCharacter.LFunction χ s ≠ 0 := by
  obtain ⟨x, -, -, -, -, -, hup, -, hL⟩ := H
  intro q _ χ s hs hpole
  exact hL q χ s (lt_trans (by simpa [bLiuD] using hup) hs) hpole

theorem bLiuD_lt_one : bLiuD < 1 := by norm_num [bLiuD]

/-! ### Explicit constants -/

theorem cOAI_pos : 0 < cOAI :=
  mul_pos (by norm_num) (Real.log_pos (by norm_num))

theorem cLiu_pos : 0 < cLiu :=
  mul_pos (by linarith [bLiuD_lt_one]) (Real.log_pos (by norm_num))

/-- cOAI < cLiu: Liu's half-plane gives the larger constant. -/
theorem cOAI_lt_cLiu : cOAI < cLiu := by
  unfold cOAI cLiu
  exact mul_lt_mul_of_pos_right (by norm_num [bLiuD]) (Real.log_pos (by norm_num))

/-- Both constants exceed 1/8 (log 3 > 1 since 3 > e). -/
theorem one_eighth_lt_cOAI : (1 / 8 : ℝ) < cOAI := by
  have h : 1 < Real.log 3 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    linarith [Real.exp_one_lt_d9]
  unfold cOAI; nlinarith

/-- log 3 > (3/2) log 2 > 1.0397 (from 2³ < 3²), so cLiu > 13/100. -/
theorem thirteen_hundredths_lt_cLiu : (13 / 100 : ℝ) < cLiu := by
  have h8 : Real.log ((2 : ℝ) ^ 3) < Real.log ((3 : ℝ) ^ 2) :=
    Real.log_lt_log (by norm_num) (by norm_num)
  rw [Real.log_pow, Real.log_pow] at h8
  have h2 := Real.log_two_gt_d9
  unfold cLiu bLiuD
  push_cast at h8
  nlinarith

/-! ### Main statements, in openai/math's shape with c a named constant -/

/-- **Explicit Landau–Siegel gap, b = 7/8.** For every primitive real nonprincipal χ mod q ≥ 3 and every real zero
β ∈ (0, 1) of L(s, χ): (1/8) log 3 ≤ (1 − β) log q. -/
theorem real_zero_gap_of_oai (H : OAIDirichletSevenEighths) :
    ∀ (q : ℕ) [NeZero q], 3 ≤ q → ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive → χ ≠ 1 →
      (∀ a : ZMod q, (χ a).im = 0) → ∀ β : ℝ, 0 < β → β < 1 → χ.LFunction (β : ℂ) = 0 →
        cOAI ≤ (1 - β) * Real.log (q : ℝ) := by
  intro q _ hq χ _ _ _ β _ hβ1 hz
  have := real_zero_gap_of_halfPlane (b := 7 / 8) (halfPlane_of_oai H) hq χ hβ1 hz
  unfold cOAI
  linarith

/-- **Explicit Landau–Siegel gap, Liu.** For every primitive real nonprincipal χ mod q ≥ 3 and every real zero
β ∈ (0, 1) of L(s, χ): (1 − 874957019420098947/10^18) log 3 ≤ (1 − β) log q. -/
theorem real_zero_gap_of_liu (H : LiuDirichletHalfPlane) :
    ∀ (q : ℕ) [NeZero q], 3 ≤ q → ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive → χ ≠ 1 →
      (∀ a : ZMod q, (χ a).im = 0) → ∀ β : ℝ, 0 < β → β < 1 → χ.LFunction (β : ℂ) = 0 →
        cLiu ≤ (1 - β) * Real.log (q : ℝ) := by
  intro q _ hq χ _ _ _ β _ hβ1 hz
  exact real_zero_gap_of_halfPlane (halfPlane_of_liu H) hq χ hβ1 hz

/-- openai/math's ∃ c statement (`qrh1Stmt_exists_absolute_real_zero_gap`, verbatim) follows, with witness cLiu. -/
theorem exists_absolute_real_zero_gap_of_liu (H : LiuDirichletHalfPlane) :
    ∃ c : ℝ, 0 < c ∧ ∀ (q : ℕ) [NeZero q], 3 ≤ q → ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive → χ ≠ 1 →
      (∀ a : ZMod q, (χ a).im = 0) → ∀ β : ℝ, 0 < β → β < 1 → χ.LFunction (β : ℂ) = 0 →
        c ≤ (1 - β) * Real.log (q : ℝ) :=
  ⟨cLiu, cLiu_pos, real_zero_gap_of_liu H⟩

/-- The same from openai/math's 7/8 half-plane, with witness cOAI. -/
theorem exists_absolute_real_zero_gap_of_oai (H : OAIDirichletSevenEighths) :
    ∃ c : ℝ, 0 < c ∧ ∀ (q : ℕ) [NeZero q], 3 ≤ q → ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive → χ ≠ 1 →
      (∀ a : ZMod q, (χ a).im = 0) → ∀ β : ℝ, 0 < β → β < 1 → χ.LFunction (β : ℂ) = 0 →
        c ≤ (1 - β) * Real.log (q : ℝ) :=
  ⟨cOAI, cOAI_pos, real_zero_gap_of_oai H⟩

end LeanClassics.SiegelExplicit
