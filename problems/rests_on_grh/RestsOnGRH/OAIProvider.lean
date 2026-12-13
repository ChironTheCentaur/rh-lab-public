/-
Copyright (c) 2026 Skyler Niedzielski.
Upstream ERH/GRH/RH formalization: Copyright (c) 2026 OpenAI (`openai/math` @ `0a7d702ba75db81ba09de7600adeefcd637588c1`, Apache-2.0).

Licensed under the Apache License, Version 2.0 (see `LICENSE`).
-/
import LeanClassics.GRH
import OAI.NumberTheory.ExtendedRiemannHypothesis.FormalConjectures

/-!
# Adapter from `openai/math` RH/GRH to `RestsOnGRH`'s provider interface

Supplies `oaiRiemannHypothesis`, `oaiGRHDirichlet`, and `oaiLFunction_ne_zero_of_half_lt_re`
from `OAI.NumberTheory.ExtendedRiemannHypothesis.FormalConjectures` (replacing `lsernau/grh-lean`).
-/

namespace RestsOnGRH.OAIProvider

/-- Mathlib's `RiemannHypothesis`, directly from `openai/math`. -/
theorem riemannHypothesis : RiemannHypothesis :=
  OAI.NumberTheory.ExtendedRiemannHypothesis.riemannHypothesis

private lemma not_mem_trivialZeros {q : ℕ} (χ : DirichletCharacter ℂ q) {s : ℂ} (h0 : 0 < s.re) :
    s ∉ Int.cast '' OAI.NumberTheory.GRH.trivialZeros χ := by
  rintro ⟨m, hm, rfl⟩
  simp only [OAI.NumberTheory.GRH.trivialZeros] at hm
  have hm_le : m ≤ 0 := by
    split_ifs at hm
    · rcases hm with ⟨n, rfl⟩; omega
    · rcases hm with ⟨n, rfl⟩; omega
    · rcases hm with ⟨n, rfl⟩; omega
  have hre : ((m : ℂ)).re ≤ 0 := by simpa using (Int.cast_le (R := ℝ).mpr hm_le)
  linarith

/-- Primitive Dirichlet GRH (`LeanClassics.GRH.GRHDirichlet`), directly from `openai/math`. -/
theorem LFunction_eq_zero_re_of_isPrimitive : LeanClassics.GRH.GRHDirichlet := by
  intro q _ χ hχ s h0 _ hs
  exact OAI.NumberTheory.GRH.generalized_riemann_hypothesis q χ hχ s hs
    (not_mem_trivialZeros χ h0)

/-- Nonvanishing of every Dirichlet `L`-function on `Re s > 1/2` (pole of principal `χ` at `1` excepted). -/
theorem LFunction_ne_zero_of_half_lt_re (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
    (s : ℂ) (hs : 1 / 2 < s.re) (hpole : χ ≠ 1 ∨ s ≠ 1) :
    DirichletCharacter.LFunction χ s ≠ 0 :=
  LeanClassics.GRH.LFunction_ne_zero_of_grhDirichlet LFunction_eq_zero_re_of_isPrimitive χ hs
    (fun h => hpole.elim (fun h1 => h1 h.1) (fun h2 => h2 h.2))

end RestsOnGRH.OAIProvider
