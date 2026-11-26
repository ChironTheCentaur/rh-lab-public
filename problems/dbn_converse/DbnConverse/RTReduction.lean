import DbnConverse.Newman
import DbnConverse.Converse

/-!
# Rodgers–Tao's theorem `Λ ≥ 0`: the statement and what it reduces to

B. Rodgers and T. Tao, "The de Bruijn–Newman constant is non-negative", Forum Math. Pi 8 (2020) e6
(arXiv:1801.05914), Theorem 1.1 (Newman's conjecture). **This file does not prove it.** It states it
against rh-lab's `deBruijnNewmanConstant` and records the reductions the paper's proof starts from:

* `zero_le_iff`: `Λ ≥ 0` iff every `H_t` with `t < 0` has a non-real zero (from Newman's
  `Λ` real and `t ∈ set ⇔ Λ ≤ t`;
* `riemannHypothesis_of_lt_zero`: the proof's hypothesis `Λ < 0` gives RH, so the paper may use RH
  (and Montgomery-type pair correlation under RH) freely;
* `mem_of_lt_zero`: under `Λ < 0`, every `H_t` with `Λ ≤ t` (in particular `t ∈ [Λ, 0]`) has only real
  zeros, the setting of the paper's Sections 3–9;
* `riemannHypothesis_iff_eq_zero_of_newman`: given Newman's conjecture, RH is equivalent to `Λ = 0`
  ("if RH is true, it is only barely so").
-/

open DeBruijnNewman

namespace DbnConverse.RodgersTao

/-- **Newman's conjecture** (proved by Rodgers–Tao 2020, not here): `Λ ≥ 0`. -/
def NewmanConjecture : Prop := 0 ≤ deBruijnNewmanConstant

/-- `Λ ≥ 0` iff `H_t` has a non-real zero for every `t < 0`. -/
theorem zero_le_iff :
    NewmanConjecture ↔ ∀ t : ℝ, t < 0 → ∃ z : ℂ, H t z = 0 ∧ z.im ≠ 0 := by
  obtain ⟨Λ, hΛ, -, hmem⟩ := DbnConverse.Newman.exists_deBruijnNewmanConstant_real
  have hns : ∀ t : ℝ, t ∉ deBruijnNewmanSet ↔ ∃ z : ℂ, H t z = 0 ∧ z.im ≠ 0 := by
    intro t; simp [deBruijnNewmanSet]
  unfold NewmanConjecture
  rw [hΛ, EReal.coe_nonneg]
  constructor
  · intro h t ht
    rw [← hns, hmem]
    exact fun hle => absurd (lt_of_lt_of_le ht h) (not_lt.mpr hle)
  · intro h
    by_contra hneg
    push_neg at hneg
    obtain ⟨z, hz, him⟩ := h Λ hneg
    exact (hns Λ).mpr ⟨z, hz, him⟩ ((hmem Λ).mpr le_rfl)

/-- The hypothesis of Rodgers–Tao's proof by contradiction, `Λ < 0`, implies RH. -/
theorem riemannHypothesis_of_lt_zero (h : deBruijnNewmanConstant < 0) : RiemannHypothesis :=
  DbnConverse.riemannHypothesis_iff_deBruijnNewmanConstant_le_zero.mpr h.le

/-- Under `Λ < 0`: every `H_t` with `Λ ≤ t` has only real zeros, and so does `H_0`. -/
theorem mem_of_lt_zero (h : deBruijnNewmanConstant < 0) :
    ∃ Λ : ℝ, Λ < 0 ∧ deBruijnNewmanConstant = Λ ∧
      ∀ t : ℝ, Λ ≤ t → ∀ z : ℂ, H t z = 0 → z.im = 0 := by
  obtain ⟨Λ, hΛ, -, hmem⟩ := DbnConverse.Newman.exists_deBruijnNewmanConstant_real
  refine ⟨Λ, by rw [hΛ] at h; exact_mod_cast h, hΛ, fun t ht => (hmem t).mpr ht⟩

/-- Given Newman's conjecture, RH holds iff `Λ = 0`. -/
theorem riemannHypothesis_iff_eq_zero_of_newman (hN : NewmanConjecture) :
    RiemannHypothesis ↔ deBruijnNewmanConstant = 0 := by
  rw [DbnConverse.riemannHypothesis_iff_deBruijnNewmanConstant_le_zero]
  exact ⟨fun h => le_antisymm h hN, fun h => h.le⟩

end DbnConverse.RodgersTao
