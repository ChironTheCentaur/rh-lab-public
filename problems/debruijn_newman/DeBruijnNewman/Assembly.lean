/-
The converse `Λ ≤ 0 ⇒ RH`, with its two analytic inputs as explicit hypotheses.

The two inputs are not proved here:

* `hup`: the set of `t` with only real zeros is an up-set, i.e. if `H_s` has only real zeros
  and `s ≤ t` then so does `H_t` (Pólya; Rodgers–Tao §1).
* `hcl`: that set is closed (from Hurwitz's theorem, since `H_t → H_{t₀}` locally uniformly).

Given both, `Λ ≤ 0` puts every `ε > 0` in the set, so closedness puts `0` in it, which is RH
(`riemannHypothesis_iff_zero_mem_deBruijnNewmanSet`). No sorry, no axiom: the inputs are
hypotheses of each theorem, to be discharged when they are proved.
-/
import DeBruijnNewman.Constant

open Set Filter Topology

noncomputable section

namespace DeBruijnNewman

/-- If `Λ ≤ 0` and the set is an up-set, every `ε > 0` lies in it. -/
lemma mem_deBruijnNewmanSet_of_pos
    (hup : ∀ s t : ℝ, s ∈ deBruijnNewmanSet → s ≤ t → t ∈ deBruijnNewmanSet)
    (hΛ : deBruijnNewmanConstant ≤ 0) {ε : ℝ} (hε : 0 < ε) : ε ∈ deBruijnNewmanSet := by
  have hlt : deBruijnNewmanConstant < (ε : EReal) :=
    lt_of_le_of_lt hΛ (by exact_mod_cast hε)
  obtain ⟨x, ⟨t, ht, rfl⟩, hx⟩ := sInf_lt_iff.mp hlt
  exact hup t ε ht (EReal.coe_le_coe_iff.mp hx.le)

/-- **`Λ ≤ 0 ⇒ RH`**, given that the set is an up-set (Pólya) and closed (Hurwitz). -/
theorem riemannHypothesis_of_deBruijnNewmanConstant_le_zero
    (hup : ∀ s t : ℝ, s ∈ deBruijnNewmanSet → s ≤ t → t ∈ deBruijnNewmanSet)
    (hcl : IsClosed deBruijnNewmanSet)
    (hΛ : deBruijnNewmanConstant ≤ 0) : RiemannHypothesis := by
  rw [riemannHypothesis_iff_zero_mem_deBruijnNewmanSet]
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∈ deBruijnNewmanSet :=
    eventually_nhdsWithin_of_forall fun ε hε => mem_deBruijnNewmanSet_of_pos hup hΛ hε
  exact hcl.mem_of_tendsto (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id) hev

/-- **`RH ⇔ Λ ≤ 0`**, given the same two inputs (only the converse uses them). -/
theorem riemannHypothesis_iff_deBruijnNewmanConstant_le_zero
    (hup : ∀ s t : ℝ, s ∈ deBruijnNewmanSet → s ≤ t → t ∈ deBruijnNewmanSet)
    (hcl : IsClosed deBruijnNewmanSet) :
    RiemannHypothesis ↔ deBruijnNewmanConstant ≤ 0 :=
  ⟨deBruijnNewmanConstant_le_zero, riemannHypothesis_of_deBruijnNewmanConstant_le_zero hup hcl⟩

end DeBruijnNewman
