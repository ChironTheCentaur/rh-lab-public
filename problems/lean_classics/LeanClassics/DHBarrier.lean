import LeanClassics.DavenportHeilbronn

/-!
# B2 barrier: a master-theorem row that cannot tell `dh` from `ζ`

Row 5 of `UnifyMaster.master_tfae_full` (`Abscissa.zeroFreeRight_iff_inv_zeta_continuation`) says: `ζ` has no zero
with `Re s > b` iff `1/ζ` continues holomorphically from `Re s > 1` to `Re s > b`. Here the same equivalence is
proved for an ARBITRARY function holomorphic on the half-plane (`zeroFreeRightOf_iff_inv_continuation`), so it holds
verbatim for the Davenport–Heilbronn function `dh`, which shares `ζ`'s functional equation shape and Dirichlet
series shape but has no Euler product.

`OffLineZero` (a zero of `dh` with `Re s > 1/2`) is a NAMED HYPOTHESIS, not proved here: it is in the literature
(Davenport–Heilbronn 1936 for `Re s > 1`; numerically near `0.8085 + 85.70 i`, Spira, Math. Comp. 63 (1994); the
claim in arXiv:2503.24275 that no such zeros exist contradicts the Davenport–Heilbronn zeros with `Re s > 1` and is
unrefereed). Certifying it is B1. Under it, row 5 FAILS for `dh` at `b = 1/2`
(`not_inv_continuation_half`). So an RH proof through row 5 must use something `dh` lacks.

The census of all thirty rows is in `problems/dh_barrier/CENSUS.md`.
-/

open Complex Topology Filter

noncomputable section

namespace LeanClassics.DavenportHeilbronn

/-! ## A row of the master theorem stated for an arbitrary function

`ZeroFreeRightOf F b` is `LeanClassics.Abscissa.ZeroFreeRight b` with `ζ` replaced by `F`. -/

/-- `F` has no zero with `Re s > b`. -/
def ZeroFreeRightOf (F : ℂ → ℂ) (b : ℝ) : Prop := ∀ s : ℂ, b < s.re → F s ≠ 0

/-- **Row 5 of `UnifyMaster.master_tfae_full` for an arbitrary holomorphic `F`**: `F` has no zero
with `Re s > b` iff `1/F`, from some right half-plane, continues holomorphically to `Re s > b`.
The proof uses only the identity theorem on the half-plane: no Euler product, no functional equation,
no Dirichlet series. -/
theorem zeroFreeRightOf_iff_inv_continuation (F : ℂ → ℂ) (b : ℝ)
    (hF : DifferentiableOn ℂ F {s | b < s.re}) :
    ZeroFreeRightOf F b ↔ ∃ g : ℂ → ℂ, DifferentiableOn ℂ g {s | b < s.re} ∧
      ∃ σ₀ : ℝ, ∀ s : ℂ, σ₀ < s.re → g s * F s = 1 := by
  constructor
  · intro h
    refine ⟨fun s => (F s)⁻¹, ?_, b, fun s hs => inv_mul_cancel₀ (h s hs)⟩
    exact hF.inv (fun s hs => h s hs)
  · rintro ⟨g, hg, σ₀, hσ₀⟩ s hs hFs
    set U : Set ℂ := {s | b < s.re}
    have hU : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
    have hA : AnalyticOnNhd ℂ (fun z => g z * F z) U := (hg.mul hF).analyticOnNhd hU
    have hC : AnalyticOnNhd ℂ (fun _ : ℂ => (1 : ℂ)) U := analyticOnNhd_const
    set z₀ : ℂ := ((max σ₀ b + 1 : ℝ) : ℂ)
    have hz₀ : z₀ ∈ U := by
      show b < (((max σ₀ b + 1 : ℝ) : ℂ)).re
      simp only [Complex.ofReal_re]; linarith [le_max_right σ₀ b]
    have hev : (fun z => g z * F z) =ᶠ[𝓝 z₀] fun _ => (1 : ℂ) := by
      have ho : IsOpen {z : ℂ | σ₀ < z.re} := isOpen_lt continuous_const Complex.continuous_re
      have hm : z₀ ∈ {z : ℂ | σ₀ < z.re} := by
        show σ₀ < (((max σ₀ b + 1 : ℝ) : ℂ)).re
        simp only [Complex.ofReal_re]; linarith [le_max_left σ₀ b]
      filter_upwards [ho.mem_nhds hm] with z hz using hσ₀ z hz
    have := hA.eqOn_of_preconnected_of_eventuallyEq hC (convex_halfSpace_re_gt b).isPreconnected hz₀ hev hs
    simp [hFs] at this

/-! ## The barrier -/

/-- The named hypothesis: `dh` has a zero off the critical line (to the right of it; the functional
equation reflects it). Literature: Spira 1994 (numerical, near `0.808517 + 85.699348 i`, value copied
from arXiv:2503.24275, which disputes it); Davenport–Heilbronn 1936 for zeros with `Re s > 1`.
Kept as a hypothesis here; certifying it is step B1. It is proved without hypotheses as
`dh_offLineZero` in `LeanClassics/DHZeroCert.lean` (a zero within `1/1000` of `0.808517182456637 + 85.699348485377592 i`,
so `Re s > 0.8075`). -/
def OffLineZero : Prop := ∃ s : ℂ, 1 / 2 < s.re ∧ dh s = 0

lemma not_zeroFreeRightOf_half (h : OffLineZero) : ¬ ZeroFreeRightOf dh (1 / 2) := by
  obtain ⟨s, hs, h0⟩ := h
  exact fun hz => hz s hs h0

/-- **Barrier for row 5.** If `dh` has an off-line zero, then `1/dh` does not continue holomorphically
to `Re s > 1/2`, although row 5's equivalence holds verbatim for `dh`. So any proof of RH through
row 5 must use a property of `ζ` that `dh` lacks (the Euler product); the functional equation
(`xiDH_one_sub`) and the Dirichlet series shape (`dh_eq_LSeries`) are not enough. -/
theorem not_inv_continuation_half (h : OffLineZero) :
    ¬ ∃ g : ℂ → ℂ, DifferentiableOn ℂ g {s | (1 / 2 : ℝ) < s.re} ∧
      ∃ σ₀ : ℝ, ∀ s : ℂ, σ₀ < s.re → g s * dh s = 1 := by
  rw [← zeroFreeRightOf_iff_inv_continuation dh (1 / 2) differentiable_dh.differentiableOn]
  exact not_zeroFreeRightOf_half h

/-- **Planted control for the generic row.** `s ↦ s - 1` has a zero at `s = 1`, right of `1/2`; the generic
equivalence must (and does) refuse a continuation of its inverse to `Re s > 1/2`. So the transfer theorem is
not vacuous: it detects a planted off-line zero, unconditionally. -/
theorem planted_zero_detected :
    ¬ ∃ g : ℂ → ℂ, DifferentiableOn ℂ g {s | (1 / 2 : ℝ) < s.re} ∧
      ∃ σ₀ : ℝ, ∀ s : ℂ, σ₀ < s.re → g s * (s - 1) = 1 := by
  rw [← zeroFreeRightOf_iff_inv_continuation (fun s : ℂ => s - 1) (1 / 2)
    ((differentiable_id.sub_const 1).differentiableOn)]
  intro h
  exact h 1 (by norm_num) (by simp)

end LeanClassics.DavenportHeilbronn
