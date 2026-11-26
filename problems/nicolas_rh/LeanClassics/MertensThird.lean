import PrimeNumberTheoremAnd.IEANTN.Mertens

/-!
# Mertens' third theorem for the vendored `LeanClassics.Gronwall` (nicolas_rh replacement)

**This file is not a copy of `problems/lean_classics/LeanClassics/MertensThird.lean`.** That file proves
Mertens' third theorem from zeta23's Mertens first theorem, which does not build on this package's toolchain
(Lean v4.33.1, Mathlib v4.33.1 via Robin1984). This replacement states the one theorem the vendored
`LeanClassics/Gronwall.lean` uses, `MertensThird.tendsto_prod_div_log`, with the same name and type, and
proves it from `Mertens.E₃.bound''` (`∏_{p ≤ x}(1 − 1/p) ~ e^{−γ} / log x`) in the PrimeNumberTheoremAnd
fork that Robin1984 pins (kimihiro64/PrimeNumberTheoremAnd f8f58c7). The proof is the one in
`problems/pntplus_upstream/PNTUpstream/Gronwall.lean` (`tendsto_mertensProd_div_log`).
-/

open Real Finset Filter Asymptotics Topology

namespace LeanClassics.MertensThird

/-- **Mertens' third theorem**: `∏_{p ≤ x} (1 − 1/p)⁻¹ / log x → e^γ`. -/
theorem tendsto_prod_div_log :
    Tendsto (fun x : ℝ => (∏ p ∈ Finset.Icc 0 ⌊x⌋₊ with p.Prime, (1 - 1 / (p : ℝ))⁻¹) / Real.log x)
      atTop (𝓝 (Real.exp Real.eulerMascheroniConstant)) := by
  have h1 := Mertens.E₃.bound''.inv.div (IsEquivalent.refl (u := fun x : ℝ ↦ log x))
  have h2 : (fun x : ℝ ↦ (exp (-eulerMascheroniConstant) / log x)⁻¹ / log x) =ᶠ[atTop]
      fun _ ↦ exp eulerMascheroniConstant := by
    filter_upwards [eventually_gt_atTop 1] with x hx
    have : log x ≠ 0 := (log_pos hx).ne'
    rw [exp_neg]
    field_simp
  have h3 := (h1.congr_right h2).symm.tendsto_nhds tendsto_const_nhds
  refine h3.congr fun x ↦ ?_
  simp only [Pi.div_apply, Pi.inv_apply]
  congr 1
  rw [← prod_inv_distrib]
  refine prod_congr ?_ fun _ _ ↦ rfl
  ext p
  simp only [mem_filter, mem_Icc, mem_Ioc]
  constructor
  · rintro ⟨⟨-, h⟩, hp⟩; exact ⟨⟨Nat.zero_le _, h⟩, hp⟩
  · rintro ⟨⟨-, h⟩, hp⟩; exact ⟨⟨hp.pos, h⟩, hp⟩

end LeanClassics.MertensThird
