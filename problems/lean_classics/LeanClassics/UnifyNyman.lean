/-
**Row 31 of the master statement: weighted Nyman–Beurling density.** `master_tfae_nyman b` appends to the thirty
rows of `UnifyMaster.master_tfae_full b` (as listed by `UnifyLiu.masterRows b`, which is checked definitionally
equal to them) the row

31. `1/2 ≤ b` and, for every `b < σ < 1`, `1` is a limit in `L²((0, 1), x^{2σ−1} dx)` of Nyman functions
    `∑ c_k {θ_k/x}`, `θ_k = 1/(k+1)`, `∑ c_k θ_k = 0` (`NymanB.NymanWeighted σ`).

The row holds for every real `b` (`NymanB.zeroFreeRight_iff_nymanRow`; the restriction `σ < 1` and the conjunct
`1/2 ≤ b` make it exact for `b ≥ 1` and `b < 1/2`). At `b = bLiu` (Liu's half-plane, `QuasiRH.LiuHalfPlane`) and
at `b = 7/8` (`QuasiRH.OAIQuasiRH`) it gives weighted Nyman density on every line `σ > b`, including `σ ≥ 1`
(`nymanWeighted_of_liu`, `nymanWeighted_of_oai`). The mathematics is Beurling's (1955); the instance at `bLiu`
is conditional on Liu's half-plane (arXiv:2610.12234, not yet refereed).
-/
import LeanClassics.NymanZeroFree
import LeanClassics.UnifyLiu

noncomputable section

namespace LeanClassics.UnifyNyman

open LeanClassics.SBMGen LeanClassics.UnifyLiu LeanClassics.NymanB

/-- Row 31: `1/2 ≤ b` and weighted Nyman density on every line `b < σ < 1`. -/
def nymanRow (b : ℝ) : Prop := 1 / 2 ≤ b ∧ ∀ σ : ℝ, b < σ → σ < 1 → NymanWeighted σ

/-- **The master statement, thirty-one ways.** For every real `b`, the thirty rows of
`UnifyMaster.master_tfae_full b` and weighted Nyman–Beurling density are equivalent. -/
theorem master_tfae_nyman (b : ℝ) : List.TFAE (masterRows b ++ [nymanRow b]) := by
  have h := master_tfae_rows b
  have h0 : ZeroFreeRight b ∈ masterRows b := List.mem_cons_self
  have key : ∀ p ∈ masterRows b ++ [nymanRow b], (p ↔ ZeroFreeRight b) := by
    intro p hp
    rcases List.mem_append.mp hp with hp | hp
    · exact h p hp _ h0
    · rw [List.mem_singleton.mp hp]; exact (zeroFreeRight_iff_nymanRow b).symm
  intro p hp q hq
  exact (key p hp).trans (key q hq).symm

/-- Row 31 is the last of the thirty-one. -/
theorem nymanRow_mem (b : ℝ) : nymanRow b ∈ masterRows b ++ [nymanRow b] :=
  List.mem_append_right _ List.mem_cons_self

/-- **All thirty-one rows hold at `bLiu`**, given Liu's half-plane. -/
theorem master_rows_nyman_of_liu (H : QuasiRH.LiuHalfPlane) :
    ∀ p ∈ masterRows QuasiRH.bLiu ++ [nymanRow QuasiRH.bLiu], p :=
  fun p hp => (master_tfae_nyman QuasiRH.bLiu (ZeroFreeRight QuasiRH.bLiu)
    (List.mem_append_left _ List.mem_cons_self) p hp).1 (QuasiRH.zeroFreeRight_of_liu H)

/-- **Weighted Nyman density on every line `σ > bLiu`** (`bLiu = 0.874957019420098947`), given Liu's
half-plane. -/
theorem nymanWeighted_of_liu (H : QuasiRH.LiuHalfPlane) :
    ∀ σ : ℝ, QuasiRH.bLiu < σ → NymanWeighted σ :=
  fun _ hσ => nymanWeighted_of_zeroFreeRight (QuasiRH.zeroFreeRight_of_liu H)
    (by norm_num [QuasiRH.bLiu]) hσ

/-- **Weighted Nyman density on every line `σ > 7/8`**, given the OpenAI quasi-RH half-plane. -/
theorem nymanWeighted_of_oai (H : QuasiRH.OAIQuasiRH) :
    ∀ σ : ℝ, 7 / 8 < σ → NymanWeighted σ :=
  fun _ hσ => nymanWeighted_of_zeroFreeRight (QuasiRH.zeroFreeRight_of_oai H) (by norm_num) hσ

end LeanClassics.UnifyNyman
