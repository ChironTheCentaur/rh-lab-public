/-
**The bridge statement: every row in one list, and the joint box for an off-line zero.**

Until now the half-plane equivalences were spread over four files, each appending to `UnifyMaster.master_tfae_full b`
(listed as `UnifyLiu.masterRows b`): `UnifySharp` (+2 sharp ψ, θ rows), `UnifyNyman` (+1 weighted Nyman row),
`LiLineHalfPlane` (+2: Li-line and SBM rows). `bridge_tfae b` puts all thirty-five in one list (`bridgeRows b`), for
every real b, and `bridge_rows_of_liu` / `bridge_rows_of_oai` instantiate it at Liu's b and at 7/8.

Consequences that are implications only (not equivalences, so not rows) and hold at the same b:
`NymanExponent.nymanWeighted_rate_sharp` (rate 2(σ − b) − η), `SquarefreeHalfPlane.card_squarefree_sub_le_of_zeroFreeRight`
(error N^{1/(3−b)+ε}), and the explicit constants of `PsiSharpConst`.

**The joint box** (`offLine_box`). Given a zero-free half-plane `ZeroFreeRight b` and RH verified to height T
(`RHUpTo T`, a named hypothesis: the Platt–Trudgian computation is external interval numerics with no Lean proof
anywhere), every zero ρ with Re ρ > 1/2 has Re ρ ≤ b and |Im ρ| > T (instances at Liu's b and at 7/8 below; the
tightest b we hold, 8733819666133/10¹³, is proved in problems/qrh1_trk_uncond on another Mathlib and plugs in the
same way). `liRate_sq_sub_one_le` turns the box into the Li-visibility bound of `OffLine.liRate_sq`:
(|ρ|/|1 − ρ|)² − 1 ≤ (2b − 1)/((1 − b)² + T²).

Every row of `bridgeRows b` is equivalent to `ZeroFreeRight b` (that is what `bridge_iff` says), so adding rows never
shrinks the box: the box is the product of one β-constraint and one γ-constraint. Nothing here is new mathematics.
-/
import LeanClassics.UnifySharp
import LeanClassics.UnifyNyman
import LeanClassics.LiLineHalfPlane
import LeanClassics.OffLineZero

open Complex Filter Asymptotics

noncomputable section

namespace LeanClassics.UnifyBridge

open LeanClassics.SBMGen LeanClassics.UnifyLiu LeanClassics.QuasiRH LeanClassics.ZeroSum

/-- The two sharp rows of `UnifySharp.master_tfae_sharp` (text copied from that file by script). -/
def sharpRows (b : ℝ) : List Prop :=
  [(fun x : ℝ => Chebyshev.psi x - x) =O[atTop] fun x : ℝ => x ^ b * Real.log x ^ 2,
   (fun x : ℝ => Chebyshev.theta x - x) =O[atTop] fun x : ℝ => x ^ b * Real.log x ^ 2]

/-- **The thirty-five rows**: the thirty of `master_tfae_full b`, the two sharp rows, the Nyman row, the Li-line row
and the SBM row. -/
def bridgeRows (b : ℝ) : List Prop :=
  masterRows b ++ sharpRows b ++
    [UnifyNyman.nymanRow b, LiLineHalfPlane.liLineRow b, LiLineHalfPlane.sbmRow b]

theorem bridgeRows_length (b : ℝ) : (bridgeRows b).length = 35 := rfl

/-- Every row is equivalent to `ZeroFreeRight b`. -/
theorem bridge_iff (b : ℝ) : ∀ p ∈ bridgeRows b, (p ↔ ZeroFreeRight b) := by
  have hs := UnifySharp.master_tfae_sharp b
  have hn := UnifyNyman.master_tfae_nyman b
  have h0 : ZeroFreeRight b ∈ masterRows b := List.mem_cons_self
  intro p hp
  rcases List.mem_append.mp hp with hp | hp
  · exact hs p hp _ (List.mem_append_left _ h0)
  · rcases List.mem_cons.mp hp with rfl | hp
    · exact hn _ (List.mem_append_right _ List.mem_cons_self) _ (List.mem_append_left _ h0)
    rcases List.mem_cons.mp hp with rfl | hp
    · exact (LiLineHalfPlane.zeroFreeRight_iff_liLineRow b).symm
    rw [List.mem_singleton.mp hp]
    exact (LiLineHalfPlane.zeroFreeRight_iff_sbmRow b).symm

/-- **The bridge statement**: for every real b, thirty-five conditions are equivalent. -/
theorem bridge_tfae (b : ℝ) : List.TFAE (bridgeRows b) :=
  fun p hp q hq => (bridge_iff b p hp).trans (bridge_iff b q hq).symm

theorem bridge_rows_of_zeroFreeRight {b : ℝ} (hb : ZeroFreeRight b) : ∀ p ∈ bridgeRows b, p :=
  fun p hp => (bridge_iff b p hp).2 hb

/-- All thirty-five rows hold at `bLiu`, given Liu's half-plane. -/
theorem bridge_rows_of_liu (H : LiuHalfPlane) : ∀ p ∈ bridgeRows bLiu, p :=
  bridge_rows_of_zeroFreeRight (zeroFreeRight_of_liu H)

/-- All thirty-five rows hold at 7/8, given openai/math's quasi-RH. -/
theorem bridge_rows_of_oai (H : OAIQuasiRH) : ∀ p ∈ bridgeRows (7 / 8), p :=
  bridge_rows_of_zeroFreeRight (zeroFreeRight_of_oai H)

/-! ### The joint box -/

/-- RH verified to height `T`: every zero in the critical strip with `|Im ρ| ≤ T` is on the line. A named hypothesis;
Platt–Trudgian (2021, interval numerics, not machine-checked) state it for `T = platt_trudgian_height`. The same text
as `Speiser.Converse.RHUpTo` (problems/speiser, a separate package, where `rhUpTo_twelve` proves it for T = 12). -/
def RHUpTo (T : ℝ) : Prop :=
  ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → |ρ.im| ≤ T → ρ.re = 1 / 2

/-- H₀ = 3,000,175,332,800 (problems/rh_up_to/INCUMBENTS.md, copied by script; SECONDARY there). -/
def platt_trudgian_height : ℝ := 3000175332800

/-- **The joint box.** If ζ has no zero right of `b` and RH holds to height `T`, a zero right of the line lies in
`1/2 < Re ρ ≤ b`, `|Im ρ| > T`. -/
theorem offLine_box {b T : ℝ} (hb : ZeroFreeRight b) (hT : RHUpTo T) (ρ : StripZero) (h : 1 / 2 < ρ.1.re) :
    ρ.1.re ≤ b ∧ T < |ρ.1.im| := by
  refine ⟨hb ρ.1 ρ.2.1, ?_⟩
  by_contra hle
  have := hT ρ.1 ρ.2.1 ρ.2.2.1 ρ.2.2.2 (not_lt.mp hle)
  linarith

/-- The box at Liu's b. -/
theorem offLine_box_liu (H : LiuHalfPlane) {T : ℝ} (hT : RHUpTo T) (ρ : StripZero) (h : 1 / 2 < ρ.1.re) :
    ρ.1.re ≤ bLiu ∧ T < |ρ.1.im| :=
  offLine_box (zeroFreeRight_of_liu H) hT ρ h

/-- The box at 7/8. -/
theorem offLine_box_oai (H : OAIQuasiRH) {T : ℝ} (hT : RHUpTo T) (ρ : StripZero) (h : 1 / 2 < ρ.1.re) :
    ρ.1.re ≤ 7 / 8 ∧ T < |ρ.1.im| :=
  offLine_box (zeroFreeRight_of_oai H) hT ρ h

/-- **What the box tells Li's criterion.** For a zero in the box of `offLine_box` (with `b < 1`, `0 ≤ T`), the Li rate
of `OffLine.liRate_sq` satisfies (|ρ|/|1 − ρ|)² − 1 ≤ (2b − 1)/((1 − b)² + T²). -/
theorem liRate_sq_sub_one_le {b T : ℝ} (hb1 : b < 1) (hT0 : 0 ≤ T) (hb : ZeroFreeRight b) (hT : RHUpTo T)
    (ρ : StripZero) (h : 1 / 2 < ρ.1.re) :
    OffLine.liRate ρ ^ 2 - 1 ≤ (2 * b - 1) / ((1 - b) ^ 2 + T ^ 2) := by
  obtain ⟨hβ, hγ⟩ := offLine_box hb hT ρ h
  rw [OffLine.liRate_sq, add_sub_cancel_left]
  have hγ2 : T ^ 2 ≤ ρ.1.im ^ 2 := by
    rw [← sq_abs ρ.1.im]
    exact pow_le_pow_left₀ hT0 hγ.le 2
  have h1 : (1 - b) ^ 2 ≤ (1 - ρ.1.re) ^ 2 :=
    pow_le_pow_left₀ (by linarith) (by linarith) 2
  have hd : 0 < (1 - b) ^ 2 + T ^ 2 := by
    have : 0 < (1 - b) ^ 2 := pow_pos (by linarith) 2
    linarith [sq_nonneg T]
  have hdle : (1 - b) ^ 2 + T ^ 2 ≤ (1 - ρ.1.re) ^ 2 + ρ.1.im ^ 2 := by linarith
  rw [div_le_div_iff₀ (lt_of_lt_of_le hd hdle) hd]
  calc (2 * ρ.1.re - 1) * ((1 - b) ^ 2 + T ^ 2)
      ≤ (2 * b - 1) * ((1 - b) ^ 2 + T ^ 2) :=
        mul_le_mul_of_nonneg_right (by linarith) hd.le
    _ ≤ (2 * b - 1) * ((1 - ρ.1.re) ^ 2 + ρ.1.im ^ 2) :=
        mul_le_mul_of_nonneg_left hdle (by linarith)

end LeanClassics.UnifyBridge
