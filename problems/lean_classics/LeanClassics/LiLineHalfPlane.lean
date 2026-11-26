/-
**The Sekatskii line criterion and the SBM integral at Liu's half-plane and at 7/8.**

`SekatskiiLine.zeroFreeRight_iff_liCoeffLine_nonneg` (a < b) and `SBMGen.zeroFreeRight_iff_sbm_mul` /
`SBMGen.zeroFreeRight_iff_sbm` (1/2 ≤ b < 1) hold at every b. Here they are instantiated:

* at b = `QuasiRH.bLiu`, given Liu's zero-free half-plane (`QuasiRH.LiuHalfPlane`);
* at b = 7/8, given openai/math's quasi-RH (`QuasiRH.OAIQuasiRH`), and also given Liu's half-plane
  (bLiu < 7/8, so Liu's statement implies the 7/8 one);
* on the reflected side: k_n(1 − b, a) ≥ 0 for every a > 1 − b (the a > b branch of the line family).

Both hypotheses are the verbatim statements that `problems/qrh1_liu_uncond` and `problems/qrh1_uncond` discharge
with Lean proofs; in this package they stay hypotheses, as in `QuasiRH` and `UnifyLiu`.

`master_tfae_plus b` appends two rows to the thirty of `UnifyMaster.master_tfae_full b` (as listed in
`UnifyLiu.masterRows`): the Li-line row "k_n(b, a) ≥ 0 for every a < b and n ≥ 1", and the SBM row
"1/2 ≤ b and, if b < 1, the SBM equality for every a > 0". The SBM row is guarded by `b < 1` because
`ZeroFreeRight b` is true for every b ≥ 1 while the SBM theorem is only stated for b < 1.

Nothing here is new mathematics: these are instances of library theorems at specific b.
-/
import LeanClassics.SekatskiiLine
import LeanClassics.UnifyLiu

open Complex Filter Topology Real

noncomputable section

namespace LeanClassics.LiLineHalfPlane

open LeanClassics.SBMGen LeanClassics.SekatskiiLine LeanClassics.QuasiRH

/-! ### General b: two more rows of the master TFAE -/

/-- The Li-line row at b: k_n(b, a) ≥ 0 for every a < b and every n ≥ 1. -/
def liLineRow (b : ℝ) : Prop := ∀ a : ℝ, a < b → ∀ n : ℕ, 1 ≤ n → 0 ≤ liCoeffLine b a n

/-- The SBM integral equality (Theorem 3 form) on the line Re s = b, with parameter a. -/
def sbmEq (b a : ℝ) : Prop :=
  a / π * ∫ t : ℝ,
      Real.log ‖riemannZeta ((b : ℂ) + (t : ℂ) * I) * ((b : ℂ) - 1 + (t : ℂ) * I)‖ / (a ^ 2 + t ^ 2)
    = Real.log ‖riemannZeta ((a : ℂ) + b) * ((a : ℂ) + b - 1)‖

/-- The SBM row at b: 1/2 ≤ b and, if b < 1, the SBM equality holds for every a > 0. -/
def sbmRow (b : ℝ) : Prop := 1 / 2 ≤ b ∧ (b < 1 → ∀ a : ℝ, 0 < a → sbmEq b a)

theorem zeroFreeRight_iff_liLineRow (b : ℝ) : ZeroFreeRight b ↔ liLineRow b := by
  refine ⟨fun h a ha n _ => liCoeffLine_nonneg ha h n, fun h => ?_⟩
  exact (zeroFreeRight_iff_liCoeffLine_nonneg (show b - 1 < b by linarith)).2 (h (b - 1) (by linarith))

theorem zeroFreeRight_iff_sbmRow (b : ℝ) : ZeroFreeRight b ↔ sbmRow b := by
  constructor
  · intro h
    refine ⟨Abscissa.half_le_of_zeroFreeRight h, fun hb1 a ha => ?_⟩
    exact (zeroFreeRight_iff_sbm_mul ha (Abscissa.half_le_of_zeroFreeRight h) hb1).1 h
  · rintro ⟨hb, hrow⟩
    rcases lt_or_ge b 1 with hb1 | hb1
    · exact (zeroFreeRight_iff_sbm_mul one_pos hb hb1).2 (hrow hb1 1 one_pos)
    · exact Abscissa.zeroFreeRight_of_one_le hb1

/-- Every member of a list is equivalent to one fixed `P`: then the list is TFAE. (Stated from the definition of
`List.TFAE`, so it does not depend on the TFAE API of a particular Mathlib.) -/
theorem tfae_of_forall_iff {l : List Prop} {P : Prop} (h : ∀ p ∈ l, P ↔ p) : List.TFAE l :=
  fun p hp q hq => (h p hp).symm.trans (h q hq)

/-- The thirty-two rows: `UnifyLiu.masterRows b` followed by the Li-line row and the SBM row. -/
def masterRowsPlus (b : ℝ) : List Prop := UnifyLiu.masterRows b ++ [liLineRow b, sbmRow b]

/-- **The master TFAE with the Li-line and SBM rows appended**, for every real b. -/
theorem master_tfae_plus (b : ℝ) : List.TFAE (masterRowsPlus b) := by
  refine tfae_of_forall_iff (P := ZeroFreeRight b) fun p hp => ?_
  rcases List.mem_append.1 hp with hp | hp
  · exact UnifyLiu.master_tfae_rows b (ZeroFreeRight b) List.mem_cons_self p hp
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact zeroFreeRight_iff_liLineRow b
    · exact zeroFreeRight_iff_sbmRow b

/-- A zero-free half-plane Re s > b makes all thirty-two rows true. -/
theorem master_rows_plus_of_zeroFreeRight {b : ℝ} (hb : ZeroFreeRight b) : ∀ p ∈ masterRowsPlus b, p :=
  fun p hp => (master_tfae_plus b (ZeroFreeRight b) (List.mem_append_left _ List.mem_cons_self) p hp).1 hb

/-! ### b = bLiu, given Liu's half-plane -/

theorem bLiu_bounds : 1 / 2 ≤ bLiu ∧ bLiu < 7 / 8 := by
  constructor <;> norm_num [bLiu]

/-- **Li-type positivity at Liu's b**: k_n(bLiu, a) ≥ 0 for every a < bLiu and every n. -/
theorem liCoeffLine_nonneg_of_liu (H : LiuHalfPlane) {a : ℝ} (ha : a < bLiu) (n : ℕ) :
    0 ≤ liCoeffLine bLiu a n :=
  liCoeffLine_nonneg ha (zeroFreeRight_of_liu H) n

/-- The reflected side at Liu's b: k_n(1 − bLiu, a) ≥ 0 for every a > 1 − bLiu and every n ≥ 1. -/
theorem liCoeffLine_reflect_nonneg_of_liu (H : LiuHalfPlane) {a : ℝ} (ha : 1 - bLiu < a) (n : ℕ)
    (hn : 1 ≤ n) : 0 ≤ liCoeffLine (1 - bLiu) a n := by
  have h := zeroFreeRight_one_sub_iff_liCoeffLine_nonneg ha
  rw [sub_sub_cancel] at h
  exact h.1 (zeroFreeRight_of_liu H) n hn

/-- **SBM equality (Theorem 3 form) on Re s = bLiu**, for every a > 0, given Liu's half-plane. -/
theorem sbm_mul_of_liu (H : LiuHalfPlane) {a : ℝ} (ha : 0 < a) : sbmEq bLiu a :=
  (zeroFreeRight_iff_sbm_mul ha bLiu_bounds.1 (by linarith [bLiu_bounds.2])).1 (zeroFreeRight_of_liu H)

/-- **SBM equality (Theorem 2 form, Merlini) on Re s = bLiu**, for every a > 0 with a + bLiu ≠ 1. -/
theorem sbm_of_liu (H : LiuHalfPlane) {a : ℝ} (ha : 0 < a) (hab : a + bLiu ≠ 1) :
    a / π * ∫ t : ℝ, Real.log ‖riemannZeta ((bLiu : ℂ) + (t : ℂ) * I)‖ / (a ^ 2 + t ^ 2)
      = Real.log ‖riemannZeta ((a : ℂ) + bLiu) * ((a : ℂ) + bLiu - 1) / ((a : ℂ) - bLiu + 1)‖ :=
  (zeroFreeRight_iff_sbm ha bLiu_bounds.1 (by linarith [bLiu_bounds.2]) hab).1 (zeroFreeRight_of_liu H)

/-- **All thirty-two rows hold at bLiu**, given Liu's half-plane. -/
theorem master_rows_plus_of_liu (H : LiuHalfPlane) : ∀ p ∈ masterRowsPlus bLiu, p :=
  master_rows_plus_of_zeroFreeRight (zeroFreeRight_of_liu H)

/-! ### b = 7/8, given openai/math's quasi-RH (or Liu's half-plane) -/

/-- Liu's half-plane implies the 7/8 one. -/
theorem zeroFreeRight_seven_eighths_of_liu (H : LiuHalfPlane) : ZeroFreeRight (7 / 8) :=
  Abscissa.zeroFreeRight_mono bLiu_bounds.2.le (zeroFreeRight_of_liu H)

theorem liCoeffLine_nonneg_of_oai (H : OAIQuasiRH) {a : ℝ} (ha : a < 7 / 8) (n : ℕ) :
    0 ≤ liCoeffLine (7 / 8) a n :=
  liCoeffLine_nonneg ha (zeroFreeRight_of_oai H) n

theorem liCoeffLine_reflect_nonneg_of_oai (H : OAIQuasiRH) {a : ℝ} (ha : 1 - 7 / 8 < a) (n : ℕ)
    (hn : 1 ≤ n) : 0 ≤ liCoeffLine (1 - 7 / 8) a n := by
  have h := zeroFreeRight_one_sub_iff_liCoeffLine_nonneg ha
  rw [sub_sub_cancel] at h
  exact h.1 (zeroFreeRight_of_oai H) n hn

theorem sbm_mul_of_oai (H : OAIQuasiRH) {a : ℝ} (ha : 0 < a) : sbmEq (7 / 8) a :=
  (zeroFreeRight_iff_sbm_mul ha (by norm_num) (by norm_num)).1 (zeroFreeRight_of_oai H)

theorem sbm_of_oai (H : OAIQuasiRH) {a : ℝ} (ha : 0 < a) (hab : a + 7 / 8 ≠ 1) :
    a / π * ∫ t : ℝ, Real.log ‖riemannZeta (((7 / 8 : ℝ) : ℂ) + (t : ℂ) * I)‖ / (a ^ 2 + t ^ 2)
      = Real.log ‖riemannZeta ((a : ℂ) + (7 / 8 : ℝ)) * ((a : ℂ) + (7 / 8 : ℝ) - 1)
          / ((a : ℂ) - (7 / 8 : ℝ) + 1)‖ :=
  (zeroFreeRight_iff_sbm ha (by norm_num) (by norm_num) hab).1 (zeroFreeRight_of_oai H)

theorem master_rows_plus_of_oai (H : OAIQuasiRH) : ∀ p ∈ masterRowsPlus (7 / 8), p :=
  master_rows_plus_of_zeroFreeRight (zeroFreeRight_of_oai H)

/-- The same 7/8 rows from Liu's half-plane alone. -/
theorem master_rows_plus_seven_eighths_of_liu (H : LiuHalfPlane) : ∀ p ∈ masterRowsPlus (7 / 8), p :=
  master_rows_plus_of_zeroFreeRight (zeroFreeRight_seven_eighths_of_liu H)

end LeanClassics.LiLineHalfPlane
