import LeanClassics.UnifyNyman
-- Control for NymanZeroFree/UnifyNyman: every example before "Positive controls" MUST fail (lines are pinned in
-- controls/plant_nyman_zerofree.sh); the positive controls after it MUST NOT.
open MeasureTheory Set LeanClassics.SBMGen LeanClassics.QuasiRH LeanClassics.NymanB LeanClassics.UnifyLiu
  LeanClassics.UnifyNyman

-- 1. the criterion with the lines shifted right by 1/100
example {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b < 1) :
    ZeroFreeRight b ↔ ∀ σ : ℝ, b + 1 / 100 < σ → NymanWeighted σ := zeroFreeRight_iff_nymanWeighted hb0 hb1
-- 2. density on lines left of bLiu
example (H : LiuHalfPlane) : ∀ σ : ℝ, bLiu - 1 / 100 < σ → NymanWeighted σ := nymanWeighted_of_liu H
-- 3. the plus list has 30 rows
example (b : ℝ) : (masterRows b ++ [nymanRow b]).length = 30 := rfl
-- 4. Plancherel with the weight x^{2σ} instead of x^{2σ−1}
example {g : ℝ → ℂ} (hg : Measurable g) {B : ℝ} (hB : ∀ x ∈ Ioc (0 : ℝ) 1, ‖g x‖ ≤ B) {σ : ℝ}
    (hσ : 1 / 2 ≤ σ) : ∫ x in Ioc (0 : ℝ) 1, ‖g x‖ ^ 2 * x ^ (2 * σ) =
      ∫ ξ : ℝ, ‖∫ x in Ioc (0 : ℝ) 1, g x * (x : ℂ) ^ (sB σ ξ - 1)‖ ^ 2 :=
  integral_norm_sq_mellin_weighted hg hB hσ
-- 5. monotonicity in the wrong direction
example {σ σ' : ℝ} (h : NymanWeighted σ) (hσ : σ' ≤ σ) (hσ0 : 0 < σ) : NymanWeighted σ' := h.mono hσ hσ0
-- 6. the row with the conjunct 1/2 ≤ b dropped
example (b : ℝ) : ZeroFreeRight b ↔ ∀ σ : ℝ, b < σ → σ < 1 → NymanWeighted σ := zeroFreeRight_iff_nymanRow b
-- 7. density at bLiu with no half-plane assumed
example : ∀ σ : ℝ, bLiu < σ → NymanWeighted σ := nymanWeighted_of_liu (by assumption)

-- Positive controls: the true statements, retyped, are accepted.
example {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b < 1) :
    ZeroFreeRight b ↔ ∀ σ : ℝ, b < σ → NymanWeighted σ := zeroFreeRight_iff_nymanWeighted hb0 hb1
example (H : LiuHalfPlane) : ∀ σ : ℝ, bLiu < σ → NymanWeighted σ := nymanWeighted_of_liu H
example (b : ℝ) : (masterRows b ++ [nymanRow b]).length = 31 := rfl
example {g : ℝ → ℂ} (hg : Measurable g) {B : ℝ} (hB : ∀ x ∈ Ioc (0 : ℝ) 1, ‖g x‖ ≤ B) {σ : ℝ}
    (hσ : 1 / 2 ≤ σ) : ∫ x in Ioc (0 : ℝ) 1, ‖g x‖ ^ 2 * x ^ (2 * σ - 1) =
      ∫ ξ : ℝ, ‖∫ x in Ioc (0 : ℝ) 1, g x * (x : ℂ) ^ (sB σ ξ - 1)‖ ^ 2 :=
  integral_norm_sq_mellin_weighted hg hB hσ
example {σ σ' : ℝ} (h : NymanWeighted σ) (hσ : σ ≤ σ') (hσ0 : 0 < σ) : NymanWeighted σ' := h.mono hσ hσ0
example (b : ℝ) : ZeroFreeRight b ↔ 1 / 2 ≤ b ∧ ∀ σ : ℝ, b < σ → σ < 1 → NymanWeighted σ :=
  zeroFreeRight_iff_nymanRow b
example (b : ℝ) : List.TFAE (masterRows b ++ [nymanRow b]) := master_tfae_nyman b
example (H : LiuHalfPlane) : nymanRow bLiu := master_rows_nyman_of_liu H _ (nymanRow_mem bLiu)
example (H : OAIQuasiRH) : ∀ σ : ℝ, 7 / 8 < σ → NymanWeighted σ := nymanWeighted_of_oai H
example : RiemannHypothesis ↔ NymanWeighted (1 / 2) := riemannHypothesis_iff_nymanWeighted_half
