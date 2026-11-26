import LeanClassics.UnifyBridge
-- Control for UnifyBridge: every example before "Positive controls" MUST fail (lines pinned in
-- controls/plant_unify_bridge.sh); the positive controls after it MUST NOT.
open LeanClassics.SBMGen LeanClassics.QuasiRH LeanClassics.ZeroSum LeanClassics.UnifyBridge

-- 1. thirty-six rows
example (b : ℝ) : (bridgeRows b).length = 36 := rfl
-- 2. box without the height hypothesis: no γ bound
example {b T : ℝ} (hb : ZeroFreeRight b) (ρ : StripZero) (h : 1 / 2 < ρ.1.re) : T < |ρ.1.im| := (offLine_box hb (T := T) (fun _ _ _ _ _ => rfl) ρ h).2
-- 3. box with β strictly below b
example {b T : ℝ} (hb : ZeroFreeRight b) (hT : RHUpTo T) (ρ : StripZero) (h : 1 / 2 < ρ.1.re) : ρ.1.re < b := (offLine_box hb hT ρ h).1
-- 4. box with |γ| ≥ T replaced by |γ| > T + 1
example {b T : ℝ} (hb : ZeroFreeRight b) (hT : RHUpTo T) (ρ : StripZero) (h : 1 / 2 < ρ.1.re) : T + 1 < |ρ.1.im| := (offLine_box hb hT ρ h).2
-- 5. Li bound with T instead of T²
example {b T : ℝ} (hb1 : b < 1) (hT0 : 0 ≤ T) (hb : ZeroFreeRight b) (hT : RHUpTo T) (ρ : StripZero) (h : 1 / 2 < ρ.1.re) : LeanClassics.OffLine.liRate ρ ^ 2 - 1 ≤ (2 * b - 1) / ((1 - b) ^ 2 + T) := liRate_sq_sub_one_le hb1 hT0 hb hT ρ h
-- 6. Li bound without b < 1
example {b T : ℝ} (hT0 : 0 ≤ T) (hb : ZeroFreeRight b) (hT : RHUpTo T) (ρ : StripZero) (h : 1 / 2 < ρ.1.re) : LeanClassics.OffLine.liRate ρ ^ 2 - 1 ≤ (2 * b - 1) / ((1 - b) ^ 2 + T ^ 2) := liRate_sq_sub_one_le (by assumption) hT0 hb hT ρ h
-- 7. bridge rows at 13/15 from the 7/8 statement
example (H : OAIQuasiRH) : ∀ p ∈ bridgeRows (13 / 15), p := bridge_rows_of_oai H

-- Positive controls
example (b : ℝ) : (bridgeRows b).length = 35 := rfl
example {b T : ℝ} (hb : ZeroFreeRight b) (hT : RHUpTo T) (ρ : StripZero) (h : 1 / 2 < ρ.1.re) : ρ.1.re ≤ b ∧ T < |ρ.1.im| := offLine_box hb hT ρ h
example (b : ℝ) : List.TFAE (bridgeRows b) := bridge_tfae b
