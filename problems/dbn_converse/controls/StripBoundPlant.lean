import DbnConverse
-- Control for StripBound: the lines marked FAIL must each fail; nothing else may. Each is a near miss.
open DbnConverse DeBruijnNewman

-- 1. 7/8 instance with 1/4 in place of 9/32
example (H : OAIQuasiRH) : deBruijnNewmanConstant ≤ ((1 / 4 : ℝ) : EReal) := deBruijnNewmanConstant_le_nine_div_thirtyTwo H -- FAIL
-- 2. 7/8 instance claiming Platt–Trudgian's 0.2
example (H : OAIQuasiRH) : deBruijnNewmanConstant ≤ ((1 / 5 : ℝ) : EReal) := deBruijnNewmanConstant_le_nine_div_thirtyTwo H -- FAIL
-- 3. half-width b − 1/2 in place of 2b − 1
example {b : ℝ} (hb1 : 1 / 2 ≤ b) (hb : ZetaZeroFreeRight b) : deBruijnNewmanConstant ≤ (((b - 1 / 2) ^ 2 / 2 : ℝ) : EReal) := deBruijnNewmanConstant_le_of_zeroFreeRight hb1 hb -- FAIL
-- 4. the general bound with the side condition b ≥ 1/2 not supplied
example {b : ℝ} (hb : ZetaZeroFreeRight b) : deBruijnNewmanConstant ≤ (((2 * b - 1) ^ 2 / 2 : ℝ) : EReal) := deBruijnNewmanConstant_le_of_zeroFreeRight (by norm_num) hb -- FAIL
-- 5. strip theorem with D/4 in place of D/2
example {D : ℝ} (hD : 0 < D) (hH : ∀ w, H 0 w = 0 → w.im ^ 2 ≤ D) : D / 4 ∈ deBruijnNewmanSet := mem_deBruijnNewmanSet_of_strip hD hH -- FAIL
-- 6. Liu instance with the tracker b's value (0.28108), smaller than what bLiu gives
example (H : LiuHalfPlane) : deBruijnNewmanConstant ≤ ((85778807451717249 / 305175781250000000 : ℝ) : EReal) := deBruijnNewmanConstant_le_of_liu H -- FAIL
-- 7. the zero-free half-plane at 3/4 from the 7/8 hypothesis
example (H : OAIQuasiRH) : ZetaZeroFreeRight (3 / 4) := zetaZeroFreeRight_of_oai H -- FAIL

-- Positive controls: the true statements, retyped
example (H : OAIQuasiRH) : deBruijnNewmanConstant ≤ ((9 / 32 : ℝ) : EReal) := deBruijnNewmanConstant_le_nine_div_thirtyTwo H
example {b : ℝ} (hb1 : 1 / 2 ≤ b) (hb : ZetaZeroFreeRight b) : deBruijnNewmanConstant ≤ (((2 * b - 1) ^ 2 / 2 : ℝ) : EReal) := deBruijnNewmanConstant_le_of_zeroFreeRight hb1 hb
example {D : ℝ} (hD : 0 ≤ D) (hH : ∀ w, H 0 w = 0 → w.im ^ 2 ≤ D) : deBruijnNewmanConstant ≤ ((D / 2 : ℝ) : EReal) := deBruijnNewmanConstant_le_of_strip hD hH
