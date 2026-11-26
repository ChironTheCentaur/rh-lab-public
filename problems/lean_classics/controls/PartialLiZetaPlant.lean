import LeanClassics.PartialLiZeta
-- Control for PartialLiZeta / PartialLiNumeric (partial Li under RH(T)): every line marked FAIL must fail (pinned
-- in controls/plant_partial_li_zeta.sh); the positive controls after them must not.
open LeanClassics.Li LeanClassics.ZeroSum LeanClassics.PartialLi

-- 1. one index past n* = 486·10²⁴
example (hRH : ∀ ρ : StripZero, |ρ.1.im| ≤ 3 * 10 ^ 12 → ρ.1.re = 1 / 2) (hN : ∀ t, Real.exp 1 ≤ t → |zcount t - 2 * Mf t| ≤ 2 * Ef t) : 0 < liCoeff (486 * 10 ^ 24 + 1) := liCoeff_pos_of_RH_3e12 hRH hN (by norm_num) (by norm_num) -- FAIL
-- 2. n = 0 (λ₀ = 0)
example (hRH : ∀ ρ : StripZero, |ρ.1.im| ≤ 3 * 10 ^ 12 → ρ.1.re = 1 / 2) (hN : ∀ t, Real.exp 1 ≤ t → |zcount t - 2 * Mf t| ≤ 2 * Ef t) : 0 < liCoeff 0 := liCoeff_pos_of_RH_3e12 hRH hN (by norm_num) (by norm_num) -- FAIL
-- 3. the general theorem without RH(T)
example {nstar : ℕ} {Y T : ℝ} (hY : Real.exp 1 ≤ Y) (hYn : nstar * Y / (Y ^ 2 - 1 / 4) ≤ Real.pi) (hT : 2 * Real.pi ≤ T) (hN : ∀ t, Real.exp 1 ≤ t → |zcount t - 2 * Mf t| ≤ 2 * Ef t) (hcrit : Real.exp (nstar / (2 * T ^ 2)) / 4 * S4two T < 4 / Real.pi ^ 2 * (Y ^ 2 / (1 + Y ^ 2)) * S2two Y) {n : ℕ} (hn1 : 1 ≤ n) (hn : n ≤ nstar) : 0 < liCoeff n := liCoeff_pos_of_RH_upTo hY hYn hT (fun ρ _ => by linarith) hN hcrit hn1 hn -- FAIL
-- 4. the quantitative bound with the loss term dropped
example {n : ℕ} {Y T : ℝ} (hY : Real.exp 1 ≤ Y) (hYn : n * Y / (Y ^ 2 - 1 / 4) ≤ Real.pi) (hT : 2 * Real.pi ≤ T) (hRH : ∀ ρ : StripZero, |ρ.1.im| ≤ T → ρ.1.re = 1 / 2) (hN : ∀ t, Real.exp 1 ≤ t → |zcount t - 2 * Mf t| ≤ 2 * Ef t) : (n : ℝ) ^ 2 * (4 / Real.pi ^ 2 * (Y ^ 2 / (1 + Y ^ 2)) * S2two Y) ≤ 2 * liCoeff n := by linarith [two_liCoeff_ge hY hYn hT hRH hN] -- FAIL
-- 5. the numeric step must discriminate: with e^32 in place of e^27 the same norm_num must fail
example : (2.7182818286 : ℝ) ^ 32 / 4 * (((29 - 1) / 3 + 1 / 9) / (3.141592 * Tpl ^ 3) + (8 / 5 * 29 + 221 / 5) / Tpl ^ 4) < 4 / 3.141593 ^ 2 * ((10 : ℝ) ^ 52 / (1 + 10 ^ 52)) * ((60 - 2 + 1) / (3.141593 * Ypl) - (8 / 5 * 100 + 222 / 5) / Ypl ^ 2) := by unfold Tpl Ypl; norm_num -- FAIL

-- Positive controls: the true statements, retyped
example (hRH : ∀ ρ : StripZero, |ρ.1.im| ≤ 3 * 10 ^ 12 → ρ.1.re = 1 / 2) (hN : ∀ t, Real.exp 1 ≤ t → |zcount t - 2 * Mf t| ≤ 2 * Ef t) : 0 < liCoeff (486 * 10 ^ 24) := liCoeff_pos_of_RH_3e12 hRH hN (by norm_num) le_rfl
example (hRH : ∀ ρ : StripZero, |ρ.1.im| ≤ 3 * 10 ^ 12 → ρ.1.re = 1 / 2) (hN : ∀ t, Real.exp 1 ≤ t → |zcount t - 2 * Mf t| ≤ 2 * Ef t) : 0 < liCoeff 1 := liCoeff_pos_of_RH_3e12 hRH hN le_rfl (by norm_num)
example : (2.7182818286 : ℝ) ^ 27 / 4 * (((29 - 1) / 3 + 1 / 9) / (3.141592 * Tpl ^ 3) + (8 / 5 * 29 + 221 / 5) / Tpl ^ 4) < 4 / 3.141593 ^ 2 * ((10 : ℝ) ^ 52 / (1 + 10 ^ 52)) * ((60 - 2 + 1) / (3.141593 * Ypl) - (8 / 5 * 100 + 222 / 5) / Ypl ^ 2) := by unfold Tpl Ypl; norm_num
