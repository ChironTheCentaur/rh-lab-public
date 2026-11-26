import LeanClassics.PartialLiBound
-- Control for PartialLiBound (per-zero bound for the partial Li assembly): every line marked FAIL must fail
-- (pinned in controls/plant_partial_li_bound.sh); the positive controls after them must not.
open Complex LeanClassics.PartialLi

-- 1. the pair bound without RH below T (an off-line zero below T is not charged)
example {ρ : ℂ} (hre0 : 0 < ρ.re) (hre1 : ρ.re < 1) {n : ℕ} {Y T : ℝ} (hY : 1 ≤ Y) (hYn : n * Y / (Y ^ 2 - 1 / 4) ≤ Real.pi) (hT : 0 < T) : posT n Y ρ - lossT n T ρ ≤ pair n ρ := pair_ge hre0 hre1 hY hYn hT (fun _ => by linarith) -- FAIL
-- 2. positivity without the cutoff condition nY/(Y² − 1/4) ≤ π
example {ρ : ℂ} (hre0 : 0 ≤ ρ.re) (hre1 : ρ.re ≤ 1) {n : ℕ} {Y : ℝ} (hY : 1 ≤ Y) (hγ : Y < |ρ.im|) : 4 * (n : ℝ) ^ 2 / Real.pi ^ 2 * (Y ^ 2 / (1 + Y ^ 2)) / ρ.im ^ 2 ≤ 2 * (1 - Real.cos (n * arg (1 - 1 / ρ))) := pos_le hre0 hre1 hY (by linarith) hγ -- FAIL
-- 3. the loss bound without the exponential factor
example {ρ : ℂ} (hre0 : 0 ≤ ρ.re) (hre1 : ρ.re ≤ 1) {T : ℝ} (hT : 0 < T) (hγ : T < |ρ.im|) (n : ℕ) : ‖1 - 1 / ρ‖ ^ n + (‖1 - 1 / ρ‖ ^ n)⁻¹ - 2 ≤ (n : ℝ) ^ 2 / (4 * ρ.im ^ 4) := by linarith [loss_le hre0 hre1 hT hγ n, Real.add_one_le_exp ((n : ℝ) / (2 * T ^ 2))] -- FAIL
-- 4. e^x + e^{−x} − 2 ≤ x² (no exponential)
example (x : ℝ) : Real.exp x + Real.exp (-x) - 2 ≤ x ^ 2 := by linarith [exp_add_exp_neg_sub_two_le x, Real.add_one_le_exp |x|] -- FAIL
-- 5. the loss vanishes off the line
example {ρ : ℂ} (h : ρ.re = 3 / 4) (n : ℕ) : ‖1 - 1 / ρ‖ ^ n + (‖1 - 1 / ρ‖ ^ n)⁻¹ - 2 = 0 := loss_eq_zero (by linarith) n -- FAIL

-- Positive controls: the true statements, retyped
example {ρ : ℂ} (hre0 : 0 < ρ.re) (hre1 : ρ.re < 1) {n : ℕ} {Y T : ℝ} (hY : 1 ≤ Y) (hYn : n * Y / (Y ^ 2 - 1 / 4) ≤ Real.pi) (hT : 0 < T) (hRH : |ρ.im| ≤ T → ρ.re = 1 / 2) : posT n Y ρ - lossT n T ρ ≤ pair n ρ := pair_ge hre0 hre1 hY hYn hT hRH
example {ρ : ℂ} (hre0 : 0 ≤ ρ.re) (hre1 : ρ.re ≤ 1) {T : ℝ} (hT : 0 < T) (hγ : T < |ρ.im|) (n : ℕ) : ‖1 - 1 / ρ‖ ^ n + (‖1 - 1 / ρ‖ ^ n)⁻¹ - 2 ≤ (n : ℝ) ^ 2 / (4 * ρ.im ^ 4) * Real.exp (n / (2 * T ^ 2)) := loss_le hre0 hre1 hT hγ n
example (x : ℝ) : Real.exp x + Real.exp (-x) - 2 ≤ x ^ 2 * Real.exp |x| := exp_add_exp_neg_sub_two_le x
