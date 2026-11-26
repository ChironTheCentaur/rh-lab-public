import LittlewoodFC
/-! PLANTED CONTROL: each of these must fail to compile (lines 6 and 11), the true restatement at the end must pass. -/
open LittlewoodFC

-- li(2) is not ≤ 0: positivity of the integrand must not be provable in the wrong direction
theorem plant1 : logIntegralTwo < 0 := LittlewoodFC.logIntegralTwo_nonneg

-- the first side is not finite
theorem plant2 :
    {m : ℕ | 2 ≤ m ∧ logIntegral (m : ℝ) < (Nat.primeCounting m : ℝ)}.Finite :=
  LittlewoodFC.littlewood_pi_minus_li_infinite_sign_changes.1

theorem true_restated :
    {m : ℕ | 2 ≤ m ∧ logIntegral (m : ℝ) < (Nat.primeCounting m : ℝ)}.Infinite ∧
      {n : ℕ | 2 ≤ n ∧ (Nat.primeCounting n : ℝ) < logIntegral (n : ℝ)}.Infinite :=
  LittlewoodFC.littlewood_pi_minus_li_infinite_sign_changes
