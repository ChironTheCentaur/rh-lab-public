import LeanClassics.Nicolas
-- Control for the Nicolas batch: this file MUST fail with four errors, one per wrong statement.
-- Each states a near miss of a proved theorem and tries to close it with that theorem.
open Real Filter Topology LeanClassics.Nicolas

-- 1. a wrong value of N_5 (true value 2310)
example : primorialK 5 = 2311 := by
  rw [primorialK_five]

-- 2. the champion inequality reversed
example {n : ℕ} (hn : n ≠ 0) :
    (primorialK n.primeFactors.card : ℝ) / (primorialK n.primeFactors.card).totient ≤
      (n : ℝ) / n.totient :=
  div_totient_le_primorialK hn

-- 3. a wrong limit (e^γ replaced by 1)
example : Tendsto (fun k => (primorialK k : ℝ) / (primorialK k).totient /
    log (log (primorialK k))) atTop (𝓝 1) :=
  tendsto_primorialK_div

-- 4. the criterion with a non-strict inequality
example : NicolasStatement ↔ ∀ x : ℝ, 2 ≤ x → nicolasFunction x ≤ 1 :=
  nicolasStatement_iff
