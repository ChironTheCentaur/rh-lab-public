import LeanClassics.RamanujanCriterion
open Real LeanClassics.Ramanujan
-- Planted control for the vendored criterion (rung L1). Errors expected at exactly the `bad` lines.
-- ok1: the criterion as stated, applied to its hypotheses.
example (m M xa x0 : ℝ) (h1 : 1 < xa) (hl : ∀ x > xa, x * ∑ k ∈ Finset.range 5, (k.factorial / log x ^ (k + 1)) + (m * x / log x ^ 6) < pi x) (hu : ∀ x > exp 1 * xa, pi x < x * ∑ k ∈ Finset.range 5, (k.factorial / log x ^ (k + 1)) + (M * x / log x ^ 6)) (h0 : x0 ≥ exp 1 * xa) (hc : ∀ ⦃x : ℝ⦄, x > x0 → ε M x - εlower m xa x < log x) : ∀ x > x0, pi x ^ 2 < exp 1 * x / log x * pi (x / exp 1) := criterion m M xa x0 h1 hl hu h0 hc
-- bad1: hcrit reversed.
example (m M xa x0 : ℝ) (h1 : 1 < xa) (hl : ∀ x > xa, x * ∑ k ∈ Finset.range 5, (k.factorial / log x ^ (k + 1)) + (m * x / log x ^ 6) < pi x) (hu : ∀ x > exp 1 * xa, pi x < x * ∑ k ∈ Finset.range 5, (k.factorial / log x ^ (k + 1)) + (M * x / log x ^ 6)) (h0 : x0 ≥ exp 1 * xa) (hc : ∀ ⦃x : ℝ⦄, x > x0 → log x < ε M x - εlower m xa x) : ∀ x > x0, pi x ^ 2 < exp 1 * x / log x * pi (x / exp 1) := criterion m M xa x0 h1 hl hu h0 hc
-- bad2: conclusion claimed from xa instead of x0.
example (m M xa x0 : ℝ) (h1 : 1 < xa) (hl : ∀ x > xa, x * ∑ k ∈ Finset.range 5, (k.factorial / log x ^ (k + 1)) + (m * x / log x ^ 6) < pi x) (hu : ∀ x > exp 1 * xa, pi x < x * ∑ k ∈ Finset.range 5, (k.factorial / log x ^ (k + 1)) + (M * x / log x ^ 6)) (h0 : x0 ≥ exp 1 * xa) (hc : ∀ ⦃x : ℝ⦄, x > x0 → ε M x - εlower m xa x < log x) : ∀ x > xa, pi x ^ 2 < exp 1 * x / log x * pi (x / exp 1) := criterion m M xa x0 h1 hl hu h0 hc
-- bad3: a false hcrit instance (m = M = 0, xa = 2): epsilon is about 72 + 132/log x, far above log x here.
example : ∀ ⦃x : ℝ⦄, x > exp 1 * 2 → ε 0 x - εlower 0 2 x < log x := by intro x hx; norm_num [ε, εlower, ε']
-- bad4: sq_pi_lt with 63 in place of 64.
example (M xa : ℝ) (hu : ∀ x > xa, pi x < x * ∑ k ∈ Finset.range 5, (k.factorial / log x ^ (k + 1)) + (M * x / log x ^ 6)) : ∀ x > xa, pi x ^ 2 < x ^ 2 * (1 / log x ^ 2 + 2 / log x ^ 3 + 5 / log x ^ 4 + 16 / log x ^ 5 + 63 / log x ^ 6 + ε M x / log x ^ 7) := sq_pi_lt M xa hu
-- bad5: ex_pi_gt with 66 in place of 65.
example (m xa : ℝ) (h1 : 1 < xa) (hl : ∀ x > xa, x * ∑ k ∈ Finset.range 5, (k.factorial / log x ^ (k + 1)) + (m * x / log x ^ 6) < pi x) : ∀ x > exp 1 * xa, exp 1 * x / log x * pi (x / exp 1) > x ^ 2 * (1 / log x ^ 2 + 2 / log x ^ 3 + 5 / log x ^ 4 + 16 / log x ^ 5 + 66 / log x ^ 6 + εlower m xa x / log x ^ 7) := ex_pi_gt m xa h1 hl
-- ok2: the pi bridge at 7.
example : pi 7 = 4 := by rw [show (7 : ℝ) = ((7 : ℕ) : ℝ) by norm_num, pi_natCast]; norm_num [Nat.primeCounting, Nat.primeCounting', Nat.count_succ]
-- bad6: the pi bridge at 7, wrong value.
example : pi 7 = 5 := by rw [show (7 : ℝ) = ((7 : ℕ) : ℝ) by norm_num, pi_natCast]; norm_num [Nat.primeCounting, Nat.primeCounting', Nat.count_succ]
