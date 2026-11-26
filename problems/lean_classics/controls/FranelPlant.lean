import LeanClassics.Franel
-- Control for Franel.lean: lines 8, 13, 17 and 22 MUST each fail; the positive controls after line 23 MUST NOT.
-- Each failing example states a near miss of a proved theorem and tries to close it with that theorem.
open Filter Asymptotics LeanClassics

-- 1. Landau's criterion with exponent 1/4 + ε instead of 1/2 + ε
example : RiemannHypothesis ↔ ∀ ε > 0, (fun N : ℕ => Farey.D N) =O[atTop] fun N : ℕ => (N : ℝ) ^ ((1 : ℝ) / 4 + ε) :=
  Franel.riemannHypothesis_iff_landau_bound

-- 2. Franel's criterion with exponent −2 + ε instead of −1 + ε
example : RiemannHypothesis ↔ ∀ ε : ℝ, 0 < ε →
    (fun N : ℕ => Farey.D2 N) =O[atTop] fun N : ℕ => (N : ℝ) ^ (-2 + ε) :=
  Franel.riemannHypothesis_iff_franel_bound

-- 3. RH ⇒ Landau with ε = 0 allowed
example (h : RiemannHypothesis) : ∀ ε ≥ 0, (fun N : ℕ => Farey.D N) =O[atTop] fun N : ℕ => (N : ℝ) ^ ((1 : ℝ) / 2 + ε) :=
  Franel.landau_bound_of_riemannHypothesis h

-- 4. Franel's sawtooth integral with 1/6 in place of 1/12
example {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    ∫ y in (0 : ℝ)..1, Int.fract ((m : ℝ) * y) * Int.fract ((n : ℝ) * y) = 1 / 4 + (Nat.gcd m n : ℝ) ^ 2 / (6 * m * n) :=
  Franel.integral_fract_mul_fract hm hn

-- Positive controls: the true statements, retyped, are accepted.
example : RiemannHypothesis ↔ ∀ ε > 0, (fun N : ℕ => Farey.D N) =O[atTop] fun N : ℕ => (N : ℝ) ^ ((1 : ℝ) / 2 + ε) :=
  Franel.riemannHypothesis_iff_landau_bound
example : RiemannHypothesis ↔ ∀ ε : ℝ, 0 < ε →
    (fun N : ℕ => Farey.D2 N) =O[atTop] fun N : ℕ => (N : ℝ) ^ (-1 + ε) :=
  Franel.riemannHypothesis_iff_franel_bound
example {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    ∫ y in (0 : ℝ)..1, Int.fract ((m : ℝ) * y) * Int.fract ((n : ℝ) * y) = 1 / 4 + (Nat.gcd m n : ℝ) ^ 2 / (12 * m * n) :=
  Franel.integral_fract_mul_fract hm hn
