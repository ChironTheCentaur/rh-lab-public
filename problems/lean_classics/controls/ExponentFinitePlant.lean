import LeanClassics.ExponentFiniteCore
-- Control for ExponentFiniteCore: every example before "Positive controls" MUST fail (lines pinned in
-- controls/plant_exponent_finite.sh); the positive controls after it MUST NOT.
open LeanClassics.ExponentFinite
open scoped Chebyshev
set_option exponentiation.threshold 3000

variable {q : ℕ} [NeZero q] (hq : 1 < q) (χ : DirichletCharacter ℂ q) (hχ2 : χ ^ 2 = 1) {C : ℝ}
  (hC0 : 0 ≤ C) (hC : C ≤ (C0lit : ℝ))
  (hψ : ∀ x : ℝ, 16 ≤ x → ‖psiChiSum χ x‖ ≤ C * (x ^ (7 / 8 : ℝ) * Real.log ((q : ℝ) * x) ^ 2))
include hq hχ2 hC0 hC hψ

-- 1. false H1: χ(p) = 1 allowed for small split primes
example (h1 : ∀ p : ℕ, p.Prime → 4 * p ^ 3 < q → χ (p : ZMod q) ≠ 1 ∨ χ (p : ZMod q) = 1) : q < 2 ^ N3A :=
  lt_two_pow_3A hq χ hχ2 hC0 hC hψ h1
-- 2. C0 3% larger than proved (C ≤ 1.03·C0): variant A, E = 3 at the same N, B; the numerical criterion fails
example (hC' : C ≤ 103 / 100 * (C0lit : ℝ)) (h1 : SplitPrimeOrder 3 χ) : q < 2 ^ N3A :=
  lt_two_pow_A (E := 3) (B := B3A) (by norm_num) (by norm_num) (by norm_num [B3A]) (by norm_num [B3A, N3A]) hC0 hC'
    Real.log_two_gt_d9 Real.log_two_lt_d9 (by norm_num [B3A, N3A, C0lit]) hq χ hχ2 h1 hψ
-- 3. variant A, E = 3, one bit tighter (N − 1, its own B): the numerical criterion fails
example (h1 : SplitPrimeOrder 3 χ) : q < 2 ^ (N3A - 1) :=
  lt_two_pow_A (E := 3) (B := B3Aprev) (by norm_num) (by norm_num) (by norm_num [B3Aprev])
    (by norm_num [B3Aprev, N3A]) hC0 hC Real.log_two_gt_d9 Real.log_two_lt_d9
    (by norm_num [B3Aprev, N3A, C0lit]) hq χ hχ2 h1 hψ
-- 4. variant A, E = 5, N − 1
example (h1 : SplitPrimeOrder 5 χ) : q < 2 ^ (N5A - 1) :=
  lt_two_pow_A (E := 5) (B := B5Aprev) (by norm_num) (by norm_num) (by norm_num [B5Aprev])
    (by norm_num [B5Aprev, N5A]) hC0 hC Real.log_two_gt_d9 Real.log_two_lt_d9
    (by norm_num [B5Aprev, N5A, C0lit]) hq χ hχ2 h1 hψ
-- 5. variant B, E = 3, N − 1
example (hRS : RS62Theta) (h1 : SplitPrimeOrder 3 χ) : q < 2 ^ (N3B - 1) :=
  lt_two_pow_B hRS (E := 3) (B := B3Bprev) (by norm_num) (by norm_num) (by norm_num [B3Bprev])
    (by norm_num [B3Bprev, N3B]) hC0 hC Real.log_two_gt_d9 Real.log_two_lt_d9 (by norm_num [N3B])
    (by norm_num [B3Bprev, N3B, C0lit]) hq χ hχ2 h1 hψ
-- 6. variant B, E = 5, N − 1
example (hRS : RS62Theta) (h1 : SplitPrimeOrder 5 χ) : q < 2 ^ (N5B - 1) :=
  lt_two_pow_B hRS (E := 5) (B := B5Bprev) (by norm_num) (by norm_num) (by norm_num [B5Bprev])
    (by norm_num [B5Bprev, N5B]) hC0 hC Real.log_two_gt_d9 Real.log_two_lt_d9 (by norm_num [N5B])
    (by norm_num [B5Bprev, N5B, C0lit]) hq χ hχ2 h1 hψ
-- 7. the split-prime inequality without the ramified log q
omit hq hC0 hC hψ in
example (x : ℝ) (hsplit : ∀ p : ℕ, p.Prime → p ≤ ⌊x⌋₊ → χ (p : ZMod q) ≠ 1) :
    (psiChiSum χ x).re ≤ ψ x - 2 * θ x :=
  re_sum_le χ hχ2 x hsplit
-- 8. variant A error terms with the slack 1/1000 removed
omit hq hχ2 hC0 hC hψ in
example {E : ℕ} (hE : E ≤ 100) {w : ℝ} (hw : 100 ≤ w) :
    Real.log 2 * w ^ 8 ≤
      θ (w ^ 8) - 2 * √(w ^ 8) * Real.log (w ^ 8) - Real.log 4 - E * Real.log (w ^ 8) :=
  low_A hE hw

-- Positive controls
example (h1 : SplitPrimeOrder 3 χ) : q < 2 ^ N3A := lt_two_pow_3A hq χ hχ2 hC0 hC hψ h1
example (h1 : SplitPrimeOrder 5 χ) : q < 2 ^ N5A := lt_two_pow_5A hq χ hχ2 hC0 hC hψ h1
example (hRS : RS62Theta) (h1 : SplitPrimeOrder 3 χ) : q < 2 ^ N3B := lt_two_pow_3B hq χ hχ2 hC0 hC hψ hRS h1
example (hRS : RS62Theta) (h1 : SplitPrimeOrder 5 χ) : q < 2 ^ N5B := lt_two_pow_5B hq χ hχ2 hC0 hC hψ hRS h1
