import LeanClassics.Extraordinary
-- Control for Extraordinary*.lean: lines 9, 11, 14, 16, 18 and 21 MUST each fail (line 16 by hitting the recursion limit,
-- the rest by type mismatch); the positive controls after line 22 MUST NOT. Each failing example states a near miss of
-- a proved theorem and tries to close it with that theorem.
open Real LeanClassics LeanClassics.Robin LeanClassics.Extraordinary

-- 1. the criterion with 6 in place of 4
example : RobinStatement ↔ ∀ N : ℕ, IsExtraordinary N ↔ N = 6 :=
  robinStatement_iff_forall_isExtraordinary_iff
-- 2. 4 extraordinary without Robin's inequality
example : IsExtraordinary 4 := isExtraordinary_four
-- 3. Lemma 1 at c = e^γ (≤ instead of <)
example {n₀ : ℕ} (hn₀ : 0 < n₀) {c : ℝ} (hc1 : 1 ≤ c) (hc : c ≤ exp eulerMascheroniConstant) :
    ∃ a : ℕ, 0 < a ∧ c < G (a * n₀) := exists_G_gt hn₀ hc1 hc
-- 4. a certificate with the wrong prime (5040 / 3 instead of 5040 / 2)
example : G 5040 < G (5040 / 3) := drop_5040
-- 5. the large-prime step from q ≥ 7 instead of q ≥ 11
example {q : ℕ} (hq : q.Prime) (h7 : 7 ≤ q) : G (q * 5040) < exp eulerMascheroniConstant := eleven_5040 hq h7
-- 6. Corollary 1 with N ≤ 5040
example (hR : ¬ RobinStatement) : ∃ N, N ≤ 5040 ∧ IsExtraordinary N :=
  exists_isExtraordinary_of_not_robinStatement hR

-- Positive controls: the true statements, retyped, are accepted.
example : RobinStatement ↔ ∀ N : ℕ, IsExtraordinary N ↔ N = 4 :=
  robinStatement_iff_forall_isExtraordinary_iff
example (h : RobinStatement) : IsExtraordinary 4 := isExtraordinary_four h
example : ¬ IsExtraordinary 6 := fun h => absurd (h.2.2.1 2 (by norm_num) (by norm_num)) (not_le.mpr drop_6)
example (hR : ¬ RobinStatement) : ∃ N, 5040 < N ∧ IsExtraordinary N :=
  exists_isExtraordinary_of_not_robinStatement hR
