import LeanClassics.SquarefreeHalfPlane
open LeanClassics.SquarefreeHalfPlane LeanClassics.SquarefreeRH LeanClassics.SBMGen LeanClassics.QuasiRH
open Real Finset
-- Control for SquarefreeHalfPlane: every example before "Positive controls" MUST fail
-- (lines pinned in controls/plant_squarefree_halfplane.sh); the positive controls after it MUST NOT.
-- 1. 7/8 exponent 8/17 -> 7/17
example (H : OAIQuasiRH) : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ N : ℕ, 1 ≤ N →
    |((((Ioc 0 N).filter Squarefree).card : ℕ) : ℝ) - 6 * N / π ^ 2| ≤ C * (N : ℝ) ^ ((7 : ℝ) / 17 + ε) :=
  card_squarefree_sub_le_of_oai H
-- 2. range b < 1 -> b ≤ 1 (b = 1 would claim exponent 1/2 + ε from nothing)
example {b : ℝ} (hH : ZeroFreeRight b) (hb₀ : 1 / 2 ≤ b) (hb₁ : b ≤ 1) :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ N : ℕ, 1 ≤ N →
    |((((Ioc 0 N).filter Squarefree).card : ℕ) : ℝ) - 6 * N / π ^ 2| ≤ C * (N : ℝ) ^ (1 / (3 - b) + ε) :=
  card_squarefree_sub_le_of_zeroFreeRight hH hb₀ hb₁
-- 3. constant 1 + 24C -> 1 + 23C
example {C a : ℝ} (hC : 0 ≤ C) (ha0 : 0 < a) (ha1 : a ≤ 1) (hM : ∀ n : ℕ, |mert n| ≤ C * (n : ℝ) ^ a)
    (N : ℕ) (hN : 1 ≤ N) : |((((Ioc 0 N).filter Squarefree).card : ℕ) : ℝ) - 6 * N / π ^ 2| ≤
    (1 + 23 * C) * (N : ℝ) ^ (1 / (3 - a)) :=
  card_squarefree_sub_le_of_mert hC ha0 ha1 hM N hN
-- 4. no zero-free hypothesis
example {b : ℝ} (hb₀ : 1 / 2 ≤ b) (hb₁ : b < 1) :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ N : ℕ, 1 ≤ N →
    |((((Ioc 0 N).filter Squarefree).card : ℕ) : ℝ) - 6 * N / π ^ 2| ≤ C * (N : ℝ) ^ (1 / (3 - b) + ε) :=
  card_squarefree_sub_le_of_zeroFreeRight (by assumption) hb₀ hb₁
-- 5. exponent arithmetic 8/17 -> 9/17
example : (1 : ℝ) / (3 - 7 / 8) = 9 / 17 := by norm_num
-- 6. Mertens exponent a -> a/2 in the hypothesis-to-conclusion step
example {C a : ℝ} (hC : 0 ≤ C) (ha0 : 0 < a) (ha1 : a ≤ 1) (hM : ∀ n : ℕ, |mert n| ≤ C * (n : ℝ) ^ (a / 2))
    (N : ℕ) (hN : 1 ≤ N) : |((((Ioc 0 N).filter Squarefree).card : ℕ) : ℝ) - 6 * N / π ^ 2| ≤
    (1 + 24 * C) * (N : ℝ) ^ (1 / (3 - a)) :=
  card_squarefree_sub_le_of_mert hC ha0 ha1 hM N hN
-- Positive controls (MUST compile)
example (H : OAIQuasiRH) : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ N : ℕ, 1 ≤ N →
    |((((Ioc 0 N).filter Squarefree).card : ℕ) : ℝ) - 6 * N / π ^ 2| ≤ C * (N : ℝ) ^ ((8 : ℝ) / 17 + ε) :=
  card_squarefree_sub_le_of_oai H
example {C a : ℝ} (hC : 0 ≤ C) (ha0 : 0 < a) (ha1 : a ≤ 1) (hM : ∀ n : ℕ, |mert n| ≤ C * (n : ℝ) ^ a)
    (N : ℕ) (hN : 1 ≤ N) : |((((Ioc 0 N).filter Squarefree).card : ℕ) : ℝ) - 6 * N / π ^ 2| ≤
    (1 + 24 * C) * (N : ℝ) ^ (1 / (3 - a)) :=
  card_squarefree_sub_le_of_mert hC ha0 ha1 hM N hN
example : (1 : ℝ) / (3 - 7 / 8) = 8 / 17 := by norm_num
example : (1 : ℝ) / (3 - 1 / 2) = 2 / 5 := by norm_num
