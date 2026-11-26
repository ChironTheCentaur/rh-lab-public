import LeanClassics.VanDerCorput
-- Control for VanDerCorput (rung V1, Kusmin–Landau): every example before "Positive controls" MUST fail (lines are
-- pinned in controls/plant_van_der_corput.sh); the positive controls after it MUST NOT. Each plant is a false statement.
open Finset LeanClassics.VanDerCorput

-- 1. half the constant (false at λ = 1/2, N = 1: the sum has norm 1)
example (f f' : ℝ → ℝ) (m : ℤ) (N : ℕ) (k : ℤ) (lam : ℝ) (hlam : 0 < lam) (hlam' : lam ≤ 1 / 2)
    (hf : ∀ t ∈ Set.Icc (m : ℝ) (m + N - 1), HasDerivAt f (f' t) t)
    (hmono : MonotoneOn f' (Set.Icc (m : ℝ) (m + N - 1)) ∨ AntitoneOn f' (Set.Icc (m : ℝ) (m + N - 1)))
    (hk : ∀ t ∈ Set.Icc (m : ℝ) (m + N - 1), (k : ℝ) + lam ≤ f' t ∧ f' t ≤ k + 1 - lam) :
    ‖∑ n ∈ range N, e (f (m + n))‖ ≤ Real.cot (Real.pi * lam / 2) / 2 :=
  kusmin_landau f f' m N k lam hlam hlam' hf hmono hk
-- 2. no monotonicity of f'
example (f f' : ℝ → ℝ) (m : ℤ) (N : ℕ) (k : ℤ) (lam : ℝ) (hlam : 0 < lam) (hlam' : lam ≤ 1 / 2)
    (hf : ∀ t ∈ Set.Icc (m : ℝ) (m + N - 1), HasDerivAt f (f' t) t)
    (hk : ∀ t ∈ Set.Icc (m : ℝ) (m + N - 1), (k : ℝ) + lam ≤ f' t ∧ f' t ≤ k + 1 - lam) :
    ‖∑ n ∈ range N, e (f (m + n))‖ ≤ Real.cot (Real.pi * lam / 2) :=
  kusmin_landau f f' m N k lam hlam hlam' hf hmono hk
-- 3. λ = 0 allowed (Lean's cot 0 = 0, and the one-term sum has norm 1)
example (f f' : ℝ → ℝ) (m : ℤ) (N : ℕ) (k : ℤ) (lam : ℝ) (hlam : 0 ≤ lam) (hlam' : lam ≤ 1 / 2)
    (hf : ∀ t ∈ Set.Icc (m : ℝ) (m + N - 1), HasDerivAt f (f' t) t)
    (hmono : MonotoneOn f' (Set.Icc (m : ℝ) (m + N - 1)) ∨ AntitoneOn f' (Set.Icc (m : ℝ) (m + N - 1)))
    (hk : ∀ t ∈ Set.Icc (m : ℝ) (m + N - 1), (k : ℝ) + lam ≤ f' t ∧ f' t ≤ k + 1 - lam) :
    ‖∑ n ∈ range N, e (f (m + n))‖ ≤ Real.cot (Real.pi * lam / 2) :=
  kusmin_landau f f' m N k lam hlam hlam' hf hmono hk
-- 4. f' allowed near an integer from below (only f' ≤ k + 1 − λ)
example (f f' : ℝ → ℝ) (m : ℤ) (N : ℕ) (k : ℤ) (lam : ℝ) (hlam : 0 < lam) (hlam' : lam ≤ 1 / 2)
    (hf : ∀ t ∈ Set.Icc (m : ℝ) (m + N - 1), HasDerivAt f (f' t) t)
    (hmono : MonotoneOn f' (Set.Icc (m : ℝ) (m + N - 1)) ∨ AntitoneOn f' (Set.Icc (m : ℝ) (m + N - 1)))
    (hk : ∀ t ∈ Set.Icc (m : ℝ) (m + N - 1), f' t ≤ k + 1 - lam) :
    ‖∑ n ∈ range N, e (f (m + n))‖ ≤ Real.cot (Real.pi * lam / 2) :=
  kusmin_landau f f' m N k lam hlam hlam' hf hmono hk
-- 5. the 1/λ form with 1/(4λ) (false: f(t) = λt, N ≈ 1/(2λ) gives about 1/(πλ))
example (f f' : ℝ → ℝ) (m : ℤ) (N : ℕ) (k : ℤ) (lam : ℝ) (hlam : 0 < lam) (hlam' : lam ≤ 1 / 2)
    (hf : ∀ t ∈ Set.Icc (m : ℝ) (m + N - 1), HasDerivAt f (f' t) t)
    (hmono : MonotoneOn f' (Set.Icc (m : ℝ) (m + N - 1)) ∨ AntitoneOn f' (Set.Icc (m : ℝ) (m + N - 1)))
    (hk : ∀ t ∈ Set.Icc (m : ℝ) (m + N - 1), (k : ℝ) + lam ≤ f' t ∧ f' t ≤ k + 1 - lam) :
    ‖∑ n ∈ range N, e (f (m + n))‖ ≤ 1 / (4 * lam) :=
  kusmin_landau_inv f f' m N k lam hlam hlam' hf hmono hk
-- 6. the discrete form without monotone differences
example (x : ℕ → ℝ) (N : ℕ) (k : ℤ) (lam : ℝ) (hlam : 0 < lam) (hlam' : lam ≤ 1 / 2)
    (hδ : ∀ n, n + 1 < N → (k : ℝ) + lam ≤ x (n + 1) - x n ∧ x (n + 1) - x n ≤ k + 1 - lam) :
    ‖∑ n ∈ range N, e (x n)‖ ≤ Real.cot (Real.pi * lam / 2) :=
  kusmin_landau_discrete x N k lam hlam hlam' hδ hmono
-- 7. the alternating sum below 1 (its one-term sum has norm 1)
example (N : ℕ) : ‖∑ n ∈ range N, e ((n : ℝ) / 2)‖ ≤ 1 / 2 :=
  sum_e_half_le N

-- Positive controls: the true statements, retyped.
example (f f' : ℝ → ℝ) (m : ℤ) (N : ℕ) (k : ℤ) (lam : ℝ) (hlam : 0 < lam) (hlam' : lam ≤ 1 / 2)
    (hf : ∀ t ∈ Set.Icc (m : ℝ) (m + N - 1), HasDerivAt f (f' t) t)
    (hmono : MonotoneOn f' (Set.Icc (m : ℝ) (m + N - 1)) ∨ AntitoneOn f' (Set.Icc (m : ℝ) (m + N - 1)))
    (hk : ∀ t ∈ Set.Icc (m : ℝ) (m + N - 1), (k : ℝ) + lam ≤ f' t ∧ f' t ≤ k + 1 - lam) :
    ‖∑ n ∈ range N, e (f (m + n))‖ ≤ Real.cot (Real.pi * lam / 2) :=
  kusmin_landau f f' m N k lam hlam hlam' hf hmono hk
example (f f' : ℝ → ℝ) (m : ℤ) (N : ℕ) (k : ℤ) (lam : ℝ) (hlam : 0 < lam) (hlam' : lam ≤ 1 / 2)
    (hf : ∀ t ∈ Set.Icc (m : ℝ) (m + N - 1), HasDerivAt f (f' t) t)
    (hmono : MonotoneOn f' (Set.Icc (m : ℝ) (m + N - 1)) ∨ AntitoneOn f' (Set.Icc (m : ℝ) (m + N - 1)))
    (hk : ∀ t ∈ Set.Icc (m : ℝ) (m + N - 1), (k : ℝ) + lam ≤ f' t ∧ f' t ≤ k + 1 - lam) :
    ‖∑ n ∈ range N, e (f (m + n))‖ ≤ 1 / lam :=
  kusmin_landau_inv f f' m N k lam hlam hlam' hf hmono hk
example (x : ℕ → ℝ) (N : ℕ) (k : ℤ) (lam : ℝ) (hlam : 0 < lam) (hlam' : lam ≤ 1 / 2)
    (hδ : ∀ n, n + 1 < N → (k : ℝ) + lam ≤ x (n + 1) - x n ∧ x (n + 1) - x n ≤ k + 1 - lam)
    (hmono : ∀ n, n + 2 < N → x (n + 1) - x n ≤ x (n + 2) - x (n + 1)) :
    ‖∑ n ∈ range N, e (x n)‖ ≤ Real.cot (Real.pi * lam / 2) :=
  kusmin_landau_discrete x N k lam hlam hlam' hδ hmono
example (N : ℕ) : ‖∑ n ∈ range N, e ((n : ℝ) / 2)‖ ≤ 1 :=
  sum_e_half_le N
