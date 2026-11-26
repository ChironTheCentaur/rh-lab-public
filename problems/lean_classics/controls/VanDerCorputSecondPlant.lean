import LeanClassics.VanDerCorputSecond
-- Control for VanDerCorputSecond (rung V2, second-derivative test): every example before "Positive controls" MUST
-- fail (lines are pinned in controls/plant_van_der_corput_second.sh); the positive controls after it MUST NOT.
-- Each plant is a false statement.
open Finset LeanClassics.VanDerCorput

-- 1. no 1/√λ term (false at N = 1, α = 1, λ small: the one-term sum has norm 1 > 4√λ)
example (f f' f'' : ℝ → ℝ) (m : ℤ) (N : ℕ) (lam alpha : ℝ) (hlam : 0 < lam)
    (hf : ∀ t ∈ Set.Icc (m : ℝ) (m + N - 1), HasDerivAt f (f' t) t)
    (hf' : ∀ t ∈ Set.Icc (m : ℝ) (m + N - 1), HasDerivAt f' (f'' t) t)
    (hlo : ∀ t ∈ Set.Icc (m : ℝ) (m + N - 1), lam ≤ f'' t)
    (hhi : ∀ t ∈ Set.Icc (m : ℝ) (m + N - 1), f'' t ≤ alpha * lam) :
    ‖∑ n ∈ range N, e (f (m + n))‖ ≤ 4 * alpha * N * √lam :=
  van_der_corput_second f f' f'' m N lam alpha hlam hf hf' hlo hhi
-- 2. no lower bound λ ≤ f'' (false: f(t) = 0, λ = 10⁻⁶, α = 1, N = 10⁵ gives 10⁵ > 400 + 7000)
example (f f' f'' : ℝ → ℝ) (m : ℤ) (N : ℕ) (lam alpha : ℝ) (hlam : 0 < lam)
    (hf : ∀ t ∈ Set.Icc (m : ℝ) (m + N - 1), HasDerivAt f (f' t) t)
    (hf' : ∀ t ∈ Set.Icc (m : ℝ) (m + N - 1), HasDerivAt f' (f'' t) t)
    (hhi : ∀ t ∈ Set.Icc (m : ℝ) (m + N - 1), f'' t ≤ alpha * lam) :
    ‖∑ n ∈ range N, e (f (m + n))‖ ≤ 4 * alpha * N * √lam + 7 / √lam :=
  van_der_corput_second f f' f'' m N lam alpha hlam hf hf' hlo hhi
-- 3. no upper bound f'' ≤ αλ (false: f(t) = t², λ = 1, α = 0, N = 8 gives 8 > 7)
example (f f' f'' : ℝ → ℝ) (m : ℤ) (N : ℕ) (lam alpha : ℝ) (hlam : 0 < lam)
    (hf : ∀ t ∈ Set.Icc (m : ℝ) (m + N - 1), HasDerivAt f (f' t) t)
    (hf' : ∀ t ∈ Set.Icc (m : ℝ) (m + N - 1), HasDerivAt f' (f'' t) t)
    (hlo : ∀ t ∈ Set.Icc (m : ℝ) (m + N - 1), lam ≤ f'' t) :
    ‖∑ n ∈ range N, e (f (m + n))‖ ≤ 4 * alpha * N * √lam + 7 / √lam :=
  van_der_corput_second f f' f'' m N lam alpha hlam hf hf' hlo hhi
-- 4. λ = 0 allowed (false: Lean's 7/√0 = 0, f = 0, N = 1 gives 1 > 0)
example (f f' f'' : ℝ → ℝ) (m : ℤ) (N : ℕ) (lam alpha : ℝ) (hlam : 0 ≤ lam)
    (hf : ∀ t ∈ Set.Icc (m : ℝ) (m + N - 1), HasDerivAt f (f' t) t)
    (hf' : ∀ t ∈ Set.Icc (m : ℝ) (m + N - 1), HasDerivAt f' (f'' t) t)
    (hlo : ∀ t ∈ Set.Icc (m : ℝ) (m + N - 1), lam ≤ f'' t)
    (hhi : ∀ t ∈ Set.Icc (m : ℝ) (m + N - 1), f'' t ≤ alpha * lam) :
    ‖∑ n ∈ range N, e (f (m + n))‖ ≤ 4 * alpha * N * √lam + 7 / √lam :=
  van_der_corput_second f f' f'' m N lam alpha hlam hf hf' hlo hhi
-- 5. the N√λ constant 4 → 1/2 (false: f(t) = t², λ = 2, α = 1 gives ‖∑‖ = N > 0.71 N + 4.95 for N ≥ 17)
example (f f' f'' : ℝ → ℝ) (m : ℤ) (N : ℕ) (lam alpha : ℝ) (hlam : 0 < lam)
    (hf : ∀ t ∈ Set.Icc (m : ℝ) (m + N - 1), HasDerivAt f (f' t) t)
    (hf' : ∀ t ∈ Set.Icc (m : ℝ) (m + N - 1), HasDerivAt f' (f'' t) t)
    (hlo : ∀ t ∈ Set.Icc (m : ℝ) (m + N - 1), lam ≤ f'' t)
    (hhi : ∀ t ∈ Set.Icc (m : ℝ) (m + N - 1), f'' t ≤ alpha * lam) :
    ‖∑ n ∈ range N, e (f (m + n))‖ ≤ 1 / 2 * alpha * N * √lam + 7 / √lam :=
  van_der_corput_second f f' f'' m N lam alpha hlam hf hf' hlo hhi
-- 6. δ-form without the "+ 2" block allowance (false at N = 1: bound 0, sum norm 1)
example (f f' f'' : ℝ → ℝ) (m : ℤ) (N : ℕ) (hN : 1 ≤ N) (lam alpha δ : ℝ) (hlam : 0 < lam)
    (hδ : 0 < δ) (hδ' : δ ≤ 1 / 2)
    (hf : ∀ t ∈ Set.Icc (m : ℝ) (m + N - 1), HasDerivAt f (f' t) t)
    (hf' : ∀ t ∈ Set.Icc (m : ℝ) (m + N - 1), HasDerivAt f' (f'' t) t)
    (hlo : ∀ t ∈ Set.Icc (m : ℝ) (m + N - 1), lam ≤ f'' t)
    (hhi : ∀ t ∈ Set.Icc (m : ℝ) (m + N - 1), f'' t ≤ alpha * lam) :
    ‖∑ n ∈ range N, e (f (m + n))‖ ≤ (alpha * lam * (N - 1)) * (2 * δ / lam + 1 + 1 / δ) :=
  van_der_corput_second_delta f f' f'' m N hN lam alpha δ hlam hδ hδ' hf hf' hlo hhi
-- 7. δ-form without N ≥ 1 (false at N = 0, α = 100, λ = 1, δ = 1/2: the bound is negative)
example (f f' f'' : ℝ → ℝ) (m : ℤ) (N : ℕ) (lam alpha δ : ℝ) (hlam : 0 < lam)
    (hδ : 0 < δ) (hδ' : δ ≤ 1 / 2)
    (hf : ∀ t ∈ Set.Icc (m : ℝ) (m + N - 1), HasDerivAt f (f' t) t)
    (hf' : ∀ t ∈ Set.Icc (m : ℝ) (m + N - 1), HasDerivAt f' (f'' t) t)
    (hlo : ∀ t ∈ Set.Icc (m : ℝ) (m + N - 1), lam ≤ f'' t)
    (hhi : ∀ t ∈ Set.Icc (m : ℝ) (m + N - 1), f'' t ≤ alpha * lam) :
    ‖∑ n ∈ range N, e (f (m + n))‖ ≤ (alpha * lam * (N - 1) + 2) * (2 * δ / lam + 1 + 1 / δ) :=
  van_der_corput_second_delta f f' f'' m N hN lam alpha δ hlam hδ hδ' hf hf' hlo hhi

-- Positive controls: the true statements, retyped.
example (f f' f'' : ℝ → ℝ) (m : ℤ) (N : ℕ) (lam alpha : ℝ) (hlam : 0 < lam)
    (hf : ∀ t ∈ Set.Icc (m : ℝ) (m + N - 1), HasDerivAt f (f' t) t)
    (hf' : ∀ t ∈ Set.Icc (m : ℝ) (m + N - 1), HasDerivAt f' (f'' t) t)
    (hlo : ∀ t ∈ Set.Icc (m : ℝ) (m + N - 1), lam ≤ f'' t)
    (hhi : ∀ t ∈ Set.Icc (m : ℝ) (m + N - 1), f'' t ≤ alpha * lam) :
    ‖∑ n ∈ range N, e (f (m + n))‖ ≤ 4 * alpha * N * √lam + 7 / √lam :=
  van_der_corput_second f f' f'' m N lam alpha hlam hf hf' hlo hhi
example (f f' f'' : ℝ → ℝ) (m : ℤ) (N : ℕ) (hN : 1 ≤ N) (lam alpha δ : ℝ) (hlam : 0 < lam)
    (hδ : 0 < δ) (hδ' : δ ≤ 1 / 2)
    (hf : ∀ t ∈ Set.Icc (m : ℝ) (m + N - 1), HasDerivAt f (f' t) t)
    (hf' : ∀ t ∈ Set.Icc (m : ℝ) (m + N - 1), HasDerivAt f' (f'' t) t)
    (hlo : ∀ t ∈ Set.Icc (m : ℝ) (m + N - 1), lam ≤ f'' t)
    (hhi : ∀ t ∈ Set.Icc (m : ℝ) (m + N - 1), f'' t ≤ alpha * lam) :
    ‖∑ n ∈ range N, e (f (m + n))‖ ≤ (alpha * lam * (N - 1) + 2) * (2 * δ / lam + 1 + 1 / δ) :=
  van_der_corput_second_delta f f' f'' m N hN lam alpha δ hlam hδ hδ' hf hf' hlo hhi
