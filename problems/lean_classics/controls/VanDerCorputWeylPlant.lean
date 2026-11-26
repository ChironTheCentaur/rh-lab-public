import LeanClassics.VanDerCorputWeyl
-- Control for VanDerCorputWeyl (rung V3, Weyl–van der Corput inequality): every example before "Positive controls"
-- MUST fail (lines are pinned in controls/plant_van_der_corput_weyl.sh); the positive controls after it MUST NOT.
-- Each plant is a false statement; the counterexample is in its comment (u ≡ 1, N = 2, H = 2 has ‖∑ u‖² = 4).
open Finset LeanClassics.VanDerCorput

-- 1. no factor (N + H − 1)/H (false: u ≡ 1, N = H = 2 gives 4 > 2 + 2·½ = 3)
example (u : ℕ → ℂ) (N H : ℕ) (hH : 1 ≤ H) :
    ‖∑ n ∈ range N, u n‖ ^ 2 ≤
      (∑ d ∈ Ioo (-(H : ℤ)) H, (1 - ((|d| : ℤ) : ℂ) / H) * corr u N d).re :=
  weyl_van_der_corput u N H hH
-- 2. H = 0 allowed (false: H = 0, N = 1, u ≡ 1 gives 1 > 0, as Lean's x/0 = 0)
example (u : ℕ → ℂ) (N H : ℕ) :
    ‖∑ n ∈ range N, u n‖ ^ 2 ≤
      (N + H - 1) / H * (∑ d ∈ Ioo (-(H : ℤ)) H, (1 - ((|d| : ℤ) : ℂ) / H) * corr u N d).re :=
  weyl_van_der_corput u N H hH
-- 3. only d ≥ 0 in the Fejér sum (false: u ≡ 1, N = H = 2 gives 4 > 3/2 · (2 + ½) = 3.75)
example (u : ℕ → ℂ) (N H : ℕ) (hH : 1 ≤ H) :
    ‖∑ n ∈ range N, u n‖ ^ 2 ≤
      (N + H - 1) / H * (∑ d ∈ Ico (0 : ℤ) H, (1 - ((|d| : ℤ) : ℂ) / H) * corr u N d).re :=
  weyl_van_der_corput u N H hH
-- 4. norm form without the factor 2 (false: u ≡ 1, N = H = 2 gives 4 > 3/2 · (2 + ½) = 3.75)
example (u : ℕ → ℂ) (N H : ℕ) (hH : 1 ≤ H) :
    ‖∑ n ∈ range N, u n‖ ^ 2 ≤
      (N + H - 1) / H * (∑ n ∈ range N, ‖u n‖ ^ 2 +
        ∑ h ∈ Ico 1 H, (1 - (h : ℝ) / H) * ‖∑ n ∈ range (N - h), u (n + h) * starRingEnd ℂ (u n)‖) :=
  weyl_van_der_corput_norm u N H hH
-- 5. norm form with N/H in place of (N + H − 1)/H (false: u ≡ 1, N = H = 2 gives 4 > 1 · (2 + 1) = 3)
example (u : ℕ → ℂ) (N H : ℕ) (hH : 1 ≤ H) :
    ‖∑ n ∈ range N, u n‖ ^ 2 ≤
      N / H * (∑ n ∈ range N, ‖u n‖ ^ 2 +
        2 * ∑ h ∈ Ico 1 H, (1 - (h : ℝ) / H) * ‖∑ n ∈ range (N - h), u (n + h) * starRingEnd ℂ (u n)‖) :=
  weyl_van_der_corput_norm u N H hH
-- 6. unimodular form without ‖u n‖ = 1 (false: u ≡ 2, N = H = 1 gives 4 > 1)
example (u : ℕ → ℂ) (N H : ℕ) (hH : 1 ≤ H) :
    ‖∑ n ∈ range N, u n‖ ^ 2 ≤
      (N + H - 1) / H * (N + 2 * ∑ h ∈ Ico 1 H, (1 - (h : ℝ) / H) *
          ‖∑ n ∈ range (N - h), u (n + h) * starRingEnd ℂ (u n)‖) :=
  weyl_van_der_corput_unimodular u N H hH hu
-- 7. unimodular form with (N + H − 1)/H² (false: u ≡ 1, N = H = 2 gives 4 > 3/4 · (2 + 1) = 2.25)
example (u : ℕ → ℂ) (N H : ℕ) (hH : 1 ≤ H) (hu : ∀ n < N, ‖u n‖ = 1) :
    ‖∑ n ∈ range N, u n‖ ^ 2 ≤
      (N + H - 1) / H ^ 2 * (N + 2 * ∑ h ∈ Ico 1 H, (1 - (h : ℝ) / H) *
          ‖∑ n ∈ range (N - h), u (n + h) * starRingEnd ℂ (u n)‖) :=
  weyl_van_der_corput_unimodular u N H hH hu

-- Positive controls: the true statements, retyped.
example (u : ℕ → ℂ) (N H : ℕ) (hH : 1 ≤ H) :
    ‖∑ n ∈ range N, u n‖ ^ 2 ≤
      (N + H - 1) / H * (∑ d ∈ Ioo (-(H : ℤ)) H, (1 - ((|d| : ℤ) : ℂ) / H) * corr u N d).re :=
  weyl_van_der_corput u N H hH
example (u : ℕ → ℂ) (N H : ℕ) (hH : 1 ≤ H) :
    ‖∑ n ∈ range N, u n‖ ^ 2 ≤
      (N + H - 1) / H * (∑ n ∈ range N, ‖u n‖ ^ 2 +
        2 * ∑ h ∈ Ico 1 H, (1 - (h : ℝ) / H) * ‖∑ n ∈ range (N - h), u (n + h) * starRingEnd ℂ (u n)‖) :=
  weyl_van_der_corput_norm u N H hH
example (u : ℕ → ℂ) (N H : ℕ) (hH : 1 ≤ H) (hu : ∀ n < N, ‖u n‖ = 1) :
    ‖∑ n ∈ range N, u n‖ ^ 2 ≤
      (N + H - 1) / H * (N + 2 * ∑ h ∈ Ico 1 H, (1 - (h : ℝ) / H) *
          ‖∑ n ∈ range (N - h), u (n + h) * starRingEnd ℂ (u n)‖) :=
  weyl_van_der_corput_unimodular u N H hH hu
-- The definition of C(d) the statements use: the plain correlation of the zero extension.
example (u : ℕ → ℂ) (N : ℕ) (d : ℤ) :
    corr u N d = ∑ k ∈ Ico (0 : ℤ) N, zext u N (k + d) * starRingEnd ℂ (zext u N k) := rfl
example (u : ℕ → ℂ) (N : ℕ) (k : ℤ) : zext u N k = if 0 ≤ k ∧ k < N then u k.toNat else 0 := rfl
