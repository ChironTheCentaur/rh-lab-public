import LeanClassics.DHBarrier
-- Control for DavenportHeilbronn / DHBarrier: every example before "Positive controls" MUST fail (lines pinned in
-- controls/plant_dh_barrier.sh); the positive controls after it MUST NOT.
open Complex DirichletCharacter LeanClassics.DavenportHeilbronn

-- 1. functional equation with the wrong sign
example (s : ℂ) : xiDH (1 - s) = -xiDH s := xiDH_one_sub s
-- 2. the conjugate character value
example : chi 2 = -I := chi_two
-- 3. even instead of odd
example : chi.Even := chi_odd
-- 4. period 4 instead of 5
example (n : ℕ) : coeff (n + 4) = coeff n := coeff_periodic n
-- 5. root number of the wrong size
example : Complex.normSq (rootNumber chi) = 5 := normSq_rootNumber_chi
-- 6. barrier with the polarity reversed
example (h : OffLineZero) : ZeroFreeRightOf dh (1 / 2) := not_zeroFreeRightOf_half h
-- 7. generic row 5 without the holomorphy hypothesis
example (F : ℂ → ℂ) (b : ℝ) : ZeroFreeRightOf F b ↔ ∃ g : ℂ → ℂ, DifferentiableOn ℂ g {s | b < s.re} ∧ ∃ σ₀ : ℝ, ∀ s : ℂ, σ₀ < s.re → g s * F s = 1 := zeroFreeRightOf_iff_inv_continuation F b
-- 8. Dirichlet series identity claimed on Re s > 1/2
example {s : ℂ} (hs : 1 / 2 < s.re) : dh s = LSeries coeff s := dh_eq_LSeries hs

-- Positive controls: the true statements, retyped, are accepted.
example (s : ℂ) : xiDH (1 - s) = xiDH s := xiDH_one_sub s
example : chi 2 = I := chi_two
example : chi.Odd := chi_odd
example (n : ℕ) : coeff (n + 5) = coeff n := coeff_periodic n
example : Complex.normSq (rootNumber chi) = 1 := normSq_rootNumber_chi
example (h : OffLineZero) : ¬ ZeroFreeRightOf dh (1 / 2) := not_zeroFreeRightOf_half h
example {s : ℂ} (hs : 1 < s.re) : dh s = LSeries coeff s := dh_eq_LSeries hs
