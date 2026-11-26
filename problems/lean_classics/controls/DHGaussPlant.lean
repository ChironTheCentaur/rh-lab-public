import LeanClassics.DHGauss

open Complex Real LeanClassics.DavenportHeilbronn

-- PLANT (line 6): wrong sign in tau_eq (+2 sin(π/5) where the truth is −2 sin(π/5)). Must fail.
theorem plant_tau_sign : tau = 2 * (Real.sin (π / 5) : ℂ) + 2 * (Real.sin (2 * π / 5) : ℂ) * I := by rw [tau_eq] <;> ring_nf
-- PLANT (line 8): sin(π/5) and sin(2π/5) swapped in eps_eq. Must fail.
theorem plant_eps_swap : eps = (2 * (Real.sin (π / 5) : ℂ) + 2 * (Real.sin (2 * π / 5) : ℂ) * I) / (Real.sqrt 5 : ℂ) := by rw [eps_eq] <;> ring_nf
-- PLANT (line 10): the w.re enclosure centre shifted by 2⁻⁵⁸ (+64 in the numerator), same proof script. Must fail.
theorem plant_enc_shift : |w.re - 17744630700724377508 / 2 ^ 64| ≤ 1 / 2 ^ 60 := by obtain ⟨h1, h2⟩ := eps_re_bounds; rw [abs_le, w_re_eq]; exact ⟨by have := Real.le_sqrt_of_sq_le (x := 17744630700724377508 / 2 ^ 64 - 1 / 2 ^ 60) (y := (1 + eps.re) / 2) (by nlinarith); linarith, by have := (Real.sqrt_le_left (x := (1 + eps.re) / 2) (y := 17744630700724377508 / 2 ^ 64 + 1 / 2 ^ 60) (by norm_num)).2 (by nlinarith); linarith⟩
-- TRUE (line 12): tau_eq retyped, same script. Must be accepted.
theorem true_tau : tau = -2 * (Real.sin (π / 5) : ℂ) + 2 * (Real.sin (2 * π / 5) : ℂ) * I := by rw [tau_eq] <;> ring_nf
-- TRUE (line 14): eps_eq retyped, same script. Must be accepted.
theorem true_eps : eps = (2 * (Real.sin (2 * π / 5) : ℂ) + 2 * (Real.sin (π / 5) : ℂ) * I) / (Real.sqrt 5 : ℂ) := by rw [eps_eq] <;> ring_nf
-- TRUE (line 16): the unshifted enclosure with the plant's one-line script. Must be accepted.
theorem true_enc : |w.re - 17744630700724377444 / 2 ^ 64| ≤ 1 / 2 ^ 60 := by obtain ⟨h1, h2⟩ := eps_re_bounds; rw [abs_le, w_re_eq]; exact ⟨by have := Real.le_sqrt_of_sq_le (x := 17744630700724377444 / 2 ^ 64 - 1 / 2 ^ 60) (y := (1 + eps.re) / 2) (by nlinarith); linarith, by have := (Real.sqrt_le_left (x := (1 + eps.re) / 2) (y := 17744630700724377444 / 2 ^ 64 + 1 / 2 ^ 60) (by norm_num)).2 (by nlinarith); linarith⟩
