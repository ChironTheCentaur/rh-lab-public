import LeanClassics.DHEMShift

open LeanClassics.DavenportHeilbronn.EM

-- PLANT (line 6): the fifth-derivative coefficient with 5^4 = 625 where the truth is 5^5 = 3125. Must fail.
theorem plant_coeff (s : ℂ) : shCoeff s 5 = -625 * (s * (s + 1) * (s + 2) * (s + 3) * (s + 4)) := by simp [shCoeff]; ring
-- PLANT (line 8): its norm with 5^4. Must fail.
theorem plant_norm (s : ℂ) : ‖shCoeff s 5‖ = 625 * (‖s‖ * ‖s + 1‖ * ‖s + 2‖ * ‖s + 3‖ * ‖s + 4‖) := by rw [shCoeff_five, norm_mul, norm_neg]; simp only [norm_mul]; norm_num
-- PLANT (line 10): the remainder bound with 5^4 in place of 5^5, proved from norm_shRem_le. Must fail.
theorem plant_bound {s : ℂ} (hs : -4 < s.re) {a : ℝ} (ha : 0 ≤ a) {M : ℕ} (hM : 1 ≤ M) : ‖shRem s a M‖ ≤ 7 / 96 * (625 * (‖s‖ * ‖s + 1‖ * ‖s + 2‖ * ‖s + 3‖ * ‖s + 4‖)) * ((5 * M + a) ^ (-(s.re + 4)) / (5 * (s.re + 4))) := by have h := norm_shRem_le hs ha hM; linarith
-- TRUE (line 12): the coefficient with 3125, same script. Must be accepted.
theorem true_coeff (s : ℂ) : shCoeff s 5 = -3125 * (s * (s + 1) * (s + 2) * (s + 3) * (s + 4)) := by simp [shCoeff]; ring
-- TRUE (line 14): the norm with 3125, same script. Must be accepted.
theorem true_norm (s : ℂ) : ‖shCoeff s 5‖ = 3125 * (‖s‖ * ‖s + 1‖ * ‖s + 2‖ * ‖s + 3‖ * ‖s + 4‖) := by rw [shCoeff_five, norm_mul, norm_neg]; simp only [norm_mul]; norm_num
-- TRUE (line 16): the bound with 3125, same script. Must be accepted.
theorem true_bound {s : ℂ} (hs : -4 < s.re) {a : ℝ} (ha : 0 ≤ a) {M : ℕ} (hM : 1 ≤ M) : ‖shRem s a M‖ ≤ 7 / 96 * (3125 * (‖s‖ * ‖s + 1‖ * ‖s + 2‖ * ‖s + 3‖ * ‖s + 4‖)) * ((5 * M + a) ^ (-(s.re + 4)) / (5 * (s.re + 4))) := by have h := norm_shRem_le hs ha hM; linarith
