import LeanClassics.ZetaLowLine
-- Control for ZetaLowLine: every example before "Positive controls" MUST fail
-- (lines pinned in controls/plant_zeta_low_line.sh); the positive controls after it MUST NOT.
open Complex LeanClassics.ZetaLowLine

-- 1. height 15 (false: the first zero has t ≈ 14.13)
example {t : ℝ} (ht : |t| ≤ 15) : riemannZeta (((1 / 2 : ℝ) : ℂ) + t * I) ≠ 0 := zeta_ne_zero_line ht
-- 2. off the line, Re s = 2/5 (not what is proved)
example {t : ℝ} (ht : |t| ≤ 2) : riemannZeta (((2 / 5 : ℝ) : ℂ) + t * I) ≠ 0 := zeta_ne_zero_line ht
-- 3. the tail constant (π²/6 − 1)/13 (it is /12)
example {s : ℂ} (hσ : 0 < s.re) :
    ‖∫ x in Set.Ioi (2 : ℝ), ((⌊x⌋ : ℂ) + 1 / 2 - x) * (x : ℂ) ^ (-(s + 1))‖ ≤
      ‖s + 1‖ * ((Real.pi ^ 2 / 6 - 1) / 13) := norm_J2_le hσ
-- 4. sin x ≤ x − x³/6 (false for small x > 0)
example {x : ℝ} (hx : 0 ≤ x) : Real.sin x ≤ x - x ^ 3 / 6 := sin_le_quintic hx
-- 5. the polynomial inequality for t² ≥ 7/4 with c = 0.3 in place of 0.0538
example {t : ℝ} (ht0 : 0 ≤ t) (ht2 : t ≤ 2) (h : 7 / 4 ≤ t ^ 2) :
    (0.3 : ℝ) ^ 2 * ((t ^ 2 + 1 / 4) ^ 2 * (t ^ 2 + 9 / 4)) < 57 / 32 + 9 * t ^ 2 / 8 +
      1.41422 * -(2 * t * (0.6932 * t - (0.6932 * t) ^ 3 / 6 + (0.6932 * t) ^ 5 / 120)) := poly_B ht0 ht2 h
-- 6. the Euler–Maclaurin identity with 2^{1−s}/(s − 1) in place of 2·2^{−s}/(s − 1) written as 2^{−s}/(s − 1)
example {s : ℂ} (hσ : 0 < s.re) (hs1 : s ≠ 1) :
    riemannZeta s = 1 + (2 : ℂ) ^ (-s) / 2 + (2 : ℂ) ^ (-s) / (s - 1) +
      s * ∫ x in Set.Ioi (2 : ℝ), ((⌊x⌋ : ℂ) + 1 / 2 - x) * (x : ℂ) ^ (-(s + 1)) := zeta_eq_two hσ hs1

-- Positive controls: the true statements, retyped, are accepted.
example {t : ℝ} (ht : |t| ≤ 2) : riemannZeta (((1 / 2 : ℝ) : ℂ) + t * I) ≠ 0 := zeta_ne_zero_line ht
example {s : ℂ} (hσ : 0 < s.re) :
    ‖∫ x in Set.Ioi (2 : ℝ), ((⌊x⌋ : ℂ) + 1 / 2 - x) * (x : ℂ) ^ (-(s + 1))‖ ≤
      ‖s + 1‖ * ((Real.pi ^ 2 / 6 - 1) / 12) := norm_J2_le hσ
example {x : ℝ} (hx : 0 ≤ x) : Real.sin x ≤ x - x ^ 3 / 6 + x ^ 5 / 120 := sin_le_quintic hx
example {s : ℂ} (hσ : 0 < s.re) (hs1 : s ≠ 1) :
    riemannZeta s = 1 + (2 : ℂ) ^ (-s) / 2 + 2 * (2 : ℂ) ^ (-s) / (s - 1) +
      s * ∫ x in Set.Ioi (2 : ℝ), ((⌊x⌋ : ℂ) + 1 / 2 - x) * (x : ℂ) ^ (-(s + 1)) := zeta_eq_two hσ hs1
