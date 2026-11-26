import NicolasRH
/-! PLANTED CONTROL: this file MUST fail to compile, with exactly three errors, at lines 9, 13 and 24.
Each example is a corrupted copy of a check in `NicolasRH`; if any of them compiles, the check it
copies is not able to reject a wrong input. -/

open NicolasRH

-- 1. the walk started from a wrong totient (`φ(2) = 2` instead of `1`): the certificate fails at m = 5.
example : NicolasRH.run 1094 2 2 2 = true := by decide +kernel

-- 2. one certificate with `F = N`, i.e. `N/φ(N) = 1` at `N = 2310`, where `e^γ log log 2310 ≈ 3.65`;
--    the inequality is false there, so `cond` must return `false`.
example : NicolasRH.cond 2310 2310 = true := by decide +kernel

-- 3. the closing numeric inequality with the cut-off weakened from `L ≤ (7/32)√x` to `L ≤ √x / 2`
--    (and `√x ≥ 32` dropped): at `v = 1/7`, `u = 1/14` the left side is positive, so it is false.
example {u v a b c : ℝ} (hu : 0 < u) (hv : 0 < v) (hv7 : v ≤ 1 / 7)
    (huv : u ≤ 1 / 2 * v) (ha0 : 0 ≤ a) (hau : a ≤ u) (hb0 : 0 ≤ b) (hb : b ≤ 1 / 20)
    (hc0 : 0 ≤ c) (hc : c ≤ 46 / 25) :
    4 * u ^ 2 + b * u * v * (1 + v + 4 * v ^ 2) - (2 * u * v - 2 * u * v ^ 2) +
      (b * a * v * (2 + 2 * v + 16 / 3 * v ^ 2) + c * u ^ 2 * v) < 0 := by
  have huv0 : 0 < u * v := mul_pos hu hv
  have t1 : 4 * u ^ 2 ≤ 2 * (u * v) := by nlinarith
  nlinarith
