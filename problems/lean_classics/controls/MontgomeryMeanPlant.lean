import LeanClassics.MontgomeryMean
-- Control for MontgomeryMean: every example before "Positive controls" MUST fail
-- (lines pinned in controls/plant_montgomery_mean.sh); the positive controls after it MUST NOT.
open Complex LeanClassics.MontgomeryEF LeanClassics.MontgomeryPrime LeanClassics.MontgomeryMean

-- 1. Peetre's inequality with constant 1 instead of 2
example (γ t : ℝ) : 1 / (1 + (γ - t) ^ 2) ≤ (1 + t ^ 2) / (1 + γ ^ 2) := peetre γ t
-- 2. the square comparison with 1/ε instead of 1 + 1/ε
example {Z P : ℂ} {e ε : ℝ} (h : ‖Z + P‖ ≤ e) (hε : 0 < ε) :
    |‖Z‖ ^ 2 - ‖P‖ ^ 2| ≤ ε * ‖P‖ ^ 2 + (1 / ε) * e ^ 2 := sq_diff_le h hε
-- 3. the error mean square with 32 instead of 64
example {a L N T : ℝ} (hN : 0 ≤ N) (hL : 0 ≤ L) (hT : 0 ≤ T) :
    ∫ t in (0 : ℝ)..T, (N * (KG + 2 * Real.exp a * (Real.exp (L / 2) + Real.exp (-(L / 2))) / (1 + t ^ 2))) ^ 2
      ≤ 2 * N ^ 2 * KG ^ 2 * T + 32 * N ^ 2 * Real.exp (2 * a) * Real.exp L := integral_E_sq_le hN hL hT
-- 4. the mean square of Z without RH
example : ∃ K : ℝ, 0 ≤ K ∧ ∀ {g : ℝ → ℂ} {a L M T ε : ℝ}, ContDiff ℝ 2 g → 0 ≤ a → (∀ v, g v ≠ 0 → |v| ≤ a) →
    (∀ v, ‖g v‖ ≤ M) → a < L → 0 ≤ T → 0 < ε →
    |(∫ t in (0 : ℝ)..T, ‖Zr g L t‖ ^ 2) - T * (L * (∫ v : ℝ, ‖g v‖ ^ 2) + ∫ v : ℝ, v * ‖g v‖ ^ 2)|
      ≤ (1 + ε) * (T * (Ng (WL (fun v => ((‖g v‖ ^ 2 : ℝ) : ℂ)) L) * (K + 2 * Real.exp a * Real.exp (-(L / 2)))
            + M ^ 2 * Real.exp (-(L - a)) * ((L + a) * (2 * Real.exp ((L + a) / 2) * (L + a))))
          + 52 * M ^ 2 * (L + a) ^ 2 * Real.exp (L + a))
        + ε * T * (L * (∫ v : ℝ, ‖g v‖ ^ 2) + ∫ v : ℝ, v * ‖g v‖ ^ 2)
        + (1 + 1 / ε) * (2 * Ng g ^ 2 * KG ^ 2 * T + 64 * Ng g ^ 2 * Real.exp (2 * a) * Real.exp L) :=
  zero_sum_mean_sq ‹_›
-- 5. the mean square of Z with the ε T Mn term dropped
example (hRH : RiemannHypothesis) : ∃ K : ℝ, 0 ≤ K ∧ ∀ {g : ℝ → ℂ} {a L M T ε : ℝ}, ContDiff ℝ 2 g → 0 ≤ a →
    (∀ v, g v ≠ 0 → |v| ≤ a) → (∀ v, ‖g v‖ ≤ M) → a < L → 0 ≤ T → 0 < ε →
    |(∫ t in (0 : ℝ)..T, ‖Zr g L t‖ ^ 2) - T * (L * (∫ v : ℝ, ‖g v‖ ^ 2) + ∫ v : ℝ, v * ‖g v‖ ^ 2)|
      ≤ (1 + ε) * (T * (Ng (WL (fun v => ((‖g v‖ ^ 2 : ℝ) : ℂ)) L) * (K + 2 * Real.exp a * Real.exp (-(L / 2)))
            + M ^ 2 * Real.exp (-(L - a)) * ((L + a) * (2 * Real.exp ((L + a) / 2) * (L + a))))
          + 52 * M ^ 2 * (L + a) ^ 2 * Real.exp (L + a))
        + (1 + 1 / ε) * (2 * Ng g ^ 2 * KG ^ 2 * T + 64 * Ng g ^ 2 * Real.exp (2 * a) * Real.exp L) :=
  zero_sum_mean_sq hRH

-- Positive controls: the true statements, retyped, are accepted.
example (γ t : ℝ) : 1 / (1 + (γ - t) ^ 2) ≤ 2 * (1 + t ^ 2) / (1 + γ ^ 2) := peetre γ t
example {Z P : ℂ} {e ε : ℝ} (h : ‖Z + P‖ ≤ e) (hε : 0 < ε) :
    |‖Z‖ ^ 2 - ‖P‖ ^ 2| ≤ ε * ‖P‖ ^ 2 + (1 + 1 / ε) * e ^ 2 := sq_diff_le h hε
example (hRH : RiemannHypothesis) : ∃ K : ℝ, 0 ≤ K ∧ ∀ {g : ℝ → ℂ} {a L M T ε : ℝ}, ContDiff ℝ 2 g → 0 ≤ a →
    (∀ v, g v ≠ 0 → |v| ≤ a) → (∀ v, ‖g v‖ ≤ M) → a < L → 0 ≤ T → 0 < ε →
    |(∫ t in (0 : ℝ)..T, ‖Zr g L t‖ ^ 2) - T * (L * (∫ v : ℝ, ‖g v‖ ^ 2) + ∫ v : ℝ, v * ‖g v‖ ^ 2)|
      ≤ (1 + ε) * (T * (Ng (WL (fun v => ((‖g v‖ ^ 2 : ℝ) : ℂ)) L) * (K + 2 * Real.exp a * Real.exp (-(L / 2)))
            + M ^ 2 * Real.exp (-(L - a)) * ((L + a) * (2 * Real.exp ((L + a) / 2) * (L + a))))
          + 52 * M ^ 2 * (L + a) ^ 2 * Real.exp (L + a))
        + ε * T * (L * (∫ v : ℝ, ‖g v‖ ^ 2) + ∫ v : ℝ, v * ‖g v‖ ^ 2)
        + (1 + 1 / ε) * (2 * Ng g ^ 2 * KG ^ 2 * T + 64 * Ng g ^ 2 * Real.exp (2 * a) * Real.exp L) :=
  zero_sum_mean_sq hRH
