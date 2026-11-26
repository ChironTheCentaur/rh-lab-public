import LeanClassics.PiLiRateLower
-- Control for rung 3b (DigammaLip, PiLiTails, PiLiKernel, PiLiRL, PiLiRate, PiLiRateLower): every line
-- marked FAIL must fail (pinned in controls/plant_pi_li_rate.sh); the positive controls after them must not.
open Filter Complex MeasureTheory Set LeanClassics.PiLiTest LeanClassics.PiLiEF LeanClassics.PiLiFejer LeanClassics.PiLiRate LeanClassics.PiLiRateLower LeanClassics.PiLiOmegaPM

-- 1. the rate without the coefficient κ (i.e. π > Li + √n/log n i.o., which this argument does not give)
example : ∃ᶠ n : ℕ in atTop, Li n + √(n : ℝ) / Real.log n < Nat.primeCounting n := frequently_rate -- FAIL
-- 2. upgraded to "eventually" (false: the lower side also happens infinitely often)
example : ∀ᶠ n : ℕ in atTop, Li n + κc n * √(n : ℝ) / Real.log n < Nat.primeCounting n := frequently_rate -- FAIL
-- 3. isBigO instead of isLittleO (not proved: the constant c₀ is fixed)
example : ¬ (fun n : ℕ => (Nat.primeCounting n : ℝ) - Li n) =O[atTop] fun n : ℕ => √(n : ℝ) * Real.log (Real.log (Real.log (n : ℝ))) / Real.log n := primeCounting_sub_Li_not_isLittleO -- FAIL
-- 4. the quantitative Riemann–Lebesgue bound without the support hypothesis
example {g : ℝ → ℂ} {L A v : ℝ} (hL : 0 ≤ L) (hA : 0 ≤ A) (hg : ∀ r r', ‖g r - g r'‖ ≤ L * |r - r'|) (hv : Real.pi ≤ v) : ‖∫ r, g r * cexp (I * v * r)‖ ≤ L * (A + 1) * Real.pi / v := LeanClassics.PiLiRL.norm_integral_mul_cexp_le hL hA hg hv -- FAIL
-- 5. the Fejér tail with Y = 0 (the bound (2T + 8/T)/Y needs Y > 0)
example {T : ℝ} (hT : 0 < T) : ∫ y, (Iio (-(0:ℝ))).indicator (W T) y ≤ (2 * T + 8 / T) / 0 := LeanClassics.PiLiTails.integral_Iio_W_le hT (by norm_num) -- FAIL
-- 6. the kernel bound with C independent of δ in the wrong place: ‖K̂‖ ≤ C/δ with no factor |γ|
example : ∃ C : ℝ, 0 ≤ C ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ γ : ℝ, ‖Khat δ γ‖ ≤ C / δ := LeanClassics.PiLiKernel.norm_Khat_mul_le -- FAIL
-- 7. digamma Lipschitz with the constant 1/a² alone
example {a : ℝ} (ha : 0 < a) {s s' : ℂ} (hs : s.re = a) (hs' : s'.re = a) : ‖Complex.digamma s - Complex.digamma s'‖ ≤ (1 / a ^ 2) * ‖s - s'‖ := LeanClassics.DigammaLip.norm_digamma_sub_le ha hs hs' -- FAIL
-- 8. the prime side with a coefficient that is not assumed monotone
example {κ : ℝ → ℝ} (hκ0 : ∀ x, 0 ≤ κ x) (hπ : ∀ᶠ n : ℕ in atTop, (Nat.primeCounting n : ℝ) ≤ Li n + κ n * √(n : ℝ) / Real.log n) : ∃ C₀ V₀ : ℝ, 2 ≤ V₀ ∧ ∀ δ v : ℝ, 0 < δ → δ ≤ 1 → V₀ ≤ v → cv v * (∑ k ∈ Finset.Icc 0 ⌊Real.exp (v + 1)⌋₊, ArithmeticFunction.vonMangoldt k * φ δ v (Real.log k) - ∫ u, Real.exp u * φ δ v u) ≤ C₀ + 2 * Real.exp (1 / 2) * κ (Real.exp (v + 1)) := prime_side_le_mono hκ0 hπ -- FAIL
-- 9. the lower side from the UPPER prime-side hypothesis
example (hRH : RiemannHypothesis) (hπ : ∀ᶠ n : ℕ in atTop, (Nat.primeCounting n : ℝ) ≤ Li n - κc n * √(n : ℝ) / Real.log n) : False := false_of_rate_lower hRH hπ -- FAIL
-- 10. log log (2v+1) ≤ 5 log T from log v ≤ T³ instead of T⁴
example {T v₁ : ℝ} (hT : 4 ≤ T) (hv : 2 ≤ v₁) (hlogv : Real.log v₁ ≤ T ^ 3) : Real.log (Real.log (2 * v₁ + 1)) ≤ 5 * Real.log T := loglog_le hT hv hlogv -- FAIL

-- Positive controls: the true statements, retyped
example : ∃ᶠ n : ℕ in atTop, Li n + κc n * √(n : ℝ) / Real.log n < Nat.primeCounting n := frequently_rate
example (hRH : RiemannHypothesis) : ∃ᶠ n : ℕ in atTop, Li n + κc n * √(n : ℝ) / Real.log n < Nat.primeCounting n := frequently_rate_of_RH hRH
example : ¬ (fun n : ℕ => (Nat.primeCounting n : ℝ) - Li n) =o[atTop] fun n : ℕ => √(n : ℝ) * Real.log (Real.log (Real.log (n : ℝ))) / Real.log n := primeCounting_sub_Li_not_isLittleO
example {g : ℝ → ℂ} {L A v : ℝ} (hL : 0 ≤ L) (hA : 0 ≤ A) (hg : ∀ r r', ‖g r - g r'‖ ≤ L * |r - r'|) (hsupp : ∀ r, A < |r| → g r = 0) (hv : Real.pi ≤ v) : ‖∫ r, g r * cexp (I * v * r)‖ ≤ L * (A + 1) * Real.pi / v := LeanClassics.PiLiRL.norm_integral_mul_cexp_le hL hA hg hsupp hv
example {T Y : ℝ} (hT : 0 < T) (hY : 0 < Y) : ∫ y, (Iio (-Y)).indicator (W T) y ≤ (2 * T + 8 / T) / Y := LeanClassics.PiLiTails.integral_Iio_W_le hT hY
example : ∃ C : ℝ, 0 ≤ C ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ γ : ℝ, ‖Khat δ γ‖ * |γ| ≤ C / δ := LeanClassics.PiLiKernel.norm_Khat_mul_le
example {a : ℝ} (ha : 0 < a) {s s' : ℂ} (hs : s.re = a) (hs' : s'.re = a) : ‖Complex.digamma s - Complex.digamma s'‖ ≤ (1 / a ^ 2 + 1 / a) * ‖s - s'‖ := LeanClassics.DigammaLip.norm_digamma_sub_le ha hs hs'
example {κ : ℝ → ℝ} (hκ0 : ∀ x, 0 ≤ κ x) (hκ : Monotone κ) (hπ : ∀ᶠ n : ℕ in atTop, (Nat.primeCounting n : ℝ) ≤ Li n + κ n * √(n : ℝ) / Real.log n) : ∃ C₀ V₀ : ℝ, 2 ≤ V₀ ∧ ∀ δ v : ℝ, 0 < δ → δ ≤ 1 → V₀ ≤ v → cv v * (∑ k ∈ Finset.Icc 0 ⌊Real.exp (v + 1)⌋₊, ArithmeticFunction.vonMangoldt k * φ δ v (Real.log k) - ∫ u, Real.exp u * φ δ v u) ≤ C₀ + 2 * Real.exp (1 / 2) * κ (Real.exp (v + 1)) := prime_side_le_mono hκ0 hκ hπ
example (hRH : RiemannHypothesis) (hπ : ∀ᶠ n : ℕ in atTop, Li n - κc n * √(n : ℝ) / Real.log n ≤ (Nat.primeCounting n : ℝ)) : False := false_of_rate_lower hRH hπ
example {T v₁ : ℝ} (hT : 4 ≤ T) (hv : 2 ≤ v₁) (hlogv : Real.log v₁ ≤ T ^ 4) : Real.log (Real.log (2 * v₁ + 1)) ≤ 5 * Real.log T := loglog_le hT hv hlogv
example : (∃ᶠ n : ℕ in atTop, Li n + κc n * √(n : ℝ) / Real.log n < Nat.primeCounting n) ∧ (∃ᶠ n : ℕ in atTop, (Nat.primeCounting n : ℝ) < Li n - κc n * √(n : ℝ) / Real.log n) := primeCounting_sub_Li_rate_omega_pm
