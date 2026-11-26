import DbnConverse
-- Control for HeatFlowLogDeriv: the lines marked FAIL must each fail; nothing else may.
open DbnConverse DbnConverse.HeatFlow DbnConverse.HeatFlow.LogDeriv DbnConverse.HeatFlow.Velocity DbnConverse.HeatFlow.Certificate DeBruijnNewman Real

-- 1. S = +Im L (sign flipped)
example {t : ℝ} {w : ℂ} (hz : H t w = 0) (hd : deriv (H t) w ≠ 0) (hh : 0 < w.im) (hzeros : ∀ u : ℂ, H t u = 0 → |u.im| ≤ w.im) {Y : ℝ} (hY : w.im < Y) : ∑' k : Option (ZIdx t), famC w k * pairKernel Y (famD w k) (famV w k) = (L t ⟨w.re, Y⟩).im := (S_fam_eq hz hd hh hzeros hY).2 -- FAIL
-- 2. ∂_pS = +Re L' (sign flipped)
example {t : ℝ} {w : ℂ} (hz : H t w = 0) (hd : deriv (H t) w ≠ 0) (hh : 0 < w.im) (hzeros : ∀ u : ℂ, H t u = 0 → |u.im| ≤ w.im) {Y : ℝ} (hY : w.im < Y) : ∑' k : Option (ZIdx t), famC w k * pairKernelDeriv Y (famD w k) (famV w k) = (deriv (L t) ⟨w.re, Y⟩).re := (dS_fam_eq hz hd hh hzeros hY).2 -- FAIL
-- 3. S identity without the height condition Y > h
example {t : ℝ} {w : ℂ} (hz : H t w = 0) (hd : deriv (H t) w ≠ 0) (hh : 0 < w.im) (hzeros : ∀ u : ℂ, H t u = 0 → |u.im| ≤ w.im) {Y : ℝ} : ∑' k : Option (ZIdx t), famC w k * pairKernel Y (famD w k) (famV w k) = -(L t ⟨w.re, Y⟩).im := (S_fam_eq hz hd hh hzeros).2 -- FAIL
-- 4. pair kernel without the conjugate term
example {x Y : ℝ} {a : ℂ} (hY : |a.im| < Y) : pairKernel Y (x - a.re) |a.im| = -(1 / ((⟨x, Y⟩ : ℂ) - a)).im := pairKernel_eq_neg_im_at hY -- FAIL
-- 5. kernel derivative as Im instead of Re
example {x Y : ℝ} {a : ℂ} (hY : |a.im| < Y) : pairKernelDeriv Y (x - a.re) |a.im| = (1 / ((⟨x, Y⟩ : ℂ) - a) ^ 2).im + (1 / ((⟨x, Y⟩ : ℂ) - (starRingEnd ℂ) a) ^ 2).im := pairKernelDeriv_eq_re_at hY -- FAIL
-- 6. reflection without the sign
example (t : ℝ) (u : ℂ) : L t (-(starRingEnd ℂ) u) = (starRingEnd ℂ) (L t u) := L_neg_conj t u -- FAIL
-- 7. the assembly without HB's Lemma head
example {X : ℝ} {i : ℕ} (hi : i < 24) (htwo : TwoDensity X i) (hk : TopSimpleAttain i) : TopZeroKernel' i := topZeroKernel'_of_twoDensity hi htwo hk -- FAIL
-- 8. the converse TopZeroKernel' → TwoDensity
example {X : ℝ} {i : ℕ} (h : TopZeroKernel' i) : TwoDensity X i := by apply topZeroKernel'_of_twoDensity -- FAIL
-- passing controls
example {t : ℝ} {w : ℂ} (hz : H t w = 0) (hd : deriv (H t) w ≠ 0) (hh : 0 < w.im) (hzeros : ∀ u : ℂ, H t u = 0 → |u.im| ≤ w.im) {Y : ℝ} (hY : w.im < Y) : ∑' k : Option (ZIdx t), famC w k * pairKernel Y (famD w k) (famV w k) = -(L t ⟨w.re, Y⟩).im := (S_fam_eq hz hd hh hzeros hY).2
example {X : ℝ} {i : ℕ} (hi : i < 24) (hh : HeadLemma X) (htwo : TwoDensity X i) (hk : TopSimpleAttain i) : TopZeroKernel' i := topZeroKernel'_of_twoDensity hi hh htwo hk
