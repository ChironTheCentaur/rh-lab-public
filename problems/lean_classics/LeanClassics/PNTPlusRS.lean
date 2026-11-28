/- rh-lab attribution notice: this file contains text from another repository.
* the constant `c₀` and statement text, verbatim: from AlexKontorovich/PrimeNumberTheoremAnd (https://github.com/AlexKontorovich/PrimeNumberTheoremAnd), commit a4fb6989b07e9c76b511807ae93e33e25b820e9b,
  file `PrimeNumberTheoremAnd/IEANTN/RosserSchoenfeld/RosserSchoenfeldPrime.lean`.
  Copyright its contributors (the PrimeNumberTheoremAnd project). Licensed under the Apache License, Version 2.0; see NOTICE at the repository root.
Everything else in this file is rh-lab's own (Apache-2.0). -/
import LeanClassics.RS12
import LeanClassics.ThetaBudgetS

/-!
# PNT+ ready pack, part 2: Rosser-Schoenfeld Theorem 12 in PNT+'s own statement form

PrimeNumberTheoremAnd (AlexKontorovich/PrimeNumberTheoremAnd, Apache-2.0) states
`RS_prime.theorem_12 {x : ℝ} (hx : 0 < x) : ψ x < c₀ * x` (`c₀ = 1.03883`) with a `sorry` body
(`PrimeNumberTheoremAnd/IEANTN/RosserSchoenfeld/RosserSchoenfeldPrime.lean:1015` at upstream main `a4fb6989`); it is
used by upstream's FKS2.lean and BKLNW.lean. `c₀` is copied verbatim from upstream
`RosserSchoenfeldPrime_tables.lean`.

* `x < 10106809`: unconditional, `RS12.psi_lt_below` (lcm walk to 4096, prime-sum chain on exact prime counts above).
* `x ≥ e^{16.12}` (≈ 1.0031e7): from the Dusart-form θ bound `ThetaDusart 7.2 (e^{16.12})` alone: `θ(x) ≤ x + 7.2 x / log² x`
  and Mathlib's `ψ(x) − θ(x) ≤ ψ(x^{1/2}) + ψ(x^{1/3}) + ψ(x^{1/5})` with `ψ(y) ≤ log 4 · y + 2 √y log y` give
  `ψ(x) ≤ x (1 + 7.2/16.12² + 8.1589/2980) < 1.03883 x`.

So `theorem_12_of` takes only `ThetaDusart 7.2 (e^{16.12})`, and `theorem_12` takes the three Props of
`ThetaBudgetS.thetaDusart_S` (`LiuHalfPlane`, `RHUpTo 12800`, `CertLowTable`), the same hypotheses as part 1.
Statement fidelity: `scripts/rs_theorem12/check_statement.py` against `upstream_rs12_a4fb6989.txt`.
-/

noncomputable section

namespace LeanClassics.PNTPlusRS

open LeanClassics.RS12 (cR cR_eq psi_lt_below)

/-- `ψ(x) < c₀ x` for `x ≥ e^{16.12}`, from `ThetaDusart 7.2 (e^{16.12})`. -/
theorem psi_lt_high (hθ : MertensThirdTheta.ThetaDusart (72 / 10) (Real.exp (1612 / 100))) {x : ℝ}
    (hx : Real.exp (1612 / 100) ≤ x) : Chebyshev.psi x < 103883 / 100000 * x := by
  have hx0 : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hx
  set ℓ := Real.log x with hℓdef
  have hxe : Real.exp ℓ = x := Real.exp_log hx0
  have hℓ : 1612 / 100 ≤ ℓ := by
    rw [hℓdef, ← Real.log_exp (1612 / 100)]; exact Real.log_le_log (Real.exp_pos _) hx
  have hℓ0 : 0 < ℓ := by linarith
  -- θ
  have hθx := hθ x hx
  rw [← hℓdef] at hθx
  have hθ1 : Chebyshev.theta x ≤ x + 72 / 10 * x / ℓ ^ 2 := by linarith [(abs_le.mp hθx).2]
  have hℓ2 : 72 / 10 * x / ℓ ^ 2 ≤ 72 / 10 * x / (1612 / 100) ^ 2 := by
    apply div_le_div_of_nonneg_left (by positivity) (by norm_num)
    exact pow_le_pow_left₀ (by norm_num) hℓ 2
  -- ψ − θ
  have hPT := Chebyshev.psi_sub_theta_le_psi_add_psi_add_psi x
  have p2 := LeanClassics.ThetaBudgetQ.psi_root_le hℓ0.le (by norm_num : (0 : ℝ) < 2)
  have p3 := LeanClassics.ThetaBudgetQ.psi_root_le hℓ0.le (by norm_num : (0 : ℝ) < 3)
  have p5 := LeanClassics.ThetaBudgetQ.psi_root_le hℓ0.le (by norm_num : (0 : ℝ) < 5)
  rw [hxe] at p2 p3 p5
  -- everything against E = exp(ℓ/2)
  set E := Real.exp (ℓ / 2) with hE
  have hEE : E * E = x := by rw [hE, ← Real.exp_add, ← hxe]; congr 1; ring
  have hE8 : 2980 ≤ E := by
    have h1 : Real.exp 8 ≤ E := Real.exp_le_exp.mpr (by linarith)
    have h2 : (2.7182818283 : ℝ) ^ 8 ≤ Real.exp 1 ^ 8 :=
      pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le 8
    rw [← Real.exp_nat_mul] at h2
    norm_num at h2
    linarith
  have hE0 : 0 < E := Real.exp_pos _
  -- the root terms
  have e2 : Real.exp (ℓ / 2 / 2) * Real.exp (ℓ / 2 / 2) = E := by rw [hE, ← Real.exp_add]; congr 1; ring
  have e3 : Real.exp (ℓ / 3) ≤ E := Real.exp_le_exp.mpr (by linarith)
  have e5 : Real.exp (ℓ / 5) ≤ E := Real.exp_le_exp.mpr (by linarith)
  have e3b : Real.exp (ℓ / 3 / 2) * Real.exp (ℓ / 3) = E := by rw [hE, ← Real.exp_add]; congr 1; ring
  have e5b : Real.exp (ℓ / 5 / 2) * Real.exp (2 * ℓ / 5) = E := by rw [hE, ← Real.exp_add]; congr 1; ring
  -- ℓ ≤ 2 exp(ℓ/4), (2ℓ/3) ≤ exp(ℓ/3), (2ℓ/5) ≤ exp(2ℓ/5)
  have q2 : ℓ / 2 ≤ Real.exp (ℓ / 2 / 2) := by
    have := Real.quadratic_le_exp_of_nonneg (show 0 ≤ ℓ / 2 / 2 by positivity); nlinarith
  have q3 : 2 * ℓ / 3 ≤ Real.exp (ℓ / 3) := by
    have := Real.quadratic_le_exp_of_nonneg (show 0 ≤ ℓ / 3 by positivity); nlinarith
  have q5 : 2 * ℓ / 5 ≤ Real.exp (2 * ℓ / 5) := by
    have := Real.add_one_le_exp (2 * ℓ / 5); linarith
  have t2 : 2 * Real.exp (ℓ / 2 / 2) * (ℓ / 2) ≤ 2 * E := by
    have := mul_le_mul_of_nonneg_left q2 (Real.exp_pos (ℓ / 2 / 2)).le
    rw [← e2]; linarith
  have t3 : 2 * Real.exp (ℓ / 3 / 2) * (ℓ / 3) ≤ E := by
    have := mul_le_mul_of_nonneg_left q3 (Real.exp_pos (ℓ / 3 / 2)).le
    rw [← e3b]; linarith
  have t5 : 2 * Real.exp (ℓ / 5 / 2) * (ℓ / 5) ≤ E := by
    have := mul_le_mul_of_nonneg_left q5 (Real.exp_pos (ℓ / 5 / 2)).le
    rw [← e5b]; linarith
  have hsub : Chebyshev.psi x - Chebyshev.theta x ≤ (3 * (13863 / 10000) + 4) * E := by
    linarith
  have hEx : E ≤ x / 2980 := by
    rw [le_div_iff₀ (by norm_num), ← hEE]
    have := mul_le_mul_of_nonneg_left hE8 hE0.le
    linarith
  have hfin : 72 / 10 * x / (1612 / 100) ^ 2 + (3 * (13863 / 10000) + 4) * (x / 2980)
      < (103883 / 100000 - 1) * x := by
    have : 72 / 10 * x / (1612 / 100) ^ 2 + (3 * (13863 / 10000) + 4) * (x / 2980)
        = (72 / 10 / (1612 / 100) ^ 2 + (3 * (13863 / 10000) + 4) / 2980) * x := by ring
    rw [this]; exact mul_lt_mul_of_pos_right (by norm_num) hx0
  have hEx' : (3 * (13863 / 10000) + 4) * E ≤ (3 * (13863 / 10000) + 4) * (x / 2980) :=
    mul_le_mul_of_nonneg_left hEx (by norm_num)
  linarith

/-! ### Upstream's statement form (`open` line of upstream `RosserSchoenfeldPrime.lean`) -/

open Chebyshev Finset Nat Real MeasureTheory Filter Asymptotics

/-- Upstream `c₀` (PrimeNumberTheoremAnd/IEANTN/RosserSchoenfeld/RosserSchoenfeldPrime_tables.lean). -/
def c₀ : ℝ := 1.03883

lemma c₀_eq : c₀ = cR := by rw [cR_eq]; norm_num [c₀]

/-- RS Theorem 12 from the Dusart-form θ bound `ThetaDusart 7.2 (e^{16.12})` alone. -/
theorem theorem_12_of (hθ : MertensThirdTheta.ThetaDusart (72 / 10) (Real.exp (1612 / 100))) {x : ℝ} (hx : 0 < x) :
    ψ x < c₀ * x := by
  rcases lt_or_ge x 10106809 with h | h
  · rw [c₀_eq]; exact psi_lt_below hx h
  · have he : Real.exp (1612 / 100) ≤ x := by
      have h16 : Real.exp (1612 / 100) ≤ 10106809 := by
        have h1 : Real.exp (1612 / 100) = Real.exp 1 ^ 16 * Real.exp (12 / 100) := by
          rw [← Real.exp_nat_mul, ← Real.exp_add]; norm_num
        have h2 : Real.exp (12 / 100) < 1 / (1 - 12 / 100) :=
          Real.exp_bound_div_one_sub_of_interval' (by norm_num) (by norm_num)
        have h3 : Real.exp 1 ^ 16 ≤ (2.7182818286 : ℝ) ^ 16 :=
          pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_d9.le 16
        rw [h1]
        calc Real.exp 1 ^ 16 * Real.exp (12 / 100) ≤ (2.7182818286 : ℝ) ^ 16 * (1 / (1 - 12 / 100)) :=
              mul_le_mul h3 h2.le (Real.exp_pos _).le (by norm_num)
          _ ≤ 10106809 := by norm_num
      linarith
    rw [c₀]; have := psi_lt_high hθ he; norm_num at this ⊢; linarith

theorem theorem_12 (H : QuasiRH.LiuHalfPlane) (hT : PsiLowSum.RHUpTo 12800) (hC : RHUpToTable.CertLowTable) {x : ℝ} (hx : 0 < x) : ψ x < c₀ * x :=
  theorem_12_of (ThetaBudgetS.thetaDusart_S H hT hC) hx

end LeanClassics.PNTPlusRS
