import LeanClassics.PiWalkS
import LeanClassics.ThetaBudgetS

/-!
# The theta corollaries from our own `ThetaDusart 7.2` (theta sharpening P2)

Rung C2 (`ThetaDusartPiSmall.primeCounting_gt_seventeen`) assumed the literature bound `ThetaDusart 3 2000`. Here
it is re-proved from `ThetaBudgetS.thetaDusart_S` (`ThetaDusart 7.2 (e^16.12)`, proved in Lean mod
`LiuHalfPlane`, `RHUpTo 12800` and `CertLowTable`):

* `primeCounting_gt_S`: `x / log x < π(x)` for every `x ≥ 17`. Below `4000` the existing kernel walk
  (`pi_gt_small`), on `[4000, 20100001)` the new walk (`PiWalkS.pi_gt_mid`), and from `20100001 ≥ 2 e^16.12` the
  Rosser–Schoenfeld argument `ThetaDusartCor.primeCounting_gt_of_thetaDusart` with `a = 7.2`, `Y = e^16.12`.
* `primeCounting_lt_S`: `π(x) < 1.25506 x / log x` for every `x > 1` (rung C3), and the `n`-th prime bounds
  `nth_prime_lower_S`, `nth_prime_upper_S`.
* `prime_gap_S`: a prime in `(x, x + 15.4 x / log² x]` for `x ≥ e^16.12` (a weaker C1; C1 itself needs `a ≤ 3`).
* `mertensProd_le_S`: explicit Mertens' third theorem with `a = 7.2` from `e^16.12`.
-/

open Real

noncomputable section

namespace LeanClassics.ThetaCorS

/-- `e^16.12 ≤ 10050000` (kernel-checked `16.12 ≤ log 10050000`). -/
lemma exp_1612_le : Real.exp (1612 / 100) ≤ 10050000 := by
  have h := ThetaDusartPiUpper.le_log_of_lo (q := 10050000) (r := 1612 / 100) (by norm_num) (by decide +kernel)
  push_cast at h
  exact (Real.le_log_iff_exp_le (by norm_num)).mp h

/-- **`π(x) > x / log x` for every `x ≥ 17`**, from `ThetaDusart 7.2 (e^16.12)` (no literature `θ` bound). -/
theorem primeCounting_gt_S (H : QuasiRH.LiuHalfPlane) (hT : PsiLowSum.RHUpTo 12800)
    (hC : RHUpToTable.CertLowTable) {x : ℝ} (hx : 17 ≤ x) :
    x / log x < (Nat.primeCounting ⌊x⌋₊ : ℝ) := by
  rcases lt_or_ge x 4000 with h | h
  · exact ThetaDusartPiSmall.pi_gt_small hx h
  rcases lt_or_ge x 20100001 with h' | h'
  · exact PiWalkS.pi_gt_mid h h'
  have hY := exp_1612_le
  have hlog : log (Real.exp (1612 / 100)) = 1612 / 100 := Real.log_exp _
  have hY2 : (2 : ℝ) ≤ Real.exp (1612 / 100) := by
    have := Real.add_one_le_exp (1612 / 100 : ℝ); linarith
  refine ThetaDusartCor.primeCounting_gt_of_thetaDusart (a := 72 / 10) (Y := Real.exp (1612 / 100))
    (by norm_num) hY2 ?_ ?_ (ThetaBudgetS.thetaDusart_S H hT hC) (by linarith)
  · rw [hlog]; norm_num
  · have hl2 : log (2 * Real.exp (1612 / 100)) = log 2 + 1612 / 100 := by
      rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', hlog]
    rw [hlog, hl2]
    have := Real.log_nonneg (show (1 : ℝ) ≤ 2 by norm_num)
    nlinarith

/-! ### C3: `π(x) < 1.25506 x / log x` -/

open ThetaDusartPiUpper in
set_option maxHeartbeats 1600000 in
/-- **`π(x) < 1.25506 x / log x` for `x ≥ 20100001`, from `ThetaDusart 7.2 (e^16.12)`.** Mathlib's
`π(x) = θ(x)/log x + ∫₂ˣ θ(t)/(t log² t) dt`, split at `16`, `2000` and `Y₀ = e^16.12`: `θ(t) ≤ log 4 · t` below `Y₀`
and `θ(t) ≤ (1 + 7.2/16.12²) t` above. This gives `π(x) ≤ q + 7.2 q/L² + 1.1734 q/L + 73003` (`q = x/L`, `L = log x`),
below `1.25506 q` once `L ≥ 16.81` and `q ≥ 1195000`. -/
theorem primeCounting_lt_large_S (hθ : MertensThirdTheta.ThetaDusart (72 / 10) (Real.exp (1612 / 100))) {x : ℝ}
    (hx : 20100001 ≤ x) : (Nat.primeCounting ⌊x⌋₊ : ℝ) < 1.25506 * (x / log x) := by
  obtain ⟨h2a, h2b⟩ := log_two_bounds
  obtain ⟨hYa, hYb⟩ := log_2000_bounds
  have hXlo : (16.81 : ℝ) ≤ log 20100001 := by
    have h := le_log_of_lo (q := 20100001) (r := 1681 / 100) (by norm_num) (by decide +kernel)
    push_cast at h; linarith
  have hXhi : log (20100001 : ℝ) ≤ 16.82 := by
    have h := log_le_of_hi (q := 20100001) (r := 1682 / 100) (by norm_num) (by decide +kernel)
    push_cast at h; linarith
  set Y0 := Real.exp (1612 / 100) with hY0
  have hY0le := exp_1612_le
  have hlY0 : log Y0 = 1612 / 100 := Real.log_exp _
  have hY0ge : (2000 : ℝ) ≤ Y0 := by
    have := Real.exp_le_exp.mpr (show log 2000 ≤ 1612 / 100 by linarith)
    rwa [Real.exp_log (by norm_num)] at this
  have hx2 : (2 : ℝ) ≤ x := by linarith
  have hx0 : 0 < x := by linarith
  have hY0x : Y0 ≤ x := by linarith
  set L := log x with hL
  have hLx : log 20100001 ≤ L := Real.log_le_log (by norm_num) hx
  have hL0 : 0 < L := by linarith
  set ℓ2 := log 2
  set ℓY := log 2000
  have hl4 : log 4 = 2 * ℓ2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; ring
  have hl16 : log 16 = 4 * ℓ2 := by
    rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; push_cast; ring
  -- the four integrals
  have hint := Chebyshev.integrableOn_theta_div_id_mul_log_sq x
  have ii : ∀ a b : ℝ, 2 ≤ a → a ≤ b → b ≤ x →
      IntervalIntegrable (fun t ↦ Chebyshev.theta t / (t * log t ^ 2)) MeasureTheory.volume a b :=
    fun a b ha hab hb => (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
      (hint.mono_set (Set.Icc_subset_Icc ha hb))
  have hs1 := intervalIntegral.integral_add_adjacent_intervals (ii 2 16 le_rfl (by norm_num) (by linarith))
    (ii 16 2000 (by norm_num) (by norm_num) (by linarith))
  have hs2 := intervalIntegral.integral_add_adjacent_intervals (ii 2 2000 le_rfl (by norm_num) (by linarith))
    (ii 2000 Y0 (by norm_num) hY0ge hY0x)
  have hs3 := intervalIntegral.integral_add_adjacent_intervals (ii 2 Y0 le_rfl (by linarith) hY0x)
    (ii Y0 x (by linarith) hY0x le_rfl)
  have hθ4 : ∀ t, 0 ≤ t → Chebyshev.theta t ≤ log 4 * t := fun t ht => Chebyshev.theta_le_log4_mul_x ht
  -- [2, 16]
  have I1 : ∫ t in (2 : ℝ)..16, Chebyshev.theta t / (t * log t ^ 2) ≤ 14 * (2 * ℓ2) / ℓ2 ^ 2 := by
    have hl2 : 0 < ℓ2 := by linarith
    have := intervalIntegral.integral_mono_on (show (2 : ℝ) ≤ 16 by norm_num) (ii 2 16 le_rfl (by norm_num)
      (by linarith)) (intervalIntegrable_const (c := 2 * ℓ2 / ℓ2 ^ 2)) fun t ht => by
        have ht0 : 0 < t := by linarith [ht.1]
        have hlt : ℓ2 ≤ log t := Real.log_le_log (by norm_num) ht.1
        calc Chebyshev.theta t / (t * log t ^ 2) ≤ log 4 * t / (t * log t ^ 2) :=
              div_le_div_of_nonneg_right (hθ4 t ht0.le) (by positivity)
          _ = 2 * ℓ2 / log t ^ 2 := by rw [hl4]; field_simp
          _ ≤ 2 * ℓ2 / ℓ2 ^ 2 := div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith)
    rw [intervalIntegral.integral_const, smul_eq_mul] at this
    linarith [show (16 - 2 : ℝ) * (2 * ℓ2 / ℓ2 ^ 2) = 14 * (2 * ℓ2) / ℓ2 ^ 2 by ring]
  -- [16, 2000]
  have I2 : ∫ t in (16 : ℝ)..2000, Chebyshev.theta t / (t * log t ^ 2)
      ≤ 2 * ℓ2 * (2000 / ℓY ^ 2 - 16 / (4 * ℓ2) ^ 2) / (1 - 2 / (4 * ℓ2)) := by
    have a := integral_theta_le (c := log 4) (y := 16) (z := 2000) (by norm_num) (by norm_num)
      fun t ht _ => hθ4 t (by linarith)
    have b := integral_inv_log_sq_le (y := 16) (z := 2000) (by norm_num) (by norm_num) (by rw [hl16]; linarith)
    rw [hl16] at b
    rw [hl4] at a
    have hl2 : 0 ≤ 2 * ℓ2 := by linarith
    calc _ ≤ 2 * ℓ2 * ∫ t in (16 : ℝ)..2000, 1 / log t ^ 2 := a
      _ ≤ 2 * ℓ2 * ((2000 / ℓY ^ 2 - 16 / (4 * ℓ2) ^ 2) / (1 - 2 / (4 * ℓ2))) :=
          mul_le_mul_of_nonneg_left b hl2
      _ = _ := by ring
  -- [2000, Y0]
  have hκY : 0 < 1 - 2 / ℓY := by rw [sub_pos, div_lt_one (by linarith)]; linarith
  have I2b : ∫ t in (2000 : ℝ)..Y0, Chebyshev.theta t / (t * log t ^ 2)
      ≤ 2 * ℓ2 * ((Y0 / (1612 / 100) ^ 2) / (1 - 2 / ℓY)) := by
    have a := integral_theta_le (c := log 4) (y := 2000) (z := Y0) (by norm_num) hY0ge
      fun t ht _ => hθ4 t (by linarith)
    have b := integral_inv_log_sq_le (y := 2000) (z := Y0) (by norm_num) hY0ge (by linarith)
    rw [hlY0] at b
    rw [hl4] at a
    have hl2 : 0 ≤ 2 * ℓ2 := by linarith
    have hg : 0 ≤ 2000 / ℓY ^ 2 := by positivity
    have b' : (Y0 / (1612 / 100) ^ 2 - 2000 / ℓY ^ 2) / (1 - 2 / ℓY) ≤ (Y0 / (1612 / 100) ^ 2) / (1 - 2 / ℓY) :=
      div_le_div_of_nonneg_right (by linarith) hκY.le
    calc _ ≤ 2 * ℓ2 * ∫ t in (2000 : ℝ)..Y0, 1 / log t ^ 2 := a
      _ ≤ _ := mul_le_mul_of_nonneg_left (b.trans b') hl2
  -- [Y0, x]
  set c2 := 1 + (72 / 10) / (1612 / 100 : ℝ) ^ 2
  have hκ0 : (0 : ℝ) < 1 - 2 / (1612 / 100) := by norm_num
  have I3 : ∫ t in Y0..x, Chebyshev.theta t / (t * log t ^ 2) ≤ c2 / (1 - 2 / (1612 / 100)) * (x / L ^ 2) := by
    have a := integral_theta_le (c := c2) (y := Y0) (z := x) (by linarith) hY0x fun t ht _ => by
      have ht0 : 0 < t := by linarith
      have hlt : (1612 / 100 : ℝ) ≤ log t := by rw [← hlY0]; exact Real.log_le_log (by positivity) ht
      have hb := (abs_le.mp (hθ t ht)).2
      have : 72 / 10 * t / log t ^ 2 ≤ 72 / 10 * t / (1612 / 100) ^ 2 :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith)
      have e : c2 * t = t + 72 / 10 * t / (1612 / 100) ^ 2 := by simp only [c2]; field_simp
      calc Chebyshev.theta t ≤ t + 72 / 10 * t / log t ^ 2 := by linarith
        _ ≤ t + 72 / 10 * t / (1612 / 100) ^ 2 := by linarith
        _ = c2 * t := e.symm
    have b := integral_inv_log_sq_le (y := Y0) (z := x) (by linarith) hY0x (by rw [hlY0]; norm_num)
    rw [hlY0] at b
    have hg : 0 ≤ Y0 / (1612 / 100 : ℝ) ^ 2 := by positivity
    have b' : (x / L ^ 2 - Y0 / (1612 / 100) ^ 2) / (1 - 2 / (1612 / 100)) ≤ (x / L ^ 2) / (1 - 2 / (1612 / 100)) :=
      div_le_div_of_nonneg_right (by linarith) hκ0.le
    have hc2 : 0 ≤ c2 := by simp only [c2]; positivity
    calc _ ≤ c2 * ∫ t in Y0..x, 1 / log t ^ 2 := a
      _ ≤ c2 * ((x / L ^ 2) / (1 - 2 / (1612 / 100))) := mul_le_mul_of_nonneg_left (b.trans b') hc2
      _ = _ := by ring
  -- θ(x)
  have hθx : Chebyshev.theta x ≤ x + 72 / 10 * x / L ^ 2 := by
    have := (abs_le.mp (hθ x hY0x)).2; linarith
  have hA : Chebyshev.theta x / L ≤ (x + 72 / 10 * x / L ^ 2) / L := div_le_div_of_nonneg_right hθx hL0.le
  -- constants
  have hC := const_le ℓ2 ℓY ⟨h2a, h2b⟩ ⟨hYa, hYb⟩
  have hg2000 : 2000 / ℓY ^ 2 ≤ 34.63 := by rw [div_le_iff₀ (by positivity)]; nlinarith
  have hK2 : 2 * ℓ2 * ((Y0 / (1612 / 100) ^ 2) / (1 - 2 / ℓY)) ≤ 72800 := by
    have hA0 : Y0 / (1612 / 100 : ℝ) ^ 2 ≤ 38676 := by rw [div_le_iff₀ (by norm_num)]; norm_num; linarith
    have hA1 : 0 ≤ Y0 / (1612 / 100 : ℝ) ^ 2 := by positivity
    have hk : 0.7368 ≤ 1 - 2 / ℓY := by
      have : 2 / ℓY ≤ 2 / 7.6 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hYa.le
      norm_num at this ⊢; linarith
    have hm : 2 * ℓ2 * (Y0 / (1612 / 100) ^ 2) ≤ 2 * 0.6931471808 * 38676 :=
      mul_le_mul (by linarith) hA0 hA1 (by norm_num)
    rw [mul_div_assoc', div_le_iff₀ hκY]
    nlinarith
  have hc3 : c2 / (1 - 2 / (1612 / 100)) ≤ 1.1734 := by
    rw [div_le_iff₀ hκ0]; simp only [c2]; norm_num
  have hpi : (Nat.primeCounting ⌊x⌋₊ : ℝ)
      ≤ (x + 72 / 10 * x / L ^ 2) / L + (168 + 34.63 + 72800) + 1.1734 * (x / L ^ 2) := by
    rw [Chebyshev.primeCounting_eq_theta_div_log_add_integral hx2, ← hs3, ← hs2, ← hs1]
    have hxl : 0 ≤ x / L ^ 2 := by positivity
    nlinarith
  -- numerics: q = x / L ≥ 20100001 / 16.82
  have hanti : log x / x ≤ log 20100001 / 20100001 :=
    Real.log_div_self_antitoneOn (by simp only [Set.mem_Ici]; linarith [Real.exp_one_lt_d9])
      (by simp only [Set.mem_Ici]; linarith [Real.exp_one_lt_d9]) hx
  set q := x / L with hq
  have hq0 : 0 < q := by positivity
  have hqb : 1195000 ≤ q := by
    have h1 : L / x ≤ 16.82 / 20100001 := by
      rw [← hL] at hanti; linarith [div_le_div_of_nonneg_right hXhi (show (0 : ℝ) ≤ 20100001 by norm_num)]
    rw [div_le_div_iff₀ hx0 (by norm_num)] at h1
    rw [hq, le_div_iff₀ hL0]
    nlinarith
  have hL1 : 16.81 ≤ L := by linarith
  have e1 : (x + 72 / 10 * x / L ^ 2) / L + (168 + 34.63 + 72800) + 1.1734 * (x / L ^ 2)
      = q + q * (72 / 10 / L ^ 2) + (168 + 34.63 + 72800) + q * (1.1734 / L) := by
    simp only [hq]; field_simp
  have t1 : 72 / 10 / L ^ 2 ≤ 72 / 10 / 282.5761 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by nlinarith)
  have t2 : 1.1734 / L ≤ 1.1734 / 16.81 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hL1
  have u1 := mul_le_mul_of_nonneg_left t1 hq0.le
  have u2 := mul_le_mul_of_nonneg_left t2 hq0.le
  rw [e1] at hpi
  norm_num at hqb u1 u2 ⊢
  linarith

/-- **`π(x) < 1.25506 x / log x` for every `x > 1`**, from `ThetaDusart 7.2 (e^16.12)` (no literature `θ`
bound). -/
theorem primeCounting_lt_S (H : QuasiRH.LiuHalfPlane) (hT : PsiLowSum.RHUpTo 12800)
    (hC : RHUpToTable.CertLowTable) {x : ℝ} (hx : 1 < x) :
    (Nat.primeCounting ⌊x⌋₊ : ℝ) < 1.25506 * (x / log x) := by
  rcases lt_or_ge x 25000 with h | h
  · exact ThetaDusartPiUpper.pi_lt_small hx h
  rcases lt_or_ge x 20100001 with h' | h'
  · exact PiWalkS.pi_lt_mid h h'
  · exact primeCounting_lt_large_S (ThetaBudgetS.thetaDusart_S H hT hC) h'

/-! ### The `n`-th prime -/

/-- **The `(n+1)`-th prime `p` satisfies `(n+1) log p < 1.25506 p`**, from `ThetaDusart 7.2 (e^16.12)`. -/
theorem nth_prime_lower_S (H : QuasiRH.LiuHalfPlane) (hT : PsiLowSum.RHUpTo 12800)
    (hC : RHUpToTable.CertLowTable) (n : ℕ) :
    ((n : ℝ) + 1) * log (Nat.nth Nat.Prime n) < 1.25506 * (Nat.nth Nat.Prime n : ℝ) := by
  set p := Nat.nth Nat.Prime n
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_nth_prime n).two_le
  have hL : 0 < log (p : ℝ) := Real.log_pos (by linarith)
  have h := primeCounting_lt_S H hT hC (x := p) (by linarith)
  rw [Nat.floor_natCast, ThetaDusartPiUpper.primeCounting_nth, ← mul_div_assoc, lt_div_iff₀ hL] at h
  push_cast at h
  exact h

/-- **The `(n+1)`-th prime `p ≥ 17` satisfies `p < (n+1) log p`**, from `ThetaDusart 7.2 (e^16.12)`. -/
theorem nth_prime_upper_S (H : QuasiRH.LiuHalfPlane) (hT : PsiLowSum.RHUpTo 12800)
    (hC : RHUpToTable.CertLowTable) (n : ℕ) (h17 : 17 ≤ Nat.nth Nat.Prime n) :
    (Nat.nth Nat.Prime n : ℝ) < ((n : ℝ) + 1) * log (Nat.nth Nat.Prime n) := by
  set p := Nat.nth Nat.Prime n
  have hp : (17 : ℝ) ≤ p := by exact_mod_cast h17
  have hL : 0 < log (p : ℝ) := Real.log_pos (by linarith)
  have h := primeCounting_gt_S H hT hC hp
  rw [Nat.floor_natCast, ThetaDusartPiUpper.primeCounting_nth, div_lt_iff₀ hL] at h
  push_cast at h
  exact h

/-! ### C1 (weaker constant) and Mertens' third theorem -/

/-- **Prime gaps from our own `θ` bound**: every `x ≥ e^16.12` has a prime in `(x, x + 15.4 x / log² x]`.
The side condition of `prime_gap_of_thetaDusart` is `7.2 · 15.4 = 110.88 < 16.12² = 259.8544`. This is C1 with
`15.4` in place of `7` (which needs `a ≤ 3`) and from `e^16.12` in place of `2000`, but it rests on
`LiuHalfPlane + RHUpTo 12800 + CertLowTable` instead of the hypothesis `ThetaDusart 3 2000`. -/
theorem prime_gap_S (H : QuasiRH.LiuHalfPlane) (hT : PsiLowSum.RHUpTo 12800)
    (hC : RHUpToTable.CertLowTable) {x : ℝ} (hx : Real.exp (1612 / 100) ≤ x) :
    ∃ p : ℕ, p.Prime ∧ x < p ∧ (p : ℝ) ≤ x + 154 / 10 * x / log x ^ 2 := by
  have hY1 : 1 < Real.exp (1612 / 100) := by
    have := Real.add_one_le_exp (1612 / 100 : ℝ); linarith
  obtain ⟨p, hp, h1, h2⟩ := ThetaDusartCor.prime_gap_of_thetaDusart (a := 72 / 10) (by norm_num) hY1
    (by rw [Real.log_exp]; norm_num) (ThetaBudgetS.thetaDusart_S H hT hC) hx
  exact ⟨p, hp, h1, by convert h2 using 3; norm_num⟩

/-- **Explicit Mertens' third theorem from our own `θ` bound**: for `y ≥ e^16.12`,
`∏_{p ≤ y} (1 − 1/p)⁻¹ ≤ e^γ log y · exp(7.2 (1/(2L²) + 4/(3L³)))`, `L = log y`. -/
theorem mertensProd_le_S (H : QuasiRH.LiuHalfPlane) (hT : PsiLowSum.RHUpTo 12800)
    (hC : RHUpToTable.CertLowTable) {y : ℝ} (hy : Real.exp (1612 / 100) ≤ y) :
    Gronwall.mertensProd y ≤ Real.exp eulerMascheroniConstant * log y *
      Real.exp (72 / 10 * (1 / (2 * log y ^ 2) + 4 / (3 * log y ^ 3))) := by
  have hY2 : (2 : ℝ) ≤ Real.exp (1612 / 100) := by
    have := Real.add_one_le_exp (1612 / 100 : ℝ); linarith
  exact MertensThirdTheta.mertensProd_le (ThetaBudgetS.thetaDusart_S H hT hC) hY2 hy

end LeanClassics.ThetaCorS
