import LeanClassics.RobinSF7Chain

/-!
# 7-free Robin from `ThetaDusart 3.7 e^{16.12}` and the small range (rung S2 + assembly)

* `prod_f7_lt_walk`: `∏_{p ≤ y} f7 p < e^γ log y` at every prime `670 ≤ y < 10 400 000` (kernel walk `RobinSF7*`).
* `robinIneq_of_le661`: a 7-free `n` with every prime factor `≤ 661` and `log n ≥ 663` satisfies Robin:
  `∏_{p ≤ 661} f7 p ≤ 12720318978963 / 2^40 < 1.78095 · log 663` (`small661ok`, kernel).
* `SmallRange7`: Robin for every 7-free `n > 5040` with `log n < 663`. A named Prop here; proved (no hypothesis) as
  `smallRange7` in `RobinSevenFreeFinal` (rung S3: colossally-abundant bound plus a finite range).
* **`robinIneq_of_sevenFree_of_theta`**: `ThetaDusart 3.7 e^{16.12}` and `SmallRange7` ⇒ Robin for every 7-free
  `n > 5040`. `robinIneq_of_sevenFree_of_theta3`: the same from `ThetaDusart 3 2000`.
-/

open Real Finset LeanClassics.Robin LeanClassics.RobinFiveFree LeanClassics.RobinPrimorialUncond
  LeanClassics.RobinSevenFree LeanClassics.RobinSF7
open ArithmeticFunction (sigma)

noncomputable section

namespace LeanClassics.RobinSevenFreeTheta

/-- **Rung S3** (proved in `RobinSevenFreeFinal.smallRange7`): Robin for every 7-free `n > 5040` with `log n < 663`. -/
def SmallRange7 : Prop := ∀ n : ℕ, SevenFree n → 5040 < n → log (n : ℝ) < 663 → RobinIneq n

lemma S_eq_range7 (y : ℕ) : S (y : ℝ) = (range (y + 1)).filter Nat.Prime := by
  ext p; simp [mem_S]

/-- **The walk range**: `∏_{p ≤ y} f7 p < e^γ log y` at every prime `670 ≤ y < 10 400 000`. -/
theorem prod_f7_lt_walk {y : ℕ} (hy : y.Prime) (h1 : 670 ≤ y) (h2 : y < 10400000) :
    ∏ p ∈ S (y : ℝ), f7 p < exp eulerMascheroniConstant * log y := by
  rw [S_eq_range7]
  exact good_end.2 y h1 h2 hy

/-- Product of a 7-free `n` against `e^γ log log n`, from a bound on `∏_{p ≤ y} f7`. -/
lemma robinIneq_of_prod_lt {n : ℕ} {y : ℝ} {c : ℝ} (h7 : SevenFree n) (hn0 : n ≠ 0)
    (hP : ∀ p ∈ n.primeFactors, (p : ℝ) ≤ y) (hc : ∏ p ∈ S y, f7 p < c)
    (hcl : c ≤ exp eulerMascheroniConstant * log (log n)) : RobinIneq n := by
  have hnr : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn0
  have h4 : (sigma 1 n : ℝ) / n < exp eulerMascheroniConstant * log (log n) :=
    ((sigma_div_le_prod_f7 hn0 h7).trans (prod_f7_le_of_le hP)).trans_lt (hc.trans_le hcl)
  unfold RobinIneq
  rw [div_lt_iff₀ hnr] at h4
  linarith

theorem robinIneq_of_mid7f {n y : ℕ} (h7 : SevenFree n) (hy : y.Prime) (hy1 : 670 ≤ y) (hy2 : y < 10400000)
    (hP : ∀ p ∈ n.primeFactors, p ≤ y) (hyn : (y : ℝ) ≤ log n) : RobinIneq n := by
  have hyr : (0 : ℝ) < y := by exact_mod_cast hy.pos
  have hn0 : n ≠ 0 := by rintro rfl; simp at hyn; linarith
  refine robinIneq_of_prod_lt h7 hn0 (fun p hp => by exact_mod_cast hP p hp) (prod_f7_lt_walk hy hy1 hy2) ?_
  exact mul_le_mul_of_nonneg_left (log_le_log hyr hyn) (exp_pos _).le

/-- The kernel check behind `robinIneq_of_le661`. -/
theorem small661ok : ((12720318978963 : ℕ) : ℚ) / 2 ^ 40 < 178095 / 100000 * (lg 663).lo := by
  decide +kernel

theorem robinIneq_of_le661 {n : ℕ} (h7 : SevenFree n) (hP : ∀ p ∈ n.primeFactors, p ≤ 661)
    (hz : 663 ≤ log (n : ℝ)) : RobinIneq n := by
  have hn0 : n ≠ 0 := by rintro rfl; simp at hz; linarith
  have hS : ∏ p ∈ S ((661 : ℕ) : ℝ), f7 p = PR7 662 := by rw [S_eq_range7]; rfl
  have hc := (Rat.cast_lt (K := ℝ)).mpr small661ok
  push_cast at hc
  have hlg := lg_lo (q := 663) (by norm_num)
  push_cast at hlg
  have hg := LeanClassics.EulerGammaBounds.exp_eulerMascheroniConstant_gt
  have hpr := pr7_662
  push_cast at hpr
  refine robinIneq_of_prod_lt (y := ((661 : ℕ) : ℝ)) h7 hn0 (fun p hp => by exact_mod_cast hP p hp)
    (c := 178095 / 100000 * ((lg 663).lo : ℝ)) (by rw [hS]; linarith) ?_
  have h663 : log (663 : ℝ) ≤ log (log n) := log_le_log (by norm_num) hz
  have hl0 : (0 : ℝ) ≤ log 663 := log_nonneg (by norm_num)
  have hgp := exp_pos eulerMascheroniConstant
  nlinarith

lemma prime_ge_670 {q : ℕ} (hq : q.Prime) (h : 661 < q) : 670 ≤ q := by
  by_contra hc
  interval_cases q <;> norm_num at hq

/-- **Robin's inequality for every 7-free `n > 5040`**, from `|θ(x) − x| ≤ 3.7 x/log² x` (`x ≥ e^{16.12}`) and the
small range `log n < 663` (`SmallRange7`). -/
theorem robinIneq_of_sevenFree_of_theta
    (hθ : MertensThirdTheta.ThetaDusart (37 / 10) (exp (1612 / 100))) (hS : SmallRange7) :
    ∀ n : ℕ, SevenFree n → 5040 < n → RobinIneq n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n IH =>
  intro h7 hn
  rcases lt_or_ge (log (n : ℝ)) 663 with hsm | hbig
  · exact hS n h7 hn hsm
  have hne : n.primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr (by omega)
  set q := n.primeFactors.max' hne with hq
  have hqmem : q ∈ n.primeFactors := max'_mem _ _
  have hqp : q.Prime := Nat.prime_of_mem_primeFactors hqmem
  have hmax : ∀ p ∈ n.primeFactors, p ≤ q := fun p hp => le_max' _ _ hp
  rcases lt_or_ge (log (n : ℝ)) q with hlog | hlog
  · exact robinIneq_of_large_prime7 h7 hn hqp (Nat.dvd_of_mem_primeFactors hqmem) hlog
      fun m hm hm' h7m => IH m hm h7m hm'
  rcases Nat.lt_or_ge 661 q with h661 | h661
  · rcases Nat.lt_or_ge q 10400000 with hY | hY
    · exact robinIneq_of_mid7f h7 hqp (prime_ge_670 hqp h661) hY hmax hlog
    · have hz : (10400000 : ℝ) ≤ log n := le_trans (by exact_mod_cast hY) hlog
      exact robinIneq_of_large_log7 hθ h7 (fun p hp => le_trans (by exact_mod_cast hmax p hp) hlog) hz
  · exact robinIneq_of_le661 h7 (fun p hp => (hmax p hp).trans h661) hbig

/-- The same from `ThetaDusart 3 2000` (Dusart's theorem form, the 5-free rung's hypothesis). -/
theorem robinIneq_of_sevenFree_of_theta3 (hθ : MertensThirdTheta.ThetaDusart 3 2000) (hS : SmallRange7) :
    ∀ n : ℕ, SevenFree n → 5040 < n → RobinIneq n :=
  robinIneq_of_sevenFree_of_theta (thetaDusart37_of_3_2000 hθ) hS

end LeanClassics.RobinSevenFreeTheta
