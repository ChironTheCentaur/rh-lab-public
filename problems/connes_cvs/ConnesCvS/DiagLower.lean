import ConnesCvS.LemmaAX2

/-!
# Lean rung H3-3: the diagonal lower bound `a_n ≥ log n − log log 2 − (7/10)/n`, every `n ≥ 1`

`WeilCvS.aW n = (2/L) Bclosed n n − b_n/n` (`L = log 2`, `c = c_n = 2πn/L`, `β_j = 2j + 5/2`). For `n ≥ 1`
(`aW_eq`):

`a_n = (2/L) poleR − γ − log π − (2/L) Ik(1/2) + Σ_j (t_j + r_j) − b_n/n`,

* `(2/L) Ik(b) = 2b/(b² + c²) − r(b)`, `r(b) = (4/L) b² (1 − 2^{−b})/(b² + c²)² ≥ 0` (`Ik_diag`);
* `t_j = 1/(j + 1) − g_c(j)`, `g_c(y) = 2(2y + 5/2)/((2y + 5/2)² + c²)`; `t_j = (β_j/2 + c²)/((j + 1)(β_j² + c²)) ≥ 0`.

Lower bound for `Σ t_j` (no digamma): `Σ_{j<J} 1/(j+1) = H_J > log J + γ` (mathlib); `∫_0^J g_c` is
`(log((2J + 5/2)² + c²) − log(25/4 + c²))/2`; on `[j, j + 1]`, `g_c(j) − g_c(y) ≤ 4/(β_j² + c²)` (algebra), and
`Σ_j 4/(β_j² + c²) = (4/c) Σ_j f_c(j + 1) ≤ π/c` (the antitone sum-integral bound of `LemmaAX2`). Letting `J → ∞`:
`Σ_j t_j ≥ γ − log 2 + log c − π/c` (`tsum_tc_ge`). Then, with `log c = log 2 + log π + log n − log L`,
`π/c = L/(2n) ≤ 0.35/n`, `1/c² ≤ 0.014/n`, `b_n ≤ 0.3` (`bPos_near_quarter`):

| Lean name | statement |
|---|---|
| **`diag_lower`** | every `n ≥ 1`: `log n − log (log 2) − (7/10)/n ≤ aW n` |
| **`diag_lower_num`** | every `n ≥ 1`: `log n + 3665/10000 − (7/10)/n ≤ aW n` |
| `diag_lower_paper` | every `n ≥ 1`: `log n + 0.3665 − 1.3485/n ≤ aW n` (EVERYN Lemma A(ii) with the paper's constants) |

Float gate (not a certificate): `(a_n − log n + log log 2)·n` is `+0.0168` at `n = 1`, `+6.5e−6` at `n = 3000`
(gate/ab3000.json); the H3 row test over `j > 20` with `K0 = 0.366`, `Ca = 0.7` keeps margin `0.86` at `j = 21` (it needs `> 1/50`; gate/price7.py with these constants).
No `sorry`, no new axiom.
-/

open Real Finset MeasureTheory Filter Topology

noncomputable section

namespace ConnesCvS.DiagLower

open WeilCvS EntryClosed SineForm LemmaAX2

/-! ## The pieces -/

/-- `g_c(y) = 2(2y + 5/2)/((2y + 5/2)² + c²)`. -/
def gc (c y : ℝ) : ℝ := 2 * (2 * y + 5 / 2) / ((2 * y + 5 / 2) ^ 2 + c ^ 2)

/-- `t_j = 1/(j + 1) − g_c(j)`. -/
def tc (c : ℝ) (j : ℕ) : ℝ := 1 / ((j : ℝ) + 1) - gc c j

/-- `r_j = (4/L) β_j² (1 − e^{−β_j L})/(β_j² + c²)²`, `β_j = 2j + 5/2`. -/
def rc (c : ℝ) (j : ℕ) : ℝ :=
  4 / Real.log 2 * (2 * (j : ℝ) + 5 / 2) ^ 2 * (1 - Real.exp (-((2 * (j : ℝ) + 5 / 2) * Real.log 2))) /
    ((2 * (j : ℝ) + 5 / 2) ^ 2 + c ^ 2) ^ 2

lemma sigma_diag (n : ℕ) : (-1 : ℝ) ^ (n + n) = 1 := by rw [← two_mul, pow_mul]; norm_num

lemma k0_diag {n : ℕ} (hn : 1 ≤ n) : k0 (Real.log 2) n n = Real.log 2 / 2 := by
  unfold k0
  rw [if_neg (by omega), if_pos rfl]
  ring

lemma poleR_diag_nonneg (n : ℕ) : 0 ≤ poleR (Real.log 2) n n := by
  unfold poleR
  rw [sigma_diag]
  positivity

/-- `(2/L) Ik(b) = 2b/(b² + c²) − (4/L) b² (1 − e^{−bL})/(b² + c²)²` on the diagonal. -/
lemma Ik_diag {n : ℕ} (hn : 1 ≤ n) {b : ℝ} (hb : 0 < b) :
    2 / Real.log 2 * Ik (Real.log 2) n n b =
      2 * b / (b ^ 2 + cc (Real.log 2) n ^ 2) -
      4 / Real.log 2 * b ^ 2 * (1 - Real.exp (-(b * Real.log 2))) / (b ^ 2 + cc (Real.log 2) n ^ 2) ^ 2 := by
  have hc := cc_pos hn
  have hL := log2_pos
  unfold Ik Sf LCf
  rw [if_neg (by omega), if_pos rfl, sigma_diag]
  have hD : 0 < b ^ 2 + cc (Real.log 2) n ^ 2 := by positivity
  field_simp
  ring

/-- **`a_n` on the diagonal, split.** -/
theorem aW_eq {n : ℕ} (hn : 1 ≤ n) :
    aW n = 2 / Real.log 2 * poleR (Real.log 2) n n - Real.eulerMascheroniConstant - Real.log π
      - 2 / Real.log 2 * Ik (Real.log 2) n n (1 / 2)
      + ∑' j : ℕ, (tc (cc (Real.log 2) n) j + rc (cc (Real.log 2) n) j) - bPos n / n := by
  have hL := log2_pos
  have hn0 : (n : ℤ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hterm : ∀ j : ℕ, 2 / Real.log 2 * (k0 (Real.log 2) n n / ((j : ℝ) + 1) -
      Ik (Real.log 2) n n (2 * j + 5 / 2)) = tc (cc (Real.log 2) n) j + rc (cc (Real.log 2) n) j := by
    intro j
    rw [mul_sub, Ik_diag hn (by positivity), k0_diag hn]
    unfold tc gc rc
    have : (0 : ℝ) < (j : ℝ) + 1 := by positivity
    field_simp
    ring
  have hsum : 2 / Real.log 2 * ∑' j : ℕ, (k0 (Real.log 2) n n / ((j : ℝ) + 1) -
      Ik (Real.log 2) n n (2 * j + 5 / 2)) = ∑' j : ℕ, (tc (cc (Real.log 2) n) j + rc (cc (Real.log 2) n) j) := by
    rw [← tsum_mul_left]; exact tsum_congr hterm
  have hB : 2 / Real.log 2 * Bclosed n n = 2 / Real.log 2 * poleR (Real.log 2) n n +
      2 / Real.log 2 * ((-Real.eulerMascheroniConstant - Real.log π) * k0 (Real.log 2) n n) -
      2 / Real.log 2 * Ik (Real.log 2) n n (1 / 2) +
      2 / Real.log 2 * ∑' j : ℕ, (k0 (Real.log 2) n n / ((j : ℝ) + 1) - Ik (Real.log 2) n n (2 * j + 5 / 2)) := by
    unfold Bclosed; ring
  have hk : 2 / Real.log 2 * ((-Real.eulerMascheroniConstant - Real.log π) * k0 (Real.log 2) n n) =
      -Real.eulerMascheroniConstant - Real.log π := by
    rw [k0_diag hn]; field_simp
  unfold aW
  rw [if_neg hn0, Int.natAbs_natCast, hB, hsum, hk]
  ring

/-! ## `t_j` and `r_j`: signs and summability -/

lemma tc_eq (c : ℝ) (j : ℕ) :
    tc c j = ((2 * (j : ℝ) + 5 / 2) / 2 + c ^ 2) / (((j : ℝ) + 1) * ((2 * (j : ℝ) + 5 / 2) ^ 2 + c ^ 2)) := by
  unfold tc gc
  have h1 : (0 : ℝ) < (j : ℝ) + 1 := by positivity
  have h2 : (0 : ℝ) < (2 * (j : ℝ) + 5 / 2) ^ 2 + c ^ 2 := by positivity
  field_simp
  ring

lemma tc_nonneg (c : ℝ) (j : ℕ) : 0 ≤ tc c j := by rw [tc_eq]; positivity

lemma tc_le (c : ℝ) (j : ℕ) : tc c j ≤ (1 + c ^ 2) * (1 / ((j : ℝ) + 1) ^ 2) := by
  rw [tc_eq]
  have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  set β := 2 * (j : ℝ) + 5 / 2 with hβ
  have h1 : (0 : ℝ) < (j : ℝ) + 1 := by positivity
  have h2 : (0 : ℝ) < β ^ 2 + c ^ 2 := by positivity
  have hjb : (j : ℝ) + 1 ≤ β := by rw [hβ]; linarith
  have hb1 : 1 ≤ β := by rw [hβ]; linarith
  have hc2 := sq_nonneg c
  have key : (β / 2 + c ^ 2) * ((j : ℝ) + 1) ≤ (1 + c ^ 2) * (β ^ 2 + c ^ 2) := by
    nlinarith [mul_le_mul_of_nonneg_left hjb (by linarith : (0 : ℝ) ≤ β), mul_nonneg hc2 (sub_nonneg.2 hjb),
      mul_nonneg hc2 (mul_nonneg (by linarith : (0 : ℝ) ≤ β - 1) (by linarith : (0 : ℝ) ≤ β)),
      mul_nonneg hc2 hc2, mul_nonneg hc2 (sq_nonneg β)]
  rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_right key h1.le]

lemma summable_inv_sq : Summable fun j : ℕ => 1 / ((j : ℝ) + 1) ^ 2 := by
  have := (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)
  simpa using this

lemma summable_tc (c : ℝ) : Summable (tc c) :=
  Summable.of_nonneg_of_le (tc_nonneg c) (tc_le c) (summable_inv_sq.mul_left _)

lemma one_sub_exp_mem (j : ℕ) : 0 ≤ 1 - Real.exp (-((2 * (j : ℝ) + 5 / 2) * Real.log 2)) ∧
    1 - Real.exp (-((2 * (j : ℝ) + 5 / 2) * Real.log 2)) ≤ 1 := by
  have hL := log2_pos
  have hE1 : Real.exp (-((2 * (j : ℝ) + 5 / 2) * Real.log 2)) ≤ 1 := by
    rw [Real.exp_le_one_iff]; nlinarith [Nat.cast_nonneg (α := ℝ) j]
  exact ⟨by linarith, by linarith [Real.exp_pos (-((2 * (j : ℝ) + 5 / 2) * Real.log 2))]⟩

lemma rc_nonneg (c : ℝ) (j : ℕ) : 0 ≤ rc c j := by
  have hL := log2_pos
  have := (one_sub_exp_mem j).1
  unfold rc; positivity

lemma rc_le (c : ℝ) (j : ℕ) : rc c j ≤ 4 / Real.log 2 * (1 / ((j : ℝ) + 1) ^ 2) := by
  have hL := log2_pos
  obtain ⟨hE0, hE1⟩ := one_sub_exp_mem j
  have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  unfold rc
  set β := 2 * (j : ℝ) + 5 / 2 with hβ
  set E := 1 - Real.exp (-(β * Real.log 2))
  have hjb : (j : ℝ) + 1 ≤ β := by rw [hβ]; linarith
  have h1 : (0 : ℝ) < (j : ℝ) + 1 := by positivity
  have hc2 := sq_nonneg c
  have hK : (0 : ℝ) < 4 / Real.log 2 := by positivity
  -- β² E (j+1)² ≤ β² β² ≤ (β² + c²)²
  have hA : β ^ 2 * E * ((j : ℝ) + 1) ^ 2 ≤ (β ^ 2 + c ^ 2) ^ 2 := by
    have s1 : ((j : ℝ) + 1) ^ 2 ≤ β ^ 2 := by nlinarith
    have s2 : β ^ 2 * E * ((j : ℝ) + 1) ^ 2 ≤ β ^ 2 * 1 * β ^ 2 := by
      apply mul_le_mul (mul_le_mul_of_nonneg_left hE1 (sq_nonneg _)) s1 (sq_nonneg _)
      positivity
    nlinarith [mul_nonneg hc2 (sq_nonneg β), mul_nonneg hc2 hc2]
  rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
  have := mul_le_mul_of_nonneg_left hA hK.le
  nlinarith [this]

lemma summable_rc (c : ℝ) : Summable (rc c) :=
  Summable.of_nonneg_of_le (rc_nonneg c) (rc_le c) (summable_inv_sq.mul_left _)

/-! ## The sum of `g_c` against its integral -/

lemma gc_cont {c : ℝ} (hc : 0 < c) : Continuous (gc c) := by
  unfold gc
  exact Continuous.div (by fun_prop) (by fun_prop) fun y => by positivity

lemma gc_sub_le (c : ℝ) (j : ℕ) {y : ℝ} (hy0 : (j : ℝ) ≤ y) (hy1 : y ≤ j + 1) :
    gc c j - gc c y ≤ 4 / ((2 * (j : ℝ) + 5 / 2) ^ 2 + c ^ 2) := by
  have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  unfold gc
  set β := 2 * (j : ℝ) + 5 / 2 with hβ
  set β' := 2 * y + 5 / 2 with hβ'
  have hb : 0 < β := by rw [hβ]; linarith
  have h1 : β ≤ β' := by rw [hβ, hβ']; linarith
  have h2 : β' ≤ β + 2 := by rw [hβ, hβ']; linarith
  have hb' : 0 < β' := by linarith
  have hD : 0 < β ^ 2 + c ^ 2 := by positivity
  have hD' : 0 < β' ^ 2 + c ^ 2 := by positivity
  have key : 2 * β * (β' ^ 2 + c ^ 2) - (β ^ 2 + c ^ 2) * (2 * β') ≤ 4 * (β' ^ 2 + c ^ 2) := by
    nlinarith [mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ β + 2 - β') hb.le) hb'.le,
      mul_nonneg (sub_nonneg.2 h1) hb'.le, mul_nonneg (sub_nonneg.2 h1) (sq_nonneg c), sq_nonneg c,
      mul_nonneg hb.le (sub_nonneg.2 h1)]
  rw [div_sub_div _ _ hD.ne' hD'.ne', div_le_div_iff₀ (by positivity) hD]
  nlinarith [mul_le_mul_of_nonneg_right key hD.le]

lemma gc_le_int {c : ℝ} (hc : 0 < c) (j : ℕ) :
    gc c j - 4 / ((2 * (j : ℝ) + 5 / 2) ^ 2 + c ^ 2) ≤ ∫ y in (j : ℝ)..((j : ℝ) + 1), gc c y := by
  have h := intervalIntegral.integral_mono_on (show (j : ℝ) ≤ j + 1 by linarith)
    (intervalIntegrable_const (μ := volume) (c := gc c j - 4 / ((2 * (j : ℝ) + 5 / 2) ^ 2 + c ^ 2)))
    ((gc_cont hc).intervalIntegrable _ _) (fun y hy => by have := gc_sub_le c j hy.1 hy.2; linarith)
  simpa using h

lemma sum_gc_le {c : ℝ} (hc : 0 < c) (J : ℕ) :
    ∑ j ∈ range J, gc c j ≤
      (∫ y in (0 : ℝ)..J, gc c y) + ∑ j ∈ range J, 4 / ((2 * (j : ℝ) + 5 / 2) ^ 2 + c ^ 2) := by
  have hadj := intervalIntegral.sum_integral_adjacent_intervals (a := fun k : ℕ => (k : ℝ)) (μ := volume)
    (f := gc c) (n := J) (fun k _ => (gc_cont hc).intervalIntegrable _ _)
  simp only [Nat.cast_zero, Nat.cast_succ] at hadj
  rw [← hadj, ← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  have := gc_le_int hc j
  linarith

lemma integral_gc {c : ℝ} (hc : 0 < c) (M : ℝ) :
    ∫ y in (0 : ℝ)..M, gc c y = (Real.log ((2 * M + 5 / 2) ^ 2 + c ^ 2) - Real.log (25 / 4 + c ^ 2)) / 2 := by
  have hd : ∀ y, HasDerivAt (fun y => Real.log ((2 * y + 5 / 2) ^ 2 + c ^ 2) / 2) (gc c y) y := by
    intro y
    have hpos : 0 < (2 * y + 5 / 2) ^ 2 + c ^ 2 := by positivity
    have h1 : HasDerivAt (fun y => (2 * y + 5 / 2) ^ 2 + c ^ 2) (2 * (2 * y + 5 / 2) * 2) y := by
      have h0 : HasDerivAt (fun y => 2 * y + 5 / 2) 2 y := by
        simpa using ((hasDerivAt_id y).const_mul 2).add_const (5 / 2)
      have := (h0.pow 2).add_const (c ^ 2)
      convert this using 1
      push_cast; ring
    have h2 := (h1.log hpos.ne').div_const 2
    convert h2 using 1
    unfold gc
    field_simp
    try ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hd y) ((gc_cont hc).intervalIntegrable _ _)]
  norm_num
  ring

lemma sum_fc_succ_le {c : ℝ} (hc : 0 < c) (J : ℕ) : ∑ j ∈ range J, fc c ((j + 1 : ℕ) : ℝ) ≤ π / 4 := by
  have h := (fc_antitoneOn_Icc hc J).sum_le_integral
  simp only [zero_add] at h
  refine h.trans ?_
  rw [integral_fc hc]
  have := Real.arctan_lt_pi_div_two ((2 * J + 1 / 2) / c)
  have := Real.arctan_pos.2 (show (0 : ℝ) < 1 / (2 * c) by positivity)
  linarith

lemma sum_err_le {c : ℝ} (hc : 0 < c) (J : ℕ) :
    ∑ j ∈ range J, 4 / ((2 * (j : ℝ) + 5 / 2) ^ 2 + c ^ 2) ≤ π / c := by
  have e : ∀ j : ℕ, 4 / ((2 * (j : ℝ) + 5 / 2) ^ 2 + c ^ 2) = 4 / c * fc c ((j + 1 : ℕ) : ℝ) := by
    intro j
    unfold fc
    push_cast
    have : 0 < (2 * (j : ℝ) + 5 / 2) ^ 2 + c ^ 2 := by positivity
    have : 0 < (2 * ((j : ℝ) + 1) + 1 / 2) ^ 2 + c ^ 2 := by positivity
    field_simp
    ring
  simp_rw [e]
  rw [← mul_sum]
  have := sum_fc_succ_le hc J
  calc 4 / c * ∑ j ∈ range J, fc c ((j + 1 : ℕ) : ℝ) ≤ 4 / c * (π / 4) :=
        mul_le_mul_of_nonneg_left this (by positivity)
    _ = π / c := by field_simp

/-! ## `Σ t_j ≥ γ − log 2 + log c − π/c` -/

lemma sum_tc_eq (c : ℝ) (J : ℕ) : ∑ j ∈ range J, tc c j = (harmonic J : ℝ) - ∑ j ∈ range J, gc c j := by
  unfold tc
  rw [sum_sub_distrib]
  congr 1
  unfold harmonic
  push_cast
  simp [one_div]

lemma harmonic_gt {J : ℕ} (hJ : 1 ≤ J) : Real.log J + Real.eulerMascheroniConstant < harmonic J := by
  have := Real.eulerMascheroniConstant_lt_eulerMascheroniSeq' J
  unfold Real.eulerMascheroniSeq' at this
  rw [if_neg (by omega)] at this
  linarith

/-- The partial sums, `J ≥ 1`. -/
lemma sum_tc_ge {c : ℝ} (hc : 0 < c) {J : ℕ} (hJ : 1 ≤ J) :
    Real.eulerMascheroniConstant - Real.log 2 + Real.log (25 / 4 + c ^ 2) / 2 - π / c -
      (65 / 4 + c ^ 2) / 8 / J ≤ ∑ j ∈ range J, tc c j := by
  have hJ' : (1 : ℝ) ≤ J := by exact_mod_cast hJ
  have hJ0 : (0 : ℝ) < J := by linarith
  rw [sum_tc_eq]
  have hg := sum_gc_le hc J
  rw [integral_gc hc] at hg
  have he := sum_err_le hc J
  have hH := harmonic_gt hJ
  -- log((2J + 5/2)² + c²) ≤ 2 log 2 + 2 log J + x
  set Y := (2 * (J : ℝ) + 5 / 2) ^ 2 + c ^ 2 with hY
  have hYp : 0 < Y := by positivity
  have hlogY : Real.log Y ≤ 2 * Real.log 2 + 2 * Real.log J + (Y / (4 * (J : ℝ) ^ 2) - 1) := by
    have h := Real.log_le_sub_one_of_pos (show 0 < Y / (4 * (J : ℝ) ^ 2) by positivity)
    rw [Real.log_div hYp.ne' (by positivity), Real.log_mul (by norm_num) (by positivity), Real.log_pow,
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow] at h
    push_cast at h
    linarith
  have hx : Y / (4 * (J : ℝ) ^ 2) - 1 ≤ (65 / 4 + c ^ 2) / 4 / J := by
    rw [hY, div_sub_one (by positivity), div_le_div_iff₀ (by positivity) hJ0]
    have hc2 := sq_nonneg c
    nlinarith [mul_le_mul_of_nonneg_left hJ' (by positivity : (0 : ℝ) ≤ 65 / 4 + c ^ 2),
      mul_nonneg hc2 (by linarith : (0 : ℝ) ≤ (J : ℝ) - 1), mul_nonneg hJ0.le (by linarith : (0 : ℝ) ≤ (J : ℝ) - 1)]
  have e8 : (65 / 4 + c ^ 2) / 8 / (J : ℝ) = ((65 / 4 + c ^ 2) / 4 / J) / 2 := by ring
  rw [e8]
  linarith

/-- **`Σ_j t_j ≥ γ − log 2 + log c − π/c`.** -/
theorem tsum_tc_ge {c : ℝ} (hc : 0 < c) :
    Real.eulerMascheroniConstant - Real.log 2 + Real.log c - π / c ≤ ∑' j, tc c j := by
  set A := Real.eulerMascheroniConstant - Real.log 2 + Real.log (25 / 4 + c ^ 2) / 2 - π / c
  have hlim : Tendsto (fun J : ℕ => A - (65 / 4 + c ^ 2) / 8 / (J : ℝ)) atTop (𝓝 A) := by
    simpa using (tendsto_const_div_atTop_nhds_zero_nat ((65 / 4 + c ^ 2) / 8)).const_sub A
  have hA : A ≤ ∑' j, tc c j := by
    refine le_of_tendsto hlim ?_
    filter_upwards [eventually_ge_atTop 1] with J hJ
    exact (sum_tc_ge hc hJ).trans ((summable_tc c).sum_le_tsum _ fun j _ => tc_nonneg c j)
  have hlog : Real.log c ≤ Real.log (25 / 4 + c ^ 2) / 2 := by
    have h := Real.log_le_log (by positivity : 0 < c ^ 2) (by linarith : c ^ 2 ≤ 25 / 4 + c ^ 2)
    rw [Real.log_pow] at h
    push_cast at h
    linarith
  have hAdef : A = Real.eulerMascheroniConstant - Real.log 2 + Real.log (25 / 4 + c ^ 2) / 2 - π / c := rfl
  linarith

/-! ## The diagonal bound -/

lemma log_cc {n : ℕ} (hn : 1 ≤ n) :
    Real.log (cc (Real.log 2) n) = Real.log 2 + Real.log π - Real.log (Real.log 2) + Real.log n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hL := log2_pos
  rw [cc_eq, Real.log_mul (by positivity) hn'.ne', Real.log_div (by positivity) hL.ne',
    Real.log_mul (by norm_num) Real.pi_pos.ne']

/-- **Diagonal lower bound (EVERYN Lemma A(ii)) for Connes's x = 2 matrix, every `n ≥ 1`, no hypothesis**:
`a_n ≥ log n − log log 2 − (7/10)/n`. -/
theorem diag_lower {n : ℕ} (hn : 1 ≤ n) :
    Real.log n - Real.log (Real.log 2) - 7 / 10 / n ≤ aW n := by
  set c := cc (Real.log 2) n with hcdef
  have hc : 0 < c := cc_pos hn
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hL := log2_pos
  have hL7 := log2_lt
  have hπ := Real.pi_pos
  have hπ3 := Real.pi_gt_three
  rw [aW_eq hn]
  -- the series
  have hT := tsum_tc_ge hc
  have hS : ∑' j, (tc c j + rc c j) = ∑' j, tc c j + ∑' j, rc c j := (summable_tc c).tsum_add (summable_rc c)
  have hR : 0 ≤ ∑' j, rc c j := tsum_nonneg (rc_nonneg c)
  -- the pole and the `b = 1/2` moment
  have hP : 0 ≤ 2 / Real.log 2 * poleR (Real.log 2) n n := mul_nonneg (by positivity) (poleR_diag_nonneg n)
  have hI : 2 / Real.log 2 * Ik (Real.log 2) n n (1 / 2) ≤ 1 / c ^ 2 := by
    rw [Ik_diag hn (by norm_num)]
    have hE : 0 ≤ 1 - Real.exp (-(1 / 2 * Real.log 2)) := by
      have : Real.exp (-(1 / 2 * Real.log 2)) ≤ 1 := by rw [Real.exp_le_one_iff]; linarith
      linarith
    have h0 : 0 ≤ 4 / Real.log 2 * (1 / 2) ^ 2 * (1 - Real.exp (-(1 / 2 * Real.log 2))) /
        ((1 / 2) ^ 2 + c ^ 2) ^ 2 := by positivity
    have h1 : 2 * (1 / 2) / ((1 / 2 : ℝ) ^ 2 + c ^ 2) ≤ 1 / c ^ 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
    linarith
  -- b_n ≤ 3/10
  have hb : bPos n / n ≤ 3 / 10 / n := by
    have := (abs_le.1 (bPos_near_quarter hn)).2
    have h20 : 1 / 20 / (n : ℝ) ≤ 1 / 20 := by rw [div_le_iff₀ hn0]; nlinarith
    exact div_le_div_of_nonneg_right (by linarith) hn0.le
  -- the constants
  have hlc := log_cc hn
  have hpc : π / c = Real.log 2 / 2 / n := by rw [hcdef, cc_eq]; field_simp
  have hpc' : π / c ≤ 35 / 100 / n := by rw [hpc]; exact div_le_div_of_nonneg_right (by linarith) hn0.le
  have hc2 : 1 / c ^ 2 ≤ 2 / 100 / n := by
    rw [hcdef, cc_eq, div_le_div_iff₀ (by positivity) hn0]
    have hπ2 : 9 < π ^ 2 := pi_sq_gt
    have : (2 * π / Real.log 2 * n) ^ 2 = 4 * π ^ 2 * n ^ 2 / Real.log 2 ^ 2 := by
      field_simp; norm_num
    rw [this, mul_div_assoc', le_div_iff₀ (by positivity)]
    have hL2 : Real.log 2 ^ 2 ≤ 49 / 100 := by nlinarith
    have q1 : (n : ℝ) * Real.log 2 ^ 2 ≤ n * (49 / 100) := mul_le_mul_of_nonneg_left hL2 hn0.le
    have q2 : (n : ℝ) ≤ n ^ 2 := by nlinarith
    have q3 : 9 * (n : ℝ) ^ 2 ≤ π ^ 2 * n ^ 2 := mul_le_mul_of_nonneg_right hπ2.le (sq_nonneg _)
    nlinarith
  have e : 7 / 10 / (n : ℝ) = 35 / 100 / n + 2 / 100 / n + 3 / 10 / n + 3 / 100 / n := by ring
  have h3 : (0 : ℝ) ≤ 3 / 100 / n := by positivity
  rw [hS]
  linarith

/-- `−log log 2 ≥ 0.3665`: `log 2 · e^{0.3665} ≤ 1` (`exp_bound`, 6 terms). -/
lemma neg_loglog2_ge : (3665 / 10000 : ℝ) ≤ -Real.log (Real.log 2) := by
  have hL := log2_pos
  have hb := Real.exp_bound (x := 3665 / 10000) (by rw [abs_of_pos (by norm_num)]; norm_num) (n := 6) (by norm_num)
  have hexp : Real.exp (3665 / 10000) ≤ 1442677 / 1000000 := by
    rw [abs_le] at hb
    norm_num [Finset.sum_range_succ, Nat.factorial] at hb ⊢
    linarith [hb.2]
  have hl2 := Real.log_two_lt_d9
  have hle : Real.log 2 ≤ Real.exp (-(3665 / 10000)) := by
    rw [Real.exp_neg, le_inv_comm₀ hL (Real.exp_pos _)]
    rw [inv_eq_one_div, le_div_iff₀ hL]
    nlinarith [Real.exp_pos (3665 / 10000 : ℝ)]
  have := Real.log_le_log hL hle
  rw [Real.log_exp] at this
  linarith

/-- **`a_n ≥ log n + 0.3665 − 0.7/n`, every `n ≥ 1`.** -/
theorem diag_lower_num {n : ℕ} (hn : 1 ≤ n) : Real.log n + 3665 / 10000 - 7 / 10 / n ≤ aW n := by
  have := diag_lower hn
  have := neg_loglog2_ge
  linarith

/-- EVERYN Lemma A(ii) with the paper's constants `K0 = 0.3665`, `Ca = 1.3485`. -/
theorem diag_lower_paper {n : ℕ} (hn : 1 ≤ n) : Real.log n + 3665 / 10000 - 13485 / 10000 / n ≤ aW n := by
  have := diag_lower_num hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have : 7 / 10 / (n : ℝ) ≤ 13485 / 10000 / n := div_le_div_of_nonneg_right (by norm_num) hn0.le
  linarith

end ConnesCvS.DiagLower
