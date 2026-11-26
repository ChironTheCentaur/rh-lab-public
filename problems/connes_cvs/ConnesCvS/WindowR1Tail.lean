import ConnesCvS.WindowR1
import ConnesCvS.DiagLower

/-!
# Lean rung W-3, part 2: the R1 tail, so R1 holds for every `N` with no hypothesis

Discharges the named Prop `WindowR1.R1Tail` (rung W-3 part 1. Plan:
(W_PLAN.md rung W-3,). Float gate: `W3b/gate_w3b.py` there. No derivatives, no Lemma A constants.

**Route.** With `L = log 2`, `c = c_n = 2πn/L`, `β_j = 2j + 5/2`, `φ(β) = c²/(β² + c²)²` (`atil_split`, every `n ≥ 1`):

    ã_n = −γ − log π + Σ_j t_j − (4/L)(Σ_j φ(β_j) − Σ_j e^{−β_j L} φ(β_j)) + P_n + 1/(4n),

(the `r_j` sum and the `b_n` sine sum combine termwise into `−(4/L)(1 − e^{−β_j L}) φ(β_j)`, `rc_sub_SS`). Then

* `Σ t_j = γ + log B_0 / 2 + O(5/c²)`, `B_0 = 9/16 + c²/4` (`tsum_tc_near`): the midpoint telescoping of `x/(x² + y²)`
  against `(log B_{j+1} − log B_j)/2`, the per-term error from the `log(1 ± u)` series (`et_core`) and a telescoping
  majorant (`tele_core`); `log B_0 / 2 = log(c/2) + [0, 9/(8c²)]` (`log_B0`), `log(c/2) = log n + log π − log L`.
* `Σ φ(β_j) = π/(8c) + [−5/4, 3/8]/c²` (`W_ge`, `W_le`, antitone sum–integral, `Φ = (β/(β²+c²) + arctan(β/c)/c)/2`), and
  `(4/L) π/(8c) = 1/(4n)` cancels it to leading order; `0 ≤ Σ e^{−β_j L} φ ≤ 1/(4c²)` (`W2_bounds`);
  `P_n ∈ [−(1 + 12/(5L))/c², 1/c²]` (`Pn_bounds`).

So `R_n = ã_n − log n + log L ∈ [−12/c², 16/c²]` for `n ≥ 2` (`R_bounds`; float: `R_n ≈ 3.25/c²`), `c_n² ≥ 82 n²`
(`cc_sq_ge`), and with `D² log n ≤ −1/(n+1)²`, `D log n ≥ 1/(n+1)`:

| Lean name | statement |
|---|---|
| `atil_split` | the exact split of `ã_n` above, `n ≥ 1` |
| `tsum_tc_near` | `|Σ_j t_j − γ − log B_0/2| ≤ 5/c²`, `c ≥ 12` |
| `W_ge`, `W_le`, `W2_bounds`, `Pn_bounds` | the brackets above |
| `R_bounds` | `−12/c_n² ≤ ã_n − log n + log log 2 ≤ 16/c_n²`, `n ≥ 2` |
| `atil0_D_tail` | `ã_j ≤ ã_{j+1}` for every `j ≥ 2` (α = 0) |
| `atil0_D2_tail` | `ã_j − 2ã_{j+1} + ã_{j+2} ≤ 0` for every `j ≥ 5` (α = 0) |
| **`r1Tail`** | **`R1Tail`, no hypothesis** |
| **`r1Shape_all`** | `R1Shape N aW bW α μ` for every `N`, `−1/10 ≤ α ≤ 0`, `μ < 1/50` |
| **`I_neg_ground_weil_R2only`** | Connes's x = 2 ground state, every `N ≥ 1`: `I(t) < 0` given `R2Shape` only |

Margin at the binding step `j = 5` of the concavity bound: `56 (j+1)² ≤ 82 j²` (holds from `j = 5`); at `j = 19`, where R1Tail
needs it, the bound uses 56 of the 74 available. Plant: `controls/windowr1tail_plant.sh` (12 wrong statements, 12 red).
No `sorry`, no new axiom.
-/

open Real Finset MeasureTheory Filter Topology

noncomputable section

namespace ConnesCvS.WindowR1Tail

open WindowSign WeilCvS WeilGround EveryNX2 OddRowTest OddRowsLow EntryClosed SineForm LemmaAX2 DiagLower WindowShape WindowR1

/-! ## 1. `Σ t_j` against `log`: the midpoint telescoping -/

/-- `B_j = (j + 3/4)² + y²`. -/
def Bt (y : ℝ) (j : ℕ) : ℝ := ((j : ℝ) + 3 / 4) ^ 2 + y ^ 2

/-- The midpoint error `e_j = g_c(j) − (log B_{j+1} − log B_j)/2` (`y = c/2`). -/
def et (c : ℝ) (j : ℕ) : ℝ := gc c j - (Real.log (Bt (c / 2) (j + 1)) - Real.log (Bt (c / 2) j)) / 2

lemma gc_eq (c : ℝ) (j : ℕ) :
    gc c j = ((j : ℝ) + 5 / 4) / (((j : ℝ) + 5 / 4) ^ 2 + (c / 2) ^ 2) := by
  unfold gc
  have h1 : (0 : ℝ) < (2 * (j : ℝ) + 5 / 2) ^ 2 + c ^ 2 := by positivity
  have h2 : (0 : ℝ) < ((j : ℝ) + 5 / 4) ^ 2 + (c / 2) ^ 2 := by positivity
  field_simp
  ring

lemma Bt_pos (y : ℝ) (j : ℕ) : 0 < Bt y j := by unfold Bt; positivity

/-- `|log(1+u) − log(1−u) − 2u| ≤ 2u³/(1−u)` for `0 ≤ u < 1`. -/
lemma log_ratio_near {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) :
    |Real.log (1 + u) - Real.log (1 - u) - 2 * u| ≤ 2 * (u ^ 3 / (1 - u)) := by
  have ha : |u| < 1 := by rw [abs_of_nonneg hu0]; exact hu1
  have hb : |-u| < 1 := by rw [abs_neg, abs_of_nonneg hu0]; exact hu1
  have h1 := Real.abs_log_sub_add_sum_range_le ha 2
  have h2 := Real.abs_log_sub_add_sum_range_le hb 2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h1 h2
  rw [abs_neg, abs_of_nonneg hu0, sub_neg_eq_add] at h2
  rw [abs_of_nonneg hu0] at h1
  norm_num at h1 h2
  rw [abs_le] at h1 h2 ⊢
  constructor <;> nlinarith [h1.1, h1.2, h2.1, h2.2]

/-- The midpoint error as an algebraic statement in `x, y`. -/
lemma et_core {x y : ℝ} (hx1 : 5 / 4 ≤ x) (hy1 : 1 ≤ y) :
    |x / (x ^ 2 + y ^ 2) - (Real.log ((x + 1 / 2) ^ 2 + y ^ 2) - Real.log ((x - 1 / 2) ^ 2 + y ^ 2)) / 2| ≤
      9 / 4 * (x / (x ^ 2 + y ^ 2) ^ 2) := by
  obtain ⟨D, hD⟩ : ∃ D, D = x ^ 2 + y ^ 2 := ⟨_, rfl⟩
  rw [← hD]
  have hx0 : 0 < x := by linarith
  have hDpos : 0 < D := by rw [hD]; positivity
  have hxD2 : x ^ 2 ≤ D := by rw [hD]; nlinarith
  have hxD : x ≤ D := by rw [hD]; nlinarith
  obtain ⟨s, hs⟩ : ∃ s, s = D + 1 / 4 := ⟨_, rfl⟩
  have hspos : 0 < s := by rw [hs]; linarith
  obtain ⟨u, hu⟩ : ∃ u, u = x / s := ⟨_, rfl⟩
  have hu0 : 0 ≤ u := by rw [hu]; positivity
  have hu2 : u ≤ 1 / 2 := by
    rw [hu, div_le_iff₀ hspos, hs, hD]; nlinarith [sq_nonneg (x - 1)]
  have hus : u * s = x := by rw [hu]; field_simp
  have hA : (x + 1 / 2) ^ 2 + y ^ 2 = s * (1 + u) := by
    have : s * (1 + u) = s + u * s := by ring
    rw [this, hus, hs, hD]; ring
  have hB : (x - 1 / 2) ^ 2 + y ^ 2 = s * (1 - u) := by
    have : s * (1 - u) = s - u * s := by ring
    rw [this, hus, hs, hD]; ring
  have hlog : Real.log ((x + 1 / 2) ^ 2 + y ^ 2) - Real.log ((x - 1 / 2) ^ 2 + y ^ 2) =
      Real.log (1 + u) - Real.log (1 - u) := by
    rw [hA, hB, Real.log_mul hspos.ne' (by linarith), Real.log_mul hspos.ne' (by linarith)]; ring
  have hnear := log_ratio_near hu0 (by linarith)
  have hDs : D ≤ s := by rw [hs]; linarith
  -- `x/D − u = x/(4Ds)`
  have hgu : x / D - u = x / (4 * D * s) := by
    rw [hu, div_sub_div _ _ hDpos.ne' hspos.ne']
    rw [div_eq_div_iff (by positivity) (by positivity), hs]; ring
  have hgu0 : 0 ≤ x / (4 * D * s) := by positivity
  have hgu1 : x / (4 * D * s) ≤ 1 / 4 * (x / D ^ 2) := by
    have : x / (4 * D * s) ≤ x / (4 * D ^ 2) :=
      div_le_div_of_nonneg_left hx0.le (by positivity) (by nlinarith)
    have e : 1 / 4 * (x / D ^ 2) = x / (4 * D ^ 2) := by ring
    linarith
  -- `u³/(1 − u) ≤ 2 x/D²`
  have hu3 : u ^ 3 / (1 - u) ≤ 2 * (x / D ^ 2) := by
    have hux : u ≤ x / D := by rw [hu]; exact div_le_div_of_nonneg_left hx0.le hDpos hDs
    have h1 : u ^ 3 / (1 - u) ≤ 2 * u ^ 3 := by
      rw [div_le_iff₀ (by linarith)]; nlinarith [pow_nonneg hu0 3]
    have h2 : u ^ 3 ≤ (x / D) ^ 3 := pow_le_pow_left₀ hu0 hux 3
    have h3 : (x / D) ^ 3 ≤ x / D ^ 2 := by
      rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
      have := mul_le_mul_of_nonneg_left hxD2 (show 0 ≤ x * D ^ 2 by positivity)
      nlinarith
    linarith
  rw [hlog]
  have e : x / D - (Real.log (1 + u) - Real.log (1 - u)) / 2 =
      (x / D - u) - (Real.log (1 + u) - Real.log (1 - u) - 2 * u) / 2 := by ring
  rw [e, hgu]
  rw [abs_le] at hnear ⊢
  constructor <;> nlinarith [hnear.1, hnear.2]

/-- **The midpoint error, one term**: `|e_j| ≤ (9/4) x/D²`, `x = j + 5/4`, `D = x² + y²`, for `y ≥ 1`. -/
lemma et_abs_le {c : ℝ} (hc : 2 ≤ c) (j : ℕ) :
    |et c j| ≤ 9 / 4 * (((j : ℝ) + 5 / 4) / (((j : ℝ) + 5 / 4) ^ 2 + (c / 2) ^ 2) ^ 2) := by
  have h := et_core (x := (j : ℝ) + 5 / 4) (y := c / 2) (by have := Nat.cast_nonneg (α := ℝ) j; linarith)
    (by linarith)
  have e1 : Bt (c / 2) (j + 1) = ((j : ℝ) + 5 / 4 + 1 / 2) ^ 2 + (c / 2) ^ 2 := by unfold Bt; push_cast; ring
  have e0 : Bt (c / 2) j = ((j : ℝ) + 5 / 4 - 1 / 2) ^ 2 + (c / 2) ^ 2 := by unfold Bt; ring
  unfold et
  rw [gc_eq, e1, e0]
  exact h

/-- **Telescoping majorant** in `x, D`. -/
lemma tele_core {x D : ℝ} (hx1 : 5 / 4 ≤ x) (hD36 : 36 ≤ D) (hxD : x ≤ D) :
    x / D ^ 2 ≤ 51 / 100 * (1 / (D + 1 / 4 - x) - 1 / (D + 1 / 4 + x)) := by
  have hx0 : 0 < x := by linarith
  have h1 : 0 < D + 1 / 4 - x := by linarith
  have h2 : 0 < D + 1 / 4 + x := by linarith
  have e : 1 / (D + 1 / 4 - x) - 1 / (D + 1 / 4 + x) = 2 * x / ((D + 1 / 4) ^ 2 - x ^ 2) := by
    rw [div_sub_div _ _ h1.ne' h2.ne']
    congr 1 <;> ring
  rw [e]
  have hq : 0 < (D + 1 / 4) ^ 2 - x ^ 2 := by nlinarith
  rw [show 51 / 100 * (2 * x / ((D + 1 / 4) ^ 2 - x ^ 2)) = 51 / 50 * x / ((D + 1 / 4) ^ 2 - x ^ 2) by ring,
    div_le_div_iff₀ (by positivity) hq]
  have h : (D + 1 / 4) ^ 2 - x ^ 2 ≤ 51 / 50 * D ^ 2 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left h hx0.le]

/-- **Telescoping majorant**: `x/D² ≤ (51/100)(1/B_j − 1/B_{j+1})` for `y ≥ 6`. -/
lemma xD_le_tele {c : ℝ} (hc : 12 ≤ c) (j : ℕ) :
    ((j : ℝ) + 5 / 4) / (((j : ℝ) + 5 / 4) ^ 2 + (c / 2) ^ 2) ^ 2 ≤
      51 / 100 * (1 / Bt (c / 2) j - 1 / Bt (c / 2) (j + 1)) := by
  have hx1 : (5 : ℝ) / 4 ≤ (j : ℝ) + 5 / 4 := by have := Nat.cast_nonneg (α := ℝ) j; linarith
  have h := tele_core (x := (j : ℝ) + 5 / 4) (D := ((j : ℝ) + 5 / 4) ^ 2 + (c / 2) ^ 2) hx1
    (by nlinarith) (by nlinarith)
  have e1 : Bt (c / 2) (j + 1) = ((j : ℝ) + 5 / 4) ^ 2 + (c / 2) ^ 2 + 1 / 4 + ((j : ℝ) + 5 / 4) := by
    unfold Bt; push_cast; ring
  have e0 : Bt (c / 2) j = ((j : ℝ) + 5 / 4) ^ 2 + (c / 2) ^ 2 + 1 / 4 - ((j : ℝ) + 5 / 4) := by unfold Bt; ring
  rw [e1, e0]
  exact h

/-- The partial sums of `e_j`: `|Σ_{j<J} e_j| ≤ 5/c²` for `c ≥ 12`. -/
lemma sum_et_abs {c : ℝ} (hc : 12 ≤ c) (J : ℕ) : |∑ j ∈ range J, et c j| ≤ 5 / c ^ 2 := by
  have hc0 : 0 < c := by linarith
  calc |∑ j ∈ range J, et c j| ≤ ∑ j ∈ range J, |et c j| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ range J, 9 / 4 * (51 / 100 * (1 / Bt (c / 2) j - 1 / Bt (c / 2) (j + 1))) :=
        sum_le_sum fun j _ => (et_abs_le (by linarith) j).trans
          (mul_le_mul_of_nonneg_left (xD_le_tele hc j) (by norm_num))
    _ = 9 / 4 * (51 / 100) * (1 / Bt (c / 2) 0 - 1 / Bt (c / 2) J) := by
        rw [← mul_sum, ← mul_sum, Finset.sum_range_sub' (fun j => 1 / Bt (c / 2) j)]; ring
    _ ≤ 9 / 4 * (51 / 100) * (1 / Bt (c / 2) 0) := by
        have := Bt_pos (c / 2) J
        have : 0 < 1 / Bt (c / 2) J := by positivity
        nlinarith
    _ ≤ 5 / c ^ 2 := by
        unfold Bt
        rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
        push_cast
        nlinarith [sq_nonneg c]

/-- `Σ_{j<J} t_j = H_J − Σ_{j<J} e_j − (log B_J − log B_0)/2`. -/
lemma sum_tc_tele (c : ℝ) (J : ℕ) :
    ∑ j ∈ range J, tc c j = (harmonic J : ℝ) - ∑ j ∈ range J, et c j -
      (Real.log (Bt (c / 2) J) - Real.log (Bt (c / 2) 0)) / 2 := by
  rw [sum_tc_eq]
  have h : ∑ j ∈ range J, gc c j = ∑ j ∈ range J, et c j +
      ∑ j ∈ range J, (Real.log (Bt (c / 2) (j + 1)) - Real.log (Bt (c / 2) j)) / 2 := by
    rw [← sum_add_distrib]; refine sum_congr rfl fun j _ => ?_; unfold et; ring
  rw [h, ← sum_div, Finset.sum_range_sub (fun j => Real.log (Bt (c / 2) j))]
  ring

/-- `log J ≤ log B_J / 2 ≤ log J + K/J` (`J ≥ 1`), `K = (3/2 + 9/16 + y²)/2`. -/
lemma log_BJ {y : ℝ} {J : ℕ} (hJ : 1 ≤ J) :
    Real.log J ≤ Real.log (Bt y J) / 2 ∧
      Real.log (Bt y J) / 2 ≤ Real.log J + (3 / 2 + 9 / 16 + y ^ 2) / 2 / J := by
  have hJ' : (1 : ℝ) ≤ J := by exact_mod_cast hJ
  have hJ0 : (0 : ℝ) < J := by linarith
  have hB := Bt_pos y J
  have hlogJ2 : Real.log ((J : ℝ) ^ 2) = 2 * Real.log J := by rw [Real.log_pow]; push_cast; ring
  constructor
  · have : (J : ℝ) ^ 2 ≤ Bt y J := by unfold Bt; nlinarith [sq_nonneg y]
    have := Real.log_le_log (by positivity) this
    linarith
  · have h := Real.log_le_sub_one_of_pos (show 0 < Bt y J / (J : ℝ) ^ 2 by positivity)
    rw [Real.log_div hB.ne' (by positivity), hlogJ2] at h
    have hx : Bt y J / (J : ℝ) ^ 2 - 1 ≤ (3 / 2 + 9 / 16 + y ^ 2) / J := by
      unfold Bt
      rw [div_sub_one (by positivity), div_le_div_iff₀ (by positivity) hJ0]
      nlinarith [mul_nonneg (sq_nonneg y) (by linarith : (0 : ℝ) ≤ (J : ℝ) - 1),
        mul_nonneg hJ0.le (by linarith : (0 : ℝ) ≤ (J : ℝ) - 1)]
    have e : (3 / 2 + 9 / 16 + y ^ 2) / 2 / (J : ℝ) = ((3 / 2 + 9 / 16 + y ^ 2) / J) / 2 := by ring
    rw [e]
    linarith

/-- **`Σ t_j` to `O(1/c²)`**: `|Σ_j t_j − γ − log B_0 / 2| ≤ 5/c²` for `c ≥ 12`. -/
theorem tsum_tc_near {c : ℝ} (hc : 12 ≤ c) :
    |∑' j, tc c j - (Real.eulerMascheroniConstant + Real.log (Bt (c / 2) 0) / 2)| ≤ 5 / c ^ 2 := by
  set γ := Real.eulerMascheroniConstant
  set B0 := Real.log (Bt (c / 2) 0)
  set K := (3 / 2 + 9 / 16 + (c / 2) ^ 2) / 2
  rw [abs_le]
  constructor
  · -- lower: every partial sum is below the tsum
    have hlim : Tendsto (fun J : ℕ => γ + B0 / 2 - 5 / c ^ 2 - K / (J : ℝ)) atTop (𝓝 (γ + B0 / 2 - 5 / c ^ 2)) := by
      simpa using (tendsto_const_div_atTop_nhds_zero_nat K).const_sub (γ + B0 / 2 - 5 / c ^ 2)
    have hA : γ + B0 / 2 - 5 / c ^ 2 ≤ ∑' j, tc c j := by
      refine le_of_tendsto hlim ?_
      filter_upwards [eventually_ge_atTop 1] with J hJ
      refine le_trans ?_ ((summable_tc c).sum_le_tsum (range J) fun j _ => tc_nonneg c j)
      rw [sum_tc_tele]
      have hH := harmonic_gt hJ
      have hL := (log_BJ (y := c / 2) hJ).2
      have hE := (abs_le.1 (sum_et_abs hc J)).2
      have hK : (3 / 2 + 9 / 16 + (c / 2) ^ 2) / 2 / (J : ℝ) = K / J := rfl
      linarith
    linarith
  · -- upper: the partial sums tend to the tsum
    have hT : Tendsto (fun J : ℕ => ∑ j ∈ range J, tc c j) atTop (𝓝 (∑' j, tc c j)) :=
      (summable_tc c).hasSum.tendsto_sum_nat
    have hU : Tendsto (fun J : ℕ => ((harmonic J : ℝ) - Real.log J) + 5 / c ^ 2 + B0 / 2) atTop
        (𝓝 (γ + 5 / c ^ 2 + B0 / 2)) :=
      (Real.tendsto_harmonic_sub_log.add_const _).add_const _
    have hle : ∑' j, tc c j ≤ γ + 5 / c ^ 2 + B0 / 2 := by
      refine le_of_tendsto_of_tendsto hT hU ?_
      filter_upwards [eventually_ge_atTop 1] with J hJ
      rw [sum_tc_tele]
      have hL := (log_BJ (y := c / 2) hJ).1
      have hE := (abs_le.1 (sum_et_abs hc J)).1
      linarith
    linarith

/-- `log(c/2) ≤ log B_0 / 2 ≤ log(c/2) + 9/(8c²)`. -/
lemma log_B0 {c : ℝ} (hc : 0 < c) :
    Real.log (c / 2) ≤ Real.log (Bt (c / 2) 0) / 2 ∧
      Real.log (Bt (c / 2) 0) / 2 ≤ Real.log (c / 2) + 9 / (8 * c ^ 2) := by
  have hB : Bt (c / 2) 0 = 9 / 16 + (c / 2) ^ 2 := by unfold Bt; norm_num
  have hlog2 : Real.log ((c / 2) ^ 2) = 2 * Real.log (c / 2) := by rw [Real.log_pow]; push_cast; ring
  rw [hB]
  constructor
  · have := Real.log_le_log (by positivity) (show (c / 2) ^ 2 ≤ 9 / 16 + (c / 2) ^ 2 by linarith)
    linarith
  · have h := Real.log_le_sub_one_of_pos (show 0 < (9 / 16 + (c / 2) ^ 2) / (c / 2) ^ 2 by positivity)
    rw [Real.log_div (by positivity) (by positivity), hlog2] at h
    have e : (9 / 16 + (c / 2) ^ 2) / (c / 2) ^ 2 - 1 = 9 / (4 * c ^ 2) := by first | (field_simp; ring) | field_simp
    rw [e] at h
    have e2 : 9 / (8 * c ^ 2) = 9 / (4 * c ^ 2) / 2 := by first | (field_simp; ring) | field_simp
    rw [e2]
    linarith

/-! ## 2. `W(c) = Σ_j c²/(β_j² + c²)²` against `π/(8c)` -/

/-- `φ(β) = c²/(β² + c²)²`. -/
def phiW (c β : ℝ) : ℝ := c ^ 2 / (β ^ 2 + c ^ 2) ^ 2

/-- `ψ(y) = φ(2y + 5/2)`, so `ψ(j) = φ(β_j)`. -/
def psiW (c y : ℝ) : ℝ := phiW c (2 * y + 5 / 2)

/-- An antiderivative of `φ`: `Φ(β) = (β/(β² + c²) + arctan(β/c)/c)/2`. -/
def PhiW (c β : ℝ) : ℝ := (β / (β ^ 2 + c ^ 2) + Real.arctan (β / c) / c) / 2

lemma hasDerivAt_PhiW {c : ℝ} (hc : 0 < c) (β : ℝ) : HasDerivAt (PhiW c) (phiW c β) β := by
  have hD : 0 < β ^ 2 + c ^ 2 := by positivity
  have hden : HasDerivAt (fun β : ℝ => β ^ 2 + c ^ 2) (2 * β) β := by
    simpa using (hasDerivAt_pow 2 β).add_const (c ^ 2)
  have h1 := (hasDerivAt_id β).div hden hD.ne'
  have h2 := (((hasDerivAt_id β).div_const c).arctan).div_const c
  have h := (h1.add h2).div_const 2
  have hf : PhiW c = fun β => (id β / (β ^ 2 + c ^ 2) + Real.arctan (id β / c) / c) / 2 := by
    funext b; simp [PhiW]
  rw [hf]
  convert h using 1
  unfold phiW
  simp only [id]
  field_simp
  ring

lemma hasDerivAt_psiW {c : ℝ} (hc : 0 < c) (y : ℝ) :
    HasDerivAt (fun y => PhiW c (2 * y + 5 / 2) / 2) (psiW c y) y := by
  have h0 : HasDerivAt (fun y : ℝ => 2 * y + 5 / 2) 2 y := by
    simpa using ((hasDerivAt_id y).const_mul 2).add_const (5 / 2)
  have h := ((hasDerivAt_PhiW hc (2 * y + 5 / 2)).comp y h0).div_const 2
  have e : phiW c (2 * y + 5 / 2) * 2 / 2 = psiW c y := by unfold psiW; ring
  rw [e] at h
  exact h

lemma psiW_nonneg (c y : ℝ) : 0 ≤ psiW c y := by unfold psiW phiW; positivity

lemma psiW_cont {c : ℝ} (hc : 0 < c) : Continuous (psiW c) := by
  unfold psiW phiW
  exact Continuous.div (by fun_prop) (by fun_prop) fun y => by positivity

theorem integral_psiW {c : ℝ} (hc : 0 < c) (M : ℝ) :
    ∫ y in (0 : ℝ)..M, psiW c y = (PhiW c (2 * M + 5 / 2) - PhiW c (5 / 2)) / 2 := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hasDerivAt_psiW hc y)
    ((psiW_cont hc).intervalIntegrable _ _)]
  simp only [mul_zero, zero_add]
  ring

lemma psiW_antitone {c : ℝ} (hc : 0 < c) : AntitoneOn (psiW c) (Set.Ici 0) := by
  intro a ha b hb hab
  simp only [Set.mem_Ici] at ha hb
  unfold psiW phiW
  apply div_le_div_of_nonneg_left (sq_nonneg c) (by positivity)
  apply pow_le_pow_left₀ (by positivity)
  have : (2 * a + 5 / 2) ^ 2 ≤ (2 * b + 5 / 2) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
  linarith

lemma psiW_antitoneOn_Icc {c : ℝ} (hc : 0 < c) (M : ℕ) : AntitoneOn (psiW c) (Set.Icc (0 : ℝ) (0 + M)) :=
  (psiW_antitone hc).mono fun x hx => by simp only [Set.mem_Icc, Set.mem_Ici] at hx ⊢; exact hx.1

lemma phiW_le_inv (c : ℝ) {β : ℝ} (hβ : 0 < β) : phiW c β ≤ 1 / (4 * β ^ 2) := by
  unfold phiW
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [sq_nonneg (β ^ 2 - c ^ 2)]

lemma phiW_le_inv_c {c : ℝ} (hc : 0 < c) (β : ℝ) : phiW c β ≤ 1 / c ^ 2 := by
  unfold phiW
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have : (c ^ 2) ^ 2 ≤ (β ^ 2 + c ^ 2) ^ 2 := pow_le_pow_left₀ (by positivity) (by nlinarith [sq_nonneg β]) 2
  nlinarith [sq_nonneg c]

lemma summable_psiW (c : ℝ) : Summable fun j : ℕ => psiW c j := by
  refine Summable.of_nonneg_of_le (fun j => psiW_nonneg c j) (fun j => ?_) (summable_inv_sq.mul_left (1 / 16))
  have hβ : (0 : ℝ) < 2 * (j : ℝ) + 5 / 2 := by positivity
  refine (phiW_le_inv c hβ).trans ?_
  have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

/-- **Lower side**: `π/(8c) − (5/4)/c² ≤ Σ_j φ(β_j)`. -/
theorem W_ge {c : ℝ} (hc : 0 < c) : π / (8 * c) - 5 / 4 / c ^ 2 ≤ ∑' j : ℕ, psiW c j := by
  have hs := summable_psiW c
  have hM : ∀ M : ℕ, (Real.arctan ((2 * M + 5 / 2) / c) / c / 2 - PhiW c (5 / 2)) / 2 ≤ ∑' j : ℕ, psiW c j := by
    intro M
    have h := (psiW_antitoneOn_Icc hc M).integral_le_sum
    simp only [zero_add] at h
    rw [integral_psiW hc] at h
    have hP : Real.arctan ((2 * M + 5 / 2) / c) / c / 2 ≤ PhiW c (2 * M + 5 / 2) := by
      unfold PhiW
      have : 0 ≤ (2 * (M : ℝ) + 5 / 2) / ((2 * M + 5 / 2) ^ 2 + c ^ 2) := by positivity
      linarith
    have h2 := h.trans (hs.sum_le_tsum _ fun j _ => psiW_nonneg c j)
    linarith
  have hlim : Tendsto (fun M : ℕ => (Real.arctan ((2 * M + 5 / 2) / c) / c / 2 - PhiW c (5 / 2)) / 2) atTop
      (𝓝 ((π / 2 / c / 2 - PhiW c (5 / 2)) / 2)) := by
    have harg : Tendsto (fun M : ℕ => (2 * (M : ℝ) + 5 / 2) / c) atTop atTop := by
      refine Tendsto.atTop_div_const hc ?_
      exact tendsto_atTop_add_const_right _ _ (tendsto_natCast_atTop_atTop.const_mul_atTop two_pos)
    have := (tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atTop).comp harg
    exact (((this.div_const c).div_const 2).sub_const _).div_const 2
  have hge := le_of_tendsto' hlim hM
  have hP0 : PhiW c (5 / 2) ≤ 5 / 2 / c ^ 2 := by
    unfold PhiW
    have h1 : (5 / 2 : ℝ) / ((5 / 2) ^ 2 + c ^ 2) ≤ 5 / 2 / c ^ 2 :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith)
    have h2 : Real.arctan (5 / 2 / c) / c ≤ 5 / 2 / c ^ 2 := by
      have := Real.arctan_le_self (show (0 : ℝ) ≤ 5 / 2 / c by positivity)
      calc Real.arctan (5 / 2 / c) / c ≤ 5 / 2 / c / c := div_le_div_of_nonneg_right this hc.le
        _ = 5 / 2 / c ^ 2 := by ring
    linarith
  have e1 : π / 2 / c / 2 / 2 = π / (8 * c) := by first | (field_simp; ring) | field_simp
  have e2 : (5 / 2 / c ^ 2) / 2 = 5 / 4 / c ^ 2 := by ring
  linarith

/-- **Upper side**: `Σ_j φ(β_j) ≤ π/(8c) + (3/8)/c²`. -/
theorem W_le {c : ℝ} (hc : 0 < c) : ∑' j : ℕ, psiW c j ≤ π / (8 * c) + 3 / 8 / c ^ 2 := by
  have hs := summable_psiW c
  set G := psiW c 0 - PhiW c (5 / 2) / 2 + π / (8 * c) with hG
  have hpart : ∀ M : ℕ, ∑ j ∈ range (M + 1), psiW c j ≤ G + 1 / (4 * (2 * (M : ℝ) + 5 / 2)) := by
    intro M
    rw [Finset.sum_range_succ']
    have h := (psiW_antitoneOn_Icc hc M).sum_le_integral
    simp only [zero_add] at h
    rw [integral_psiW hc] at h
    have hβ : (0 : ℝ) < 2 * (M : ℝ) + 5 / 2 := by positivity
    have hP : PhiW c (2 * M + 5 / 2) ≤ (1 / (2 * M + 5 / 2) + π / 2 / c) / 2 := by
      unfold PhiW
      have h1 : (2 * (M : ℝ) + 5 / 2) / ((2 * M + 5 / 2) ^ 2 + c ^ 2) ≤ 1 / (2 * M + 5 / 2) := by
        rw [div_le_div_iff₀ (by positivity) hβ]; nlinarith [sq_nonneg c]
      have h2 : Real.arctan ((2 * M + 5 / 2) / c) / c ≤ π / 2 / c :=
        div_le_div_of_nonneg_right (Real.arctan_lt_pi_div_two _).le hc.le
      linarith
    have e : π / 2 / c / 2 / 2 = π / (8 * c) := by first | (field_simp; ring) | field_simp
    have e2 : 1 / (2 * (M : ℝ) + 5 / 2) / 2 / 2 = 1 / (4 * (2 * (M : ℝ) + 5 / 2)) := by first | (field_simp; ring) | field_simp
    push_cast at h ⊢
    rw [hG]
    linarith
  have hT : Tendsto (fun M : ℕ => ∑ j ∈ range (M + 1), psiW c j) atTop (𝓝 (∑' j : ℕ, psiW c j)) :=
    hs.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  have hU : Tendsto (fun M : ℕ => G + 1 / (4 * (2 * (M : ℝ) + 5 / 2))) atTop (𝓝 (G + 0)) := by
    refine tendsto_const_nhds.add (tendsto_const_nhds.div_atTop ?_)
    refine Tendsto.const_mul_atTop (by norm_num) ?_
    exact tendsto_atTop_add_const_right _ _ (tendsto_natCast_atTop_atTop.const_mul_atTop two_pos)
  have hle := le_of_tendsto_of_tendsto' hT hU hpart
  rw [add_zero] at hle
  -- `ψ(0) − Φ(5/2)/2 ≤ (3/8)/c²`
  have hD : (0 : ℝ) < 25 / 4 + c ^ 2 := by positivity
  have h0 : psiW c 0 ≤ 1 / (25 / 4 + c ^ 2) := by
    unfold psiW phiW
    rw [div_le_div_iff₀ (by positivity) hD]; norm_num; nlinarith [sq_nonneg c]
  have hP : 5 / 8 / (25 / 4 + c ^ 2) ≤ PhiW c (5 / 2) / 2 := by
    unfold PhiW
    have := Real.arctan_nonneg.2 (show (0 : ℝ) ≤ 5 / 2 / c by positivity)
    have : 0 ≤ Real.arctan (5 / 2 / c) / c := by positivity
    have e : (5 / 2 : ℝ) ^ 2 + c ^ 2 = 25 / 4 + c ^ 2 := by norm_num
    rw [e]
    have e2 : 5 / 8 / (25 / 4 + c ^ 2) = (5 / 2) / (25 / 4 + c ^ 2) / 4 := by ring
    linarith
  have h38 : 3 / 8 / (25 / 4 + c ^ 2) ≤ 3 / 8 / c ^ 2 :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
  have e3 : 1 / (25 / 4 + c ^ 2) - 5 / 8 / (25 / 4 + c ^ 2) = 3 / 8 / (25 / 4 + c ^ 2) := by ring
  linarith

/-- `e^{−β_j log 2} = E_j / 4`. -/
lemma exp_beta (j : ℕ) : Real.exp (-((2 * (j : ℝ) + 5 / 2) * Real.log 2)) = Ej j / 4 := by
  unfold Ej
  have h4 : Real.exp (2 * Real.log 2) = 4 := by
    rw [show 2 * Real.log 2 = Real.log 4 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num, Real.exp_log (by norm_num)]
  rw [show -((2 * (j : ℝ) + 5 / 2) * Real.log 2) = -((2 * (j : ℝ) + 1 / 2) * Real.log 2) + -(2 * Real.log 2) by ring,
    Real.exp_add]
  have h4' : Real.exp (-(2 * Real.log 2)) = 1 / 4 := by rw [Real.exp_neg, h4]; norm_num
  rw [h4']
  ring

lemma W2_term_nonneg (c : ℝ) (j : ℕ) : 0 ≤ Real.exp (-((2 * (j : ℝ) + 5 / 2) * Real.log 2)) * psiW c j :=
  mul_nonneg (Real.exp_pos _).le (psiW_nonneg c j)

lemma W2_term_le {c : ℝ} (hc : 0 < c) (j : ℕ) :
    Real.exp (-((2 * (j : ℝ) + 5 / 2) * Real.log 2)) * psiW c j ≤ 1 / (4 * c ^ 2) * Ej j := by
  rw [exp_beta]
  have := phiW_le_inv_c hc (2 * (j : ℝ) + 5 / 2)
  have hE := Ej_nonneg j
  unfold psiW
  calc Ej j / 4 * phiW c (2 * (j : ℝ) + 5 / 2) ≤ Ej j / 4 * (1 / c ^ 2) :=
        mul_le_mul_of_nonneg_left this (by positivity)
    _ = 1 / (4 * c ^ 2) * Ej j := by field_simp

lemma summable_W2 {c : ℝ} (hc : 0 < c) :
    Summable fun j : ℕ => Real.exp (-((2 * (j : ℝ) + 5 / 2) * Real.log 2)) * psiW c j :=
  Summable.of_nonneg_of_le (W2_term_nonneg c) (W2_term_le hc) (summable_Ej.mul_left _)

/-- `0 ≤ Σ_j e^{−β_j log 2} φ(β_j) ≤ 1/(4c²)`. -/
theorem W2_bounds {c : ℝ} (hc : 0 < c) :
    0 ≤ ∑' j : ℕ, Real.exp (-((2 * (j : ℝ) + 5 / 2) * Real.log 2)) * psiW c j ∧
      ∑' j : ℕ, Real.exp (-((2 * (j : ℝ) + 5 / 2) * Real.log 2)) * psiW c j ≤ 1 / (4 * c ^ 2) := by
  refine ⟨tsum_nonneg (W2_term_nonneg c), ?_⟩
  calc _ ≤ ∑' j : ℕ, 1 / (4 * c ^ 2) * Ej j :=
        (summable_W2 hc).tsum_le_tsum (W2_term_le hc) (summable_Ej.mul_left _)
    _ = 1 / (4 * c ^ 2) * ∑' j, Ej j := tsum_mul_left
    _ ≤ 1 / (4 * c ^ 2) * 1 := mul_le_mul_of_nonneg_left tsum_Ej_le (by positivity)
    _ = 1 / (4 * c ^ 2) := mul_one _

/-! ## 3. `ã_n` split into `log n − log log 2` plus four small pieces -/

/-- The finite part: pole, `Ik(1/2)`, `b`-pole and `S_{1/2}` terms. -/
def Pn (n : ℕ) : ℝ :=
  2 / Real.log 2 * poleR (Real.log 2) n n - 2 / Real.log 2 * Ik (Real.log 2) n n (1 / 2) -
    2 * bPole n / n - 2 * SS (1 / 2) n / (π * n)

/-- One `j`: `r_j − (2/(πn)) S_{β_j} = −(4/log 2)(1 − e^{−β_j log 2}) φ(β_j)`. -/
lemma rc_sub_SS {n : ℕ} (hn : 1 ≤ n) (j : ℕ) :
    rc (cc (Real.log 2) n) j = 2 / (π * n) * SS (2 * j + 5 / 2) n +
      -(4 / Real.log 2) * (psiW (cc (Real.log 2) n) j -
        Real.exp (-((2 * (j : ℝ) + 5 / 2) * Real.log 2)) * psiW (cc (Real.log 2) n) j) := by
  have hL := log2_pos
  have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hc := cc_pos hn
  unfold rc SS Sf psiW phiW
  set E := Real.exp (-((2 * (j : ℝ) + 5 / 2) * Real.log 2))
  have hπn : 2 / (π * n) = 4 / (Real.log 2 * cc (Real.log 2) n) := by
    rw [cc_eq]; first | (field_simp; ring) | field_simp
  rw [hπn]
  set c := cc (Real.log 2) n
  have hD : 0 < (2 * (j : ℝ) + 5 / 2) ^ 2 + c ^ 2 := by positivity
  field_simp
  ring

theorem atil_split {n : ℕ} (hn : 1 ≤ n) :
    atil aW bW 0 n = -Real.eulerMascheroniConstant - Real.log π + ∑' j, tc (cc (Real.log 2) n) j
      - 4 / Real.log 2 * (∑' j : ℕ, psiW (cc (Real.log 2) n) j -
          ∑' j : ℕ, Real.exp (-((2 * (j : ℝ) + 5 / 2) * Real.log 2)) * psiW (cc (Real.log 2) n) j)
      + Pn n + 1 / (4 * n) := by
  have hc := cc_pos hn
  set c := cc (Real.log 2) n with hcdef
  have hrc : ∑' j, rc c j = 2 / (π * n) * ∑' j : ℕ, SS (2 * j + 5 / 2) n +
      -(4 / Real.log 2) * (∑' j : ℕ, psiW c j -
          ∑' j : ℕ, Real.exp (-((2 * (j : ℝ) + 5 / 2) * Real.log 2)) * psiW c j) := by
    rw [tsum_congr (rc_sub_SS hn), ((summable_SS n).mul_left _).tsum_add
      (((summable_psiW c).sub (summable_W2 hc)).mul_left _), tsum_mul_left, tsum_mul_left,
      (summable_psiW c).tsum_sub (summable_W2 hc)]
  have hts : ∑' j, (tc c j + rc c j) = ∑' j, tc c j + ∑' j, rc c j :=
    (summable_tc c).tsum_add (summable_rc c)
  unfold atil
  rw [bW_nat, aW_eq hn, ← hcdef, hts, hrc]
  unfold bPos Pn
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hπ := Real.pi_pos.ne'
  field_simp
  ring

/-! ## 4. The finite part `Pn` and the size of `R_n` -/

lemma q_bounds : 0 ≤ 1 - Real.exp (-(1 / 2 * Real.log 2)) ∧ 1 - Real.exp (-(1 / 2 * Real.log 2)) ≤ 7 / 20 := by
  have hL := log2_pos
  have hL7 := log2_lt
  constructor
  · have := Real.exp_le_one_iff.2 (show -(1 / 2 * Real.log 2) ≤ 0 by linarith); linarith
  · have := Real.add_one_le_exp (-(1 / 2 * Real.log 2)); linarith

/-- The algebra of `Pn`, in `ι = 1/log 2`, `s = sinh²`, `q`, `e = 1/(c² + 1/4)`, `C = 1/c²`. -/
lemma P_alg {ι s q e C : ℝ} (hι0 : 0 < ι) (hι1 : ι ≤ 100 / 69) (hs0 : 0 ≤ s) (hs1 : s ≤ 1 / 16)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 7 / 20) (he0 : 0 < e) (he1 : e ≤ 1) (hec : e ≤ C) :
    -(1 + 12 / 5 * ι) * C ≤ 4 * ι * s * e ^ 2 - e + ι * q * e ^ 2 - 16 * ι * s * e - 4 * ι * q * e ∧
      4 * ι * s * e ^ 2 - e + ι * q * e ^ 2 - 16 * ι * s * e - 4 * ι * q * e ≤ C := by
  have hιe : 0 ≤ ι * e := by positivity
  have hee : e ^ 2 ≤ e := by nlinarith
  have t1 : 0 ≤ 4 * ι * s * e ^ 2 := by positivity
  have t2 : 0 ≤ ι * q * e ^ 2 := by have := mul_nonneg hq0 (sq_nonneg e); nlinarith
  have t3 : s * (ι * e) ≤ 1 / 16 * (ι * e) := mul_le_mul_of_nonneg_right hs1 hιe
  have t4 : q * (ι * e) ≤ 7 / 20 * (ι * e) := mul_le_mul_of_nonneg_right hq1 hιe
  have t3' : 0 ≤ s * (ι * e) := mul_nonneg hs0 hιe
  have t4' : 0 ≤ q * (ι * e) := mul_nonneg hq0 hιe
  have hιe2 : 0 ≤ ι * e ^ 2 := by positivity
  have t5 : s * (ι * e ^ 2) ≤ 1 / 16 * (ι * e ^ 2) := mul_le_mul_of_nonneg_right hs1 hιe2
  have t6 : q * (ι * e ^ 2) ≤ 7 / 20 * (ι * e ^ 2) := mul_le_mul_of_nonneg_right hq1 hιe2
  have t7 : ι * e ^ 2 ≤ ι * e := mul_le_mul_of_nonneg_left hee hι0.le
  have t8 : ι * e ≤ 100 / 69 * e := mul_le_mul_of_nonneg_right hι1 he0.le
  have hc1 : (1 + 12 / 5 * ι) * e ≤ (1 + 12 / 5 * ι) * C := mul_le_mul_of_nonneg_left hec (by positivity)
  constructor
  · nlinarith
  · nlinarith

theorem Pn_bounds {n : ℕ} (hn : 1 ≤ n) :
    -(1 + 12 / 5 * (1 / Real.log 2)) * (1 / cc (Real.log 2) n ^ 2) ≤ Pn n ∧
      Pn n ≤ 1 / cc (Real.log 2) n ^ 2 := by
  have hL := log2_pos
  have hL6 : (69 / 100 : ℝ) < Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have hc := cc_pos hn
  have hc1 : 1 ≤ cc (Real.log 2) n := by
    rw [cc_eq]
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have : 1 ≤ 2 * π / Real.log 2 := by
      rw [le_div_iff₀ hL]; have := log2_lt; nlinarith [Real.pi_gt_three]
    nlinarith
  have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  obtain ⟨hq0, hq1⟩ := q_bounds
  have hs0 := sq_nonneg (Real.sinh (Real.log 2 / 4))
  have hs1 := sinh_sq_le
  obtain ⟨q, hq⟩ : ∃ q, q = 1 - Real.exp (-(1 / 2 * Real.log 2)) := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s, s = Real.sinh (Real.log 2 / 4) ^ 2 := ⟨_, rfl⟩
  obtain ⟨c, hcdef⟩ : ∃ c, c = cc (Real.log 2) n := ⟨_, rfl⟩
  rw [← hq] at hq0 hq1
  rw [← hs] at hs0 hs1
  rw [← hcdef] at hc hc1 ⊢
  have hDpos : 0 < c ^ 2 + 1 / 4 := by positivity
  have hpole : 2 / Real.log 2 * poleR (Real.log 2) n n = 4 / Real.log 2 * s * (1 / (c ^ 2 + 1 / 4)) ^ 2 := by
    unfold poleR; rw [sigma_diag, ← hcdef, hs]; field_simp; ring
  have hIk : 2 / Real.log 2 * Ik (Real.log 2) n n (1 / 2) =
      1 / (c ^ 2 + 1 / 4) - 1 / Real.log 2 * q * (1 / (c ^ 2 + 1 / 4)) ^ 2 := by
    rw [Ik_diag hn (by norm_num : (0 : ℝ) < 1 / 2), ← hcdef, hq]
    field_simp; ring
  have hbP : 2 * bPole n / n = 16 / Real.log 2 * s / (c ^ 2 + 1 / 4) := by
    unfold bPole; rw [← hcdef, hs]; field_simp; ring
  have hSS : 2 * SS (1 / 2) n / (π * n) = 4 / Real.log 2 * q / (c ^ 2 + 1 / 4) := by
    unfold SS Sf; rw [← hcdef, hq]
    have hπn : π * n = Real.log 2 * c / 2 := by rw [hcdef, cc_eq]; field_simp
    rw [hπn]; field_simp; ring
  have hP : Pn n = 4 * (1 / Real.log 2) * s * (1 / (c ^ 2 + 1 / 4)) ^ 2 - 1 / (c ^ 2 + 1 / 4) +
      (1 / Real.log 2) * q * (1 / (c ^ 2 + 1 / 4)) ^ 2 - 16 * (1 / Real.log 2) * s * (1 / (c ^ 2 + 1 / 4)) -
      4 * (1 / Real.log 2) * q * (1 / (c ^ 2 + 1 / 4)) := by
    unfold Pn; rw [hpole, hIk, hbP, hSS]; ring
  rw [hP]
  have hι1 : 1 / Real.log 2 ≤ 100 / 69 := by rw [div_le_div_iff₀ hL (by norm_num)]; linarith
  have he1 : 1 / (c ^ 2 + 1 / 4) ≤ 1 := by rw [div_le_one hDpos]; nlinarith
  have hec : 1 / (c ^ 2 + 1 / 4) ≤ 1 / c ^ 2 := one_div_le_one_div_of_le (by positivity) (by linarith)
  exact P_alg (by positivity) hι1 hs0 hs1 hq0 hq1 (by positivity) he1 hec

/-- The algebra of `R_n`. -/
lemma R_alg {T γ B lc ι pc W W2 P A : ℝ} (hA : 0 < A) (hι0 : 0 < ι) (hι1 : ι ≤ 400 / 69)
    (hT1 : -(5 * A) ≤ T - (γ + B / 2)) (hT2 : T - (γ + B / 2) ≤ 5 * A)
    (hB1 : lc ≤ B / 2) (hB2 : B / 2 ≤ lc + 9 / 8 * A)
    (hW1 : pc - 5 / 4 * A ≤ W) (hW2 : W ≤ pc + 3 / 8 * A) (hV1 : 0 ≤ W2) (hV2 : W2 ≤ 1 / 4 * A)
    (hP1 : -(1 + 3 / 5 * ι) * A ≤ P) (hP2 : P ≤ A) :
    -(12 * A) ≤ T - γ - lc + ι * (pc - (W - W2)) + P ∧ T - γ - lc + ι * (pc - (W - W2)) + P ≤ 16 * A := by
  have w1 : ι * (-(3 / 8 * A)) ≤ ι * (pc - (W - W2)) := mul_le_mul_of_nonneg_left (by linarith) hι0.le
  have w2 : ι * (pc - (W - W2)) ≤ ι * (3 / 2 * A) := mul_le_mul_of_nonneg_left (by linarith) hι0.le
  have k : ι * A ≤ 400 / 69 * A := mul_le_mul_of_nonneg_right hι1 hA.le
  constructor <;> nlinarith

/-- **`R_n = ã_n − log n + log log 2` is `O(1/c_n²)`**: `−12/c² ≤ R_n ≤ 16/c²` for `n ≥ 2`. -/
theorem R_bounds {n : ℕ} (hn : 2 ≤ n) :
    -(12 * (1 / cc (Real.log 2) n ^ 2)) ≤ atil aW bW 0 n - Real.log n + Real.log (Real.log 2) ∧
      atil aW bW 0 n - Real.log n + Real.log (Real.log 2) ≤ 16 * (1 / cc (Real.log 2) n ^ 2) := by
  have hn1 : 1 ≤ n := by omega
  have hL := log2_pos
  have hL6 : (69 / 100 : ℝ) < Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have hc := cc_pos hn1
  have hc12 : 12 ≤ cc (Real.log 2) n := by
    rw [cc_eq]
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have : 6 ≤ 2 * π / Real.log 2 := by
      rw [le_div_iff₀ hL]; have := Real.pi_gt_three; have := log2_lt; nlinarith
    nlinarith
  have hsplit := atil_split hn1
  have hT := abs_le.1 (tsum_tc_near hc12)
  have hB := log_B0 hc
  have hWl := W_ge hc
  have hWu := W_le hc
  have hW2 := W2_bounds hc
  have hP := Pn_bounds hn1
  have hlogc : Real.log (cc (Real.log 2) n / 2) = Real.log n + Real.log π - Real.log (Real.log 2) := by
    rw [Real.log_div hc.ne' (by norm_num), log_cc hn1]; ring
  have hquart : 1 / (4 * (n : ℝ)) = 4 / Real.log 2 * (π / (8 * cc (Real.log 2) n)) := by
    rw [cc_eq]; field_simp; ring
  have hι1 : 4 / Real.log 2 ≤ 400 / 69 := by rw [div_le_div_iff₀ hL (by norm_num)]; linarith
  have hι2 : 12 / 5 * (1 / Real.log 2) = 3 / 5 * (4 / Real.log 2) := by ring
  rw [hι2] at hP
  have r1 : 5 / cc (Real.log 2) n ^ 2 = 5 * (1 / cc (Real.log 2) n ^ 2) := by ring
  have r2 : 9 / (8 * cc (Real.log 2) n ^ 2) = 9 / 8 * (1 / cc (Real.log 2) n ^ 2) := by ring
  have r3 : 5 / 4 / cc (Real.log 2) n ^ 2 = 5 / 4 * (1 / cc (Real.log 2) n ^ 2) := by ring
  have r4 : 3 / 8 / cc (Real.log 2) n ^ 2 = 3 / 8 * (1 / cc (Real.log 2) n ^ 2) := by ring
  have r5 : 1 / (4 * cc (Real.log 2) n ^ 2) = 1 / 4 * (1 / cc (Real.log 2) n ^ 2) := by ring
  rw [r1] at hT; rw [r2] at hB; rw [r3] at hWl; rw [r4] at hWu; rw [r5] at hW2
  have key := R_alg (T := ∑' j, tc (cc (Real.log 2) n) j) (γ := Real.eulerMascheroniConstant)
    (B := Real.log (Bt (cc (Real.log 2) n / 2) 0)) (lc := Real.log (cc (Real.log 2) n / 2))
    (ι := 4 / Real.log 2) (pc := π / (8 * cc (Real.log 2) n)) (P := Pn n)
    (by positivity) (by positivity) hι1 (by linarith [hT.1]) hT.2 hB.1 hB.2 hWl hWu hW2.1 hW2.2 hP.1 hP.2
  rw [hsplit, hquart]
  rw [hlogc] at key
  constructor <;> linarith [key.1, key.2]

/-! ## 5. The R1 tail -/

lemma cc_sq_ge (n : ℕ) : 82 * (n : ℝ) ^ 2 ≤ cc (Real.log 2) n ^ 2 := by
  rw [cc_eq]
  have hL := log2_pos
  have hLu := Real.log_two_lt_d9
  have hπ := Real.pi_gt_d2
  have hk : 906 / 100 ≤ 2 * π / Real.log 2 := by rw [le_div_iff₀ hL]; norm_num at hLu hπ ⊢; nlinarith
  have hk2 : 82 ≤ (2 * π / Real.log 2) ^ 2 := by nlinarith
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right hk2 (sq_nonneg _)

lemma A_le {m : ℕ} (hm : 1 ≤ m) : 1 / cc (Real.log 2) m ^ 2 ≤ 1 / (82 * (m : ℝ) ^ 2) := by
  have : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  exact one_div_le_one_div_of_le (by positivity) (cc_sq_ge m)

lemma R_lo {m : ℕ} (hm : 2 ≤ m) :
    Real.log m - Real.log (Real.log 2) - 12 * (1 / (82 * (m : ℝ) ^ 2)) ≤ atil aW bW 0 m := by
  have h := (R_bounds hm).1
  have hA := A_le (show 1 ≤ m by omega)
  linarith

lemma R_hi {m : ℕ} (hm : 2 ≤ m) :
    atil aW bW 0 m ≤ Real.log m - Real.log (Real.log 2) + 16 * (1 / (82 * (m : ℝ) ^ 2)) := by
  have h := (R_bounds hm).2
  have hA := A_le (show 1 ≤ m by omega)
  linarith

/-- **`ã` nondecreasing from `j = 2` on** (`α = 0`). -/
theorem atil0_D_tail {j : ℕ} (hj : 2 ≤ j) : atil aW bW 0 j ≤ atil aW bW 0 (j + 1) := by
  have h0 := R_hi hj
  have h1 := R_lo (m := j + 1) (by omega)
  push_cast at h1
  have hx2 : (2 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
  have hlog : 1 / ((j : ℝ) + 1) ≤ Real.log ((j : ℝ) + 1) - Real.log j := by
    have h := Real.log_le_sub_one_of_pos (show 0 < (j : ℝ) / ((j : ℝ) + 1) by positivity)
    rw [Real.log_div (by positivity) (by positivity)] at h
    have e : (j : ℝ) / ((j : ℝ) + 1) - 1 = -(1 / ((j : ℝ) + 1)) := by
      rw [div_sub_one (by positivity), show (j : ℝ) - ((j : ℝ) + 1) = -1 by ring, neg_div]
    linarith
  have a1 : 1 / (82 * ((j : ℝ) + 1) ^ 2) ≤ 1 / (82 * (j : ℝ) ^ 2) :=
    one_div_le_one_div_of_le (by positivity) (by nlinarith)
  have a2 : 28 * (1 / (82 * (j : ℝ) ^ 2)) ≤ 1 / ((j : ℝ) + 1) := by
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  linarith

/-- **`ã` concave from `j = 5` on** (`α = 0`). -/
theorem atil0_D2_tail {j : ℕ} (hj : 5 ≤ j) :
    atil aW bW 0 j - 2 * atil aW bW 0 (j + 1) + atil aW bW 0 (j + 2) ≤ 0 := by
  have h0 := R_hi (m := j) (by omega)
  have h1 := R_lo (m := j + 1) (by omega)
  have h2 := R_hi (m := j + 2) (by omega)
  push_cast at h1 h2
  have hx5 : (5 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
  have hlog : Real.log j - 2 * Real.log ((j : ℝ) + 1) + Real.log ((j : ℝ) + 2) ≤ -(1 / ((j : ℝ) + 1) ^ 2) := by
    have h := Real.log_le_sub_one_of_pos (show 0 < (j : ℝ) * ((j : ℝ) + 2) / ((j : ℝ) + 1) ^ 2 by positivity)
    rw [Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow] at h
    have e : (j : ℝ) * ((j : ℝ) + 2) / ((j : ℝ) + 1) ^ 2 - 1 = -(1 / ((j : ℝ) + 1) ^ 2) := by
      rw [div_sub_one (by positivity), show (j : ℝ) * ((j : ℝ) + 2) - ((j : ℝ) + 1) ^ 2 = -1 by ring, neg_div]
    push_cast at h
    linarith
  have a1 : 1 / (82 * ((j : ℝ) + 1) ^ 2) ≤ 1 / (82 * (j : ℝ) ^ 2) :=
    one_div_le_one_div_of_le (by positivity) (by nlinarith)
  have a2 : 1 / (82 * ((j : ℝ) + 2) ^ 2) ≤ 1 / (82 * (j : ℝ) ^ 2) :=
    one_div_le_one_div_of_le (by positivity) (by nlinarith)
  have a3 : 56 * (1 / (82 * (j : ℝ) ^ 2)) ≤ 1 / ((j : ℝ) + 1) ^ 2 := by
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  linarith

/-- **The R1 tail, discharged** (no hypothesis). -/
theorem r1Tail : R1Tail :=
  ⟨fun j hj => atil0_D_tail (by omega), fun j hj => atil0_D2_tail (by omega)⟩

/-- **R1 for every `N`**, `−1/10 ≤ α ≤ 0`, `μ < 1/50`, no hypothesis. -/
theorem r1Shape_all {N : ℕ} {α μ : ℝ} (hα0 : -1 / 10 ≤ α) (hα1 : α ≤ 0) (hμ : μ < 1 / 50) :
    R1Shape N aW bW α μ :=
  r1Shape_of_tail r1Tail hα0 hα1 hμ

/-- **Connes's x = 2 ground state, every `N ≥ 1`: `I(t) < 0` given R2 only** (H3 and R1 gone). -/
theorem I_neg_ground_weil_R2only {N : ℕ} (hN : 1 ≤ N) :
    ∃ (ξ : ℤ → ℝ) (μ : ℝ), (∀ i : ℤ, ξ (-i) = ξ i) ∧ WeilCvS.WeilEig N ξ μ ∧ (∃ i ∈ idx N, ξ i ≠ 0) ∧ 0 ≤ ξ 0 ∧
      (∀ j, μ ≤ (SW_herm N).eigenvalues j) ∧
      ∀ {t α : ℝ}, 0 < t → -1 / 10 ≤ α → α ≤ 0 → R2Shape N aW bW α μ ξ →
        Real.sin (t * (Real.log 2 / 2)) ≠ 0 →
        ∫ y in (-(Real.log 2 / 2))..(Real.log 2 / 2),
          SineForm.cosPoly (Real.log 2) N (endA ξ) y * Real.cos (t * y) = 0 →
        Isum (Real.log 2) t N ξ < 0 := by
  obtain ⟨ξ, μ, hev, hW, hne, h0, hmin, hI⟩ := I_neg_ground_weil_R2 hN
  exact ⟨ξ, μ, hev, hW, hne, h0, hmin, fun ht hα0 hα1 R2 => hI ht hα0 hα1 (Or.inr r1Tail) R2⟩

end ConnesCvS.WindowR1Tail
