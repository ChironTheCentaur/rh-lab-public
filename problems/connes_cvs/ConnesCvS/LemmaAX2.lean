import ConnesCvS.WeilCvS
import ConnesCvS.WeilGround

/-!
# Lean rung K-L6b: Lemma A for Connes's x = 2 matrix, every `n`

`WeilCvS.bPos k` is the CCM entry `b_k` of Connes's x = 2 Weil form in closed form (`L = log 2`, `c = c_k = 2πk/L`):

`b_k = 8 sinh²(L/4) k/(L(c² + 1/4)) + (S_{1/2}(c) + Σ_{j ≥ 0} S_{2j+5/2}(c))/π`,  `S_b(c) = c(1 − 2^{−b})/(b² + c²)`.

Write `β_j = 2j + 1/2` (`j ≥ 0`, so `β_0 = 1/2`, `β_{j+1} = 2j + 5/2`), `f_c(y) = c/((2y + 1/2)² + c²)` and
`E_j = 2^{−β_j}`. Then `S_{1/2} + Σ S_{2j+5/2} = Σ_j f_c(j) − Σ_j f_c(j) E_j` (`sum_S_eq`), and

* `f_c` is antitone on `[0, ∞)` and `∫_0^M f_c = (arctan((2M + 1/2)/c) − arctan(1/(2c)))/2`;
* sum-integral comparison (`AntitoneOn.integral_le_sum`, `AntitoneOn.sum_le_integral`):
  `π/4 − 1/(4c) ≤ Σ_j f_c(j) ≤ 1/c + π/4` (`tsum_f_ge`, `tsum_f_le`);
* `0 ≤ Σ_j f_c(j) E_j ≤ (1/c) Σ_j E_j = (1/c)(4/3) 2^{−1/2} ≤ 1/c` (`tsum_fE_le`);
* pole: `0 ≤ 8 sinh²(L/4) k/(L(c² + 1/4)) ≤ 2 sinh²(L/4) L/(π² k)`, `sinh²(L/4) ≤ 1/16`.

Hence, with `k/(πc) = L/(2π²)`:
`k (b_k − 1/4) ≤ L/(2π²) + 2 sinh²(L/4) L/π² ≤ 1/20` and `k (1/4 − b_k) ≤ (5/4) L/(2π²) ≤ 1/20`.

| Lean name | statement |
|---|---|
| **`bPos_near_quarter`** | every `k ≥ 1`: `|bPos k − 1/4| ≤ (1/20)/k` |
| **`lemmaA_x2`** | `LemmaA (1/20) bW`: Lemma A of EVERYN_REPORT.md for Connes's x = 2 matrix, no hypothesis |
| `H1_x2`, `H2_x2` | H1 (`b_{j+1}/(j+1) < b_j/j`) and H2 (`b_j > 0`) for `bW`, every `j ≥ 1` |
| **`I_neg_everyN_weil_noA`** | `WeilCvS.I_neg_everyN_weil` without the `LemmaA` hypothesis |
| **`I_neg_ground_weil_noA`** | `WeilGround.I_neg_ground_weil` without it: Connes's x = 2 ground state, every `N ≥ 1`, `I(t) < 0` given only `OddPD N aW bW μ`, W2, W3 (named Props) |

Gate (float, not a certificate; kl6_gates/gate_lemmaA_route2.py): route constants `0.0394` (upper side) and `0.0439`
(lower side), sampled sup of `k|b_k − 1/4|` about `0.0201`; Lemma A needs `C_b < 1/10`. No `sorry`, no new axiom.
-/

open Real Finset MeasureTheory Filter Topology

noncomputable section

namespace ConnesCvS.LemmaAX2

open WeilCvS EntryClosed EveryNX2 SineForm

/-! ## The summand `f_c` and the weights `E_j` -/

/-- `f_c(y) = c/((2y + 1/2)² + c²)`. -/
def fc (c y : ℝ) : ℝ := c / ((2 * y + 1 / 2) ^ 2 + c ^ 2)

/-- `E_j = 2^{−(2j + 1/2)} = exp(−(2j + 1/2) log 2)`. -/
def Ej (j : ℕ) : ℝ := Real.exp (-((2 * (j : ℝ) + 1 / 2) * Real.log 2))

lemma fc_nonneg {c : ℝ} (hc : 0 ≤ c) (y : ℝ) : 0 ≤ fc c y := by unfold fc; positivity

lemma fc_le_inv {c : ℝ} (hc : 0 < c) (y : ℝ) : fc c y ≤ 1 / c := by
  unfold fc
  rw [div_le_div_iff₀ (by positivity) hc]
  nlinarith [sq_nonneg (2 * y + 1 / 2)]

lemma fc_zero_le {c : ℝ} (hc : 0 < c) : fc c 0 ≤ 1 / c := fc_le_inv hc 0

lemma fc_antitone {c : ℝ} (hc : 0 ≤ c) : AntitoneOn (fc c) (Set.Ici 0) := by
  intro x hx y hy hxy
  simp only [Set.mem_Ici] at hx hy
  unfold fc
  apply div_le_div_of_nonneg_left hc (by positivity)
  nlinarith

lemma fc_continuous {c : ℝ} (hc : 0 < c) : Continuous (fc c) := by
  unfold fc
  refine continuous_const.div (by fun_prop) fun y => by positivity

lemma Ej_nonneg (j : ℕ) : 0 ≤ Ej j := (Real.exp_pos _).le

lemma Ej_eq (j : ℕ) : Ej j = Real.exp (-(Real.log 2 / 2)) * (1 / 4) ^ j := by
  unfold Ej
  have h4 : (1 / 4 : ℝ) = Real.exp (-(2 * Real.log 2)) := by
    rw [Real.exp_neg, show 2 * Real.log 2 = Real.log 4 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num, Real.exp_log (by norm_num)]
    norm_num
  rw [h4, ← Real.exp_nat_mul, ← Real.exp_add]
  congr 1
  ring

/-- `exp(−L/2) ≤ 3/4` (it is `1/√2`). -/
lemma exp_neg_half_le : Real.exp (-(Real.log 2 / 2)) ≤ 3 / 4 := by
  have hsq : Real.exp (-(Real.log 2 / 2)) ^ 2 = 1 / 2 := by
    rw [← Real.exp_nat_mul, show ((2 : ℕ) : ℝ) * -(Real.log 2 / 2) = -Real.log 2 by push_cast; ring,
      Real.exp_neg, Real.exp_log (by norm_num)]
    norm_num
  have hp := Real.exp_pos (-(Real.log 2 / 2))
  nlinarith

lemma summable_Ej : Summable Ej := by
  have : Ej = fun j => Real.exp (-(Real.log 2 / 2)) * (1 / 4 : ℝ) ^ j := funext Ej_eq
  rw [this]
  exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _

lemma tsum_Ej_le : ∑' j, Ej j ≤ 1 := by
  have : Ej = fun j => Real.exp (-(Real.log 2 / 2)) * (1 / 4 : ℝ) ^ j := funext Ej_eq
  rw [this, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  have := exp_neg_half_le
  have hp := Real.exp_pos (-(Real.log 2 / 2))
  norm_num
  nlinarith

/-! ## Splitting the sine moments -/

lemma SS_eq_fc (k : ℕ) (j : ℕ) :
    SS (2 * (j : ℝ) + 1 / 2) k = fc (cc (Real.log 2) k) j - fc (cc (Real.log 2) k) j * Ej j := by
  unfold SS Sf fc Ej
  ring

lemma summable_fcE {c : ℝ} (hc : 0 < c) : Summable fun j : ℕ => fc c j * Ej j := by
  refine Summable.of_nonneg_of_le (fun j => mul_nonneg (fc_nonneg hc.le _) (Ej_nonneg j))
    (fun j => ?_) (summable_Ej.mul_left (1 / c))
  exact mul_le_mul_of_nonneg_right (fc_le_inv hc _) (Ej_nonneg j)

lemma tsum_fE_nonneg {c : ℝ} (hc : 0 < c) : 0 ≤ ∑' j : ℕ, fc c j * Ej j :=
  tsum_nonneg fun j => mul_nonneg (fc_nonneg hc.le _) (Ej_nonneg j)

lemma tsum_fE_le {c : ℝ} (hc : 0 < c) : ∑' j : ℕ, fc c j * Ej j ≤ 1 / c := by
  calc ∑' j : ℕ, fc c j * Ej j ≤ ∑' j : ℕ, 1 / c * Ej j :=
        (summable_fcE hc).tsum_le_tsum (fun j => mul_le_mul_of_nonneg_right (fc_le_inv hc _) (Ej_nonneg j))
          (summable_Ej.mul_left _)
    _ = 1 / c * ∑' j, Ej j := tsum_mul_left
    _ ≤ 1 / c * 1 := mul_le_mul_of_nonneg_left tsum_Ej_le (by positivity)
    _ = 1 / c := mul_one _

lemma summable_SS_all (k : ℕ) : Summable fun j : ℕ => SS (2 * (j : ℝ) + 1 / 2) k := by
  rw [← summable_nat_add_iff 1]
  refine (summable_SS k).congr fun j => ?_
  congr 1
  push_cast
  ring

lemma summable_fc {c : ℝ} (hc : 0 < c) (k : ℕ) (hk : cc (Real.log 2) k = c) :
    Summable fun j : ℕ => fc c j := by
  have h := (summable_SS_all k).add (summable_fcE hc)
  refine h.congr fun j => ?_
  rw [SS_eq_fc, hk]
  ring

/-- `S_{1/2} + Σ_j S_{2j+5/2} = Σ_j f_c(j) − Σ_j f_c(j) E_j`. -/
theorem sum_S_eq {k : ℕ} {c : ℝ} (hc : 0 < c) (hk : cc (Real.log 2) k = c) :
    SS (1 / 2) k + ∑' j : ℕ, SS (2 * j + 5 / 2) k = ∑' j : ℕ, fc c j - ∑' j : ℕ, fc c j * Ej j := by
  have hs := summable_SS_all k
  have e0 : SS (1 / 2) k = SS (2 * ((0 : ℕ) : ℝ) + 1 / 2) k := by norm_num
  have e1 : (fun j : ℕ => SS (2 * (j : ℝ) + 5 / 2) k) = fun j : ℕ => SS (2 * ((j + 1 : ℕ) : ℝ) + 1 / 2) k := by
    funext j; congr 1; push_cast; ring
  rw [e0, e1, ← hs.tsum_eq_zero_add, ← (summable_fc hc k hk).tsum_sub (summable_fcE hc)]
  refine tsum_congr fun j => ?_
  rw [SS_eq_fc, hk]

/-! ## The integral of `f_c` -/

lemma hasDerivAt_F {c : ℝ} (hc : 0 < c) (y : ℝ) :
    HasDerivAt (fun y => Real.arctan ((2 * y + 1 / 2) / c) / 2) (fc c y) y := by
  have h1 : HasDerivAt (fun y => (2 * y + 1 / 2) / c) (2 / c) y := by
    have := ((hasDerivAt_id y).const_mul 2).add_const (1 / 2) |>.div_const c
    simpa using this
  have h2 := (h1.arctan).div_const 2
  convert h2 using 1
  unfold fc
  field_simp
  ring

theorem integral_fc {c : ℝ} (hc : 0 < c) (M : ℝ) :
    ∫ y in (0 : ℝ)..M, fc c y = (Real.arctan ((2 * M + 1 / 2) / c) - Real.arctan (1 / (2 * c))) / 2 := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hasDerivAt_F hc y)
    ((fc_continuous hc).intervalIntegrable _ _)]
  have : (2 * (0 : ℝ) + 1 / 2) / c = 1 / (2 * c) := by rw [mul_zero, zero_add]; field_simp
  rw [this]
  ring

/-! ## Sum-integral bracket -/

lemma fc_antitoneOn_Icc {c : ℝ} (hc : 0 < c) (M : ℕ) : AntitoneOn (fc c) (Set.Icc (0 : ℝ) (0 + M)) :=
  (fc_antitone hc.le).mono fun x hx => by simp only [Set.mem_Icc, Set.mem_Ici] at hx ⊢; exact hx.1

/-- Upper side: `Σ_j f_c(j) ≤ 1/c + π/4`. -/
theorem tsum_f_le {k : ℕ} {c : ℝ} (hc : 0 < c) (hk : cc (Real.log 2) k = c) :
    ∑' j : ℕ, fc c j ≤ 1 / c + π / 4 := by
  have hs := summable_fc hc k hk
  rw [hs.tsum_eq_zero_add]
  have htail : ∑' j : ℕ, fc c ((j + 1 : ℕ) : ℝ) ≤ π / 4 := by
    refine Real.tsum_le_of_sum_range_le (fun j => fc_nonneg hc.le _) fun M => ?_
    have h := (fc_antitoneOn_Icc hc M).sum_le_integral
    simp only [zero_add] at h
    refine h.trans ?_
    rw [integral_fc hc]
    have := Real.arctan_lt_pi_div_two ((2 * M + 1 / 2) / c)
    have := Real.arctan_pos.2 (show (0 : ℝ) < 1 / (2 * c) by positivity)
    linarith
  have h0 := fc_zero_le hc
  push_cast at htail h0 ⊢
  linarith

/-- Lower side: `π/4 − 1/(4c) ≤ Σ_j f_c(j)`. -/
theorem tsum_f_ge {k : ℕ} {c : ℝ} (hc : 0 < c) (hk : cc (Real.log 2) k = c) :
    π / 4 - 1 / (4 * c) ≤ ∑' j : ℕ, fc c j := by
  have hs := summable_fc hc k hk
  -- every partial integral is below the sum
  have hM : ∀ M : ℕ, (Real.arctan ((2 * M + 1 / 2) / c) - Real.arctan (1 / (2 * c))) / 2 ≤ ∑' j : ℕ, fc c j := by
    intro M
    have h := (fc_antitoneOn_Icc hc M).integral_le_sum
    simp only [zero_add] at h
    rw [integral_fc hc] at h
    exact h.trans (hs.sum_le_tsum _ fun j _ => fc_nonneg hc.le _)
  -- let `M → ∞`
  have hlim : Tendsto (fun M : ℕ => (Real.arctan ((2 * M + 1 / 2) / c) - Real.arctan (1 / (2 * c))) / 2) atTop
      (𝓝 ((π / 2 - Real.arctan (1 / (2 * c))) / 2)) := by
    have harg : Tendsto (fun M : ℕ => (2 * (M : ℝ) + 1 / 2) / c) atTop atTop := by
      refine Tendsto.atTop_div_const hc ?_
      exact tendsto_atTop_add_const_right _ _ (tendsto_natCast_atTop_atTop.const_mul_atTop two_pos)
    have := (tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atTop).comp harg
    exact (this.sub_const _).div_const 2
  have hge := le_of_tendsto' hlim hM
  have hat := Real.arctan_le_self (show (0 : ℝ) ≤ 1 / (2 * c) by positivity)
  have e : 1 / (4 * c) = (1 / (2 * c)) / 2 := by field_simp; ring
  rw [e]
  linarith

/-! ## The pole term and the constants -/

lemma bPole_nonneg (k : ℕ) : 0 ≤ bPole k := by
  unfold bPole
  have := log2_pos
  positivity

/-- `sinh²(log 2/4) ≤ 1/16` (it is `(3/(2√2) − 1)/2 ≈ 0.0303`). -/
lemma sinh_sq_le : Real.sinh (Real.log 2 / 4) ^ 2 ≤ 1 / 16 := by
  set w := Real.exp (Real.log 2 / 2)
  have hw : w ^ 2 = 2 := by
    rw [← Real.exp_nat_mul, show ((2 : ℕ) : ℝ) * (Real.log 2 / 2) = Real.log 2 by push_cast; ring,
      Real.exp_log (by norm_num)]
  have hwp : 0 < w := Real.exp_pos _
  have hc : Real.cosh (Real.log 2 / 2) = (w + w⁻¹) / 2 := by
    rw [Real.cosh_eq, Real.exp_neg]
  have h2 : Real.cosh (Real.log 2 / 2) = 1 + 2 * Real.sinh (Real.log 2 / 4) ^ 2 := by
    rw [show Real.log 2 / 2 = 2 * (Real.log 2 / 4) by ring, Real.cosh_two_mul, Real.cosh_sq]
    ring
  have hle : w ≤ 3 / 2 := by nlinarith
  have hinv : w⁻¹ = w / 2 := by field_simp; linarith
  rw [hc, hinv] at h2
  nlinarith

lemma pi_sq_gt : (9 : ℝ) < π ^ 2 := by nlinarith [Real.pi_gt_three]

lemma cc_pos {k : ℕ} (hk : 1 ≤ k) : 0 < cc (Real.log 2) k := by
  rw [cc_eq]
  have : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have := log2_pos
  have := Real.pi_pos
  positivity

lemma inv_pi_cc {k : ℕ} (hk : 1 ≤ k) : 1 / (π * cc (Real.log 2) k) = Real.log 2 / (2 * π ^ 2) / k := by
  rw [cc_eq]
  have : (0 : ℝ) < k := by exact_mod_cast hk
  have := log2_pos.ne'
  have := Real.pi_pos.ne'
  field_simp

lemma bPole_le {k : ℕ} (hk : 1 ≤ k) : bPole k ≤ 2 * (1 / 16) * Real.log 2 / π ^ 2 / k := by
  unfold bPole
  rw [cc_eq]
  have hk' : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hL := log2_pos
  have hπ := Real.pi_pos
  have hs := sinh_sq_le
  have hs0 := sq_nonneg (Real.sinh (Real.log 2 / 4))
  set s := Real.sinh (Real.log 2 / 4) ^ 2
  set L := Real.log 2
  rw [div_le_div_iff₀ (by positivity) hk']
  -- 8 s k · k ≤ (2 s₀ L/π²)(L((2π/L)² k² + 1/4)) where (2π/L)² k² L = 4π² k²/L
  have e : 2 * (1 / 16) * L / π ^ 2 * (L * ((2 * π / L * k) ^ 2 + 1 / 4)) = k ^ 2 / 2 + L ^ 2 / (32 * π ^ 2) := by
    field_simp; ring
  rw [e]
  have : 0 ≤ L ^ 2 / (32 * π ^ 2) := by positivity
  nlinarith [sq_nonneg (k : ℝ)]

lemma log2_lt : Real.log 2 < 7 / 10 := by
  have := Real.log_two_lt_d9; linarith

/-! ## Lemma A -/

/-- **`|b_k − 1/4| ≤ (1/20)/k` for every `k ≥ 1`**, for the closed-form CCM entry of Connes's x = 2 matrix. -/
theorem bPos_near_quarter {k : ℕ} (hk : 1 ≤ k) : |bPos k - 1 / 4| ≤ 1 / 20 / k := by
  set c := cc (Real.log 2) k with hcdef
  have hc : 0 < c := cc_pos hk
  have hS := sum_S_eq hc hcdef.symm
  have hup := tsum_f_le hc hcdef.symm
  have hlo := tsum_f_ge hc hcdef.symm
  have hE0 := tsum_fE_nonneg hc
  have hE1 := tsum_fE_le hc
  have hP0 := bPole_nonneg k
  have hP1 := bPole_le hk
  have hinv := inv_pi_cc hk
  have hπ := Real.pi_pos
  have hk' : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hL := log2_pos
  have hL7 := log2_lt
  have hπ2 := pi_sq_gt
  unfold bPos
  rw [hS]
  set A := ∑' j : ℕ, fc c j
  set B := ∑' j : ℕ, fc c j * Ej j
  -- (A − B)/π − 1/4 ∈ [−(5/4)/(πc), 1/(πc)]
  have hupper : (A - B) / π - 1 / 4 ≤ 1 / (π * c) := by
    rw [div_sub' hπ.ne', div_le_div_iff₀ hπ (by positivity)]
    have : (A - B - 1 / 4 * π) * (π * c) ≤ 1 / c * (π * c) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity); linarith
    have e : 1 / c * (π * c) = π := by field_simp
    nlinarith
  have hlower : -(5 / 4 * (1 / (π * c))) ≤ (A - B) / π - 1 / 4 := by
    have e1 : 1 / (4 * c) = 1 / 4 * (1 / c) := by field_simp
    rw [e1] at hlo
    have : (A - B) / π - 1 / 4 = (A - B - π / 4) / π := by field_simp
    rw [this, show 5 / 4 * (1 / (π * c)) = (5 / 4 * (1 / c)) / π by field_simp, neg_div' ]
    apply div_le_div_of_nonneg_right _ hπ.le
    linarith
  rw [hinv] at hupper hlower
  set K := Real.log 2 / (2 * π ^ 2)
  have hK : K ≤ 1 / 25 := by
    rw [div_le_iff₀ (by positivity)]; nlinarith
  have hP1' : bPole k ≤ (K / k) / 4 := by
    refine hP1.trans (le_of_eq ?_); simp only [K]; field_simp; ring
  have hx : K / k ≤ (1 / 25) / k := div_le_div_of_nonneg_right hK hk'.le
  have e : (1 : ℝ) / 20 / k = 5 / 4 * ((1 / 25) / k) := by ring
  rw [abs_le, e]
  constructor <;> nlinarith

/-- **Lemma A of EVERYN_REPORT.md for Connes's x = 2 matrix, no hypothesis**: `C_b = 1/20` (`< 1/10`). -/
theorem lemmaA_x2 : LemmaA (1 / 20) bW := by
  refine ⟨by norm_num, by norm_num, fun n hn => ?_⟩
  obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ n by omega)
  rw [bW_nat]
  have hk : 1 ≤ k := by omega
  have := bPos_near_quarter hk
  push_cast
  exact this

/-- H1 for Connes's x = 2 matrix: `b_{j+1}/(j + 1) < b_j/j`, every `j ≥ 1`. -/
theorem H1_x2 : ∀ j : ℤ, 1 ≤ j → bW (j + 1) / ((j : ℝ) + 1) < bW j / j :=
  WindowSign.H1_of_lemmaA (by norm_num) lemmaA_x2.2.2

/-- H2 for Connes's x = 2 matrix: `b_j > 0`, every `j ≥ 1`. -/
theorem H2_x2 : ∀ j : ℤ, 1 ≤ j → 0 < bW j :=
  WindowSign.H2_of_lemmaA (by norm_num) (by norm_num) lemmaA_x2.2.2

/-! ## The chain without Lemma A -/

/-- `WeilCvS.I_neg_everyN_weil` with Lemma A discharged: Connes's x = 2 form, every `N ≥ 1`, an even eigenvector `ξ`
with `ξ_0 ≥ 0`, given only `OddPD N aW bW μ`, W2, W3 (named Props): `I(t) < 0` at every zero `t > 0` of `F_N` off the
lattice. -/
theorem I_neg_everyN_weil_noA {t : ℝ} (ht : 0 < t) {N : ℕ} (hN : 1 ≤ N) {ξ : ℤ → ℝ} {μ : ℝ}
    (hξ : ∀ i ∈ idx N, ξ (-i) = ξ i) (hW : WeilEig N ξ μ) (hne : ∃ i ∈ idx N, ξ i ≠ 0)
    (h0 : 0 ≤ ξ 0) (H3 : WindowSign.OddPD N aW bW μ) (W2 : WindowW2 N ξ) (W3 : WindowW3 N ξ)
    (hlat : Real.sin (t * (Real.log 2 / 2)) ≠ 0)
    (hF : ∫ y in (-(Real.log 2 / 2))..(Real.log 2 / 2),
      SineForm.cosPoly (Real.log 2) N (endA ξ) y * Real.cos (t * y) = 0) :
    Isum (Real.log 2) t N ξ < 0 :=
  I_neg_everyN_weil ht hN hξ hW hne h0 lemmaA_x2 H3 W2 W3 hlat hF

/-- `WeilGround.I_neg_ground_weil` with Lemma A discharged: for every `N ≥ 1` Connes's x = 2 form truncated at `N`
has an even ground state `ξ ≠ 0` (`ξ_0 ≥ 0`, least eigenvalue `μ`), and it has `I(t) < 0` at every zero `t > 0` of
`F_N` off the lattice, given only `OddPD N aW bW μ`, W2, W3 (named Props). -/
theorem I_neg_ground_weil_noA {N : ℕ} (hN : 1 ≤ N) :
    ∃ (ξ : ℤ → ℝ) (μ : ℝ), (∀ i : ℤ, ξ (-i) = ξ i) ∧ WeilEig N ξ μ ∧ (∃ i ∈ idx N, ξ i ≠ 0) ∧ 0 ≤ ξ 0 ∧
      (∀ j, μ ≤ (WeilGround.SW_herm N).eigenvalues j) ∧
      ∀ {t : ℝ}, 0 < t → WindowSign.OddPD N aW bW μ → WindowW2 N ξ → WindowW3 N ξ →
        Real.sin (t * (Real.log 2 / 2)) ≠ 0 →
        ∫ y in (-(Real.log 2 / 2))..(Real.log 2 / 2),
          SineForm.cosPoly (Real.log 2) N (endA ξ) y * Real.cos (t * y) = 0 →
        Isum (Real.log 2) t N ξ < 0 := by
  obtain ⟨ξ, μ, hev, hW, hne, h0, hmin, hI⟩ := WeilGround.I_neg_ground_weil hN
  exact ⟨ξ, μ, hev, hW, hne, h0, hmin, fun ht H3 W2 W3 hlat hF => hI ht lemmaA_x2 H3 W2 W3 hlat hF⟩

end ConnesCvS.LemmaAX2
