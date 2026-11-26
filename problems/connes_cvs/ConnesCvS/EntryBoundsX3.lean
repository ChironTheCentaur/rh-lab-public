import ConnesCvS.WeilCvSX3
import ConnesCvS.LemmaEX2
import ConnesCvS.DiagLower

/-!
# Connes x = 3, Lean rung XL-4: the every-`n` entry bounds (X3_E1 in Lean)

Written proof of the python version:
`problems/connes_approximants/X3_E1.md`. This file does NOT follow X3_E1's integral route; it follows the series route of
`LemmaEX2` (x = 2, Lemma E) and `DiagLower` (x = 2, diagonal), at `L = log 3`, `c = c_k = 2πk/L`.

**`b_k`.** `WeilCvSX3.bPos3 k = bPole3 k + (S_{1/2} + Σ_j S_{2j+5/2})/π + sP3 k`, and the prime part is exactly
`sP3 k = P_b sin(θ_k)`, `P_b = √2 log 2/(2π)`, `θ_k = c_k log 2` (`sP3_eq`). The rest is the x = 2 computation with
`E_j = 3^{−(2j+1/2)}`: `A = Σ_j c/((2j+1/2)² + c²) = π/4 + 1/(4c) + O(1/c³)` (`LemmaEX2`'s cells, generic in `c`),
`B = Σ_j E_j c/(β_j² + c²) = (9/8)3^{−1/2}/c − O(1/c³)` (`Σ E_j β_j² = (81/64) 3^{−1/2}`), pole `= (4 sinh²(L/4)/π)/c + O(1/c³)`
with `sinh²(L/4) = 3^{−1/2} − 1/2` exactly. The `1/k` coefficient is
`α₃ = (L/(2π²)) (23√3/24 − 7/4) ≈ −0.0050157` (negative), so

    b_k = 1/4 + P_b sin θ_k + α₃/k + ε_k,     k³ |ε_k| ≤ 1/400.

**`a_n`.** On the diagonal the prime term is `sP3 n/n − P_a cos θ_n`, `P_a = √2 log 2 (1 − log 2/L)`; the `sP3 n/n`
cancels the oscillating part of `−b_n/n`, and `b_n − sP3 n ≤ 1/4` (because `α₃ < 0`). With `DiagLower.tsum_tc_ge`
(generic in `c`): `a_n ≥ log n − log L − P_a cos θ_n − (L/2 + L²/(4π²) + 1/4)/n`.

| Lean name | statement |
|---|---|
| **`eps3_cube_bound`** | every `k ≥ 1`: `k³ |b_k − 1/4 − sP3 k − α₃/k| ≤ 1/400` |
| `alpha3_mem` | `−0.0051 ≤ α₃ ≤ −0.0049` |
| **`rb3_bound`** | every `k ≥ 1`: `|b_k − 1/4 − P_b sin θ_k| ≤ E_b/k`, `E_b = 1/125` |
| `rb3_nonpos` | every `k ≥ 1`: `b_k − 1/4 − sP3 k ≤ 0` |
| `bPos3_le`, `bPos3_pos` | every `k ≥ 1`: `0 < b_k ≤ 1/4 + P_b` |
| **`abs_bW3_le`** | every `i : ℤ`: `|bW3 i| ≤ B_MAX = 0.4061` |
| **`diag_lower3`** | every `n ≥ 1`: `log n − log L − P_a cos θ_n − (21/25)/n ≤ aW3 n` |
| `diag_lower3_flat` | every `n ≥ 1`: `log n − (log L + P_a) − (21/25)/n ≤ aW3 n` |
| **`diag_lower3_CA`** | every `n ≥ 1`: `log n − C_A ≤ aW3 n`, `C_A = 1.31` |
| **`entryBoundsX3`** | the named Prop `E1X3` (the three bounds above, over `bW3`/`aW3`), no hypothesis |

Constants against X3_E1.md (python, Arb; its decimals are left in that file, not retyped here): the Lean `E_b = 1/125` is
tighter than X3_E1's `E_b`; the Lean `B_MAX` is X3_E1's `B_MAX` (here for every `n` from the series, there from Arb boxes
`n ≤ 1280` plus the tail); the Lean diagonal constant `21/25` is looser than X3_E1's `E_a`, and `C_A = 1.31` is looser than
X3_E1's `C_A` (X3_E1 used Arb entries for `n ≤ 1280`; here every `n` is analytic). Downstream rungs (XL-5..XL-7) should
use `diag_lower3_flat`, which at `n > 100` gives the per-row constant `log L + P_a + 0.0084`.

No `sorry`, no new axiom.
-/

open Real Finset MeasureTheory Filter Topology

noncomputable section

namespace ConnesCvS.EntryBoundsX3

open EntryClosed EntryClosedX3 SineForm WeilCvSX3 LemmaAX2 LemmaEX2 DiagLower

/-! ## Constants at `L = log 3` -/

lemma log3_gt : (1.098 : ℝ) < Real.log 3 := by have := Real.log_three_gt_d9; linarith
lemma log3_lt : Real.log 3 < (1.0987 : ℝ) := by have := Real.log_three_lt_d9; linarith

lemma cc3_pos {k : ℕ} (hk : 1 ≤ k) : 0 < cc (Real.log 3) k := by
  have : (0 : ℝ) < k := by exact_mod_cast hk
  have := log3_pos
  unfold cc; positivity

lemma k_eq3 (k : ℕ) : (k : ℝ) = cc (Real.log 3) k * Real.log 3 / (2 * π) := by
  have := log3_pos
  have := Real.pi_pos
  unfold cc; field_simp

lemma inv_pi_cc3 {k : ℕ} (hk : 1 ≤ k) :
    1 / (π * cc (Real.log 3) k) = Real.log 3 / (2 * π ^ 2) / k := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have := log3_pos
  have := Real.pi_pos
  unfold cc; field_simp

/-- `e₃ = e^{−L/2} = 3^{−1/2}`. -/
lemma e3_sq : Real.exp (-(Real.log 3 / 2)) ^ 2 = 1 / 3 := by
  rw [← Real.exp_nat_mul, show ((2 : ℕ) : ℝ) * -(Real.log 3 / 2) = -Real.log 3 by push_cast; ring,
    Real.exp_neg, Real.exp_log (by norm_num)]
  norm_num

lemma e3_le : Real.exp (-(Real.log 3 / 2)) ≤ 5774 / 10000 := by
  have h := e3_sq
  have hp := Real.exp_pos (-(Real.log 3 / 2))
  nlinarith

lemma e3_ge : 5773 / 10000 ≤ Real.exp (-(Real.log 3 / 2)) := by
  have h := e3_sq
  have hp := Real.exp_pos (-(Real.log 3 / 2))
  nlinarith

/-- `√3 = 3 e₃`. -/
lemma sqrt3_eq : Real.sqrt 3 = 3 * Real.exp (-(Real.log 3 / 2)) := by
  have hp := Real.exp_pos (-(Real.log 3 / 2))
  have h := e3_sq
  rw [Real.sqrt_eq_iff_mul_self_eq_of_pos (by positivity)]
  nlinarith

/-- **`sinh²(L/4) = 3^{−1/2} − 1/2`** at `L = log 3`. -/
lemma s2_eq : Real.sinh (Real.log 3 / 4) ^ 2 = Real.exp (-(Real.log 3 / 2)) - 1 / 2 := by
  set w := Real.exp (Real.log 3 / 2)
  have hw : w ^ 2 = 3 := by
    rw [← Real.exp_nat_mul, show ((2 : ℕ) : ℝ) * (Real.log 3 / 2) = Real.log 3 by push_cast; ring,
      Real.exp_log (by norm_num)]
  have hwp : 0 < w := Real.exp_pos _
  have hinv : Real.exp (-(Real.log 3 / 2)) = w / 3 := by
    rw [Real.exp_neg]; field_simp; linarith
  have h2 : Real.cosh (Real.log 3 / 2) = 1 + 2 * Real.sinh (Real.log 3 / 4) ^ 2 := by
    rw [show Real.log 3 / 2 = 2 * (Real.log 3 / 4) by ring, Real.cosh_two_mul, Real.cosh_sq]
    ring
  have hc : Real.cosh (Real.log 3 / 2) = (w + w⁻¹) / 2 := by
    rw [Real.cosh_eq, Real.exp_neg]
  have hwi : w⁻¹ = w / 3 := by field_simp; linarith
  rw [hc, hwi] at h2
  rw [hinv]
  linarith

lemma s2_le : Real.sinh (Real.log 3 / 4) ^ 2 ≤ 774 / 10000 := by
  rw [s2_eq]; linarith [e3_le]

/-! ## The sine moments as two series -/

lemma summable_fc_gen {c : ℝ} (hc : 0 < c) : Summable fun j : ℕ => fc c j := by
  refine Summable.of_nonneg_of_le (fun j => fc_nonneg hc.le _) (fun j => ?_) (summable_inv_sq.mul_left (4 * c))
  have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  unfold fc
  rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [sq_nonneg c, mul_nonneg hc.le (mul_nonneg hj hj), mul_nonneg hc.le hj, mul_nonneg hc.le (sq_nonneg c)]

/-- `E_j = 3^{−(2j + 1/2)}`. -/
def Ej3 (j : ℕ) : ℝ := Real.exp (-((2 * (j : ℝ) + 1 / 2) * Real.log 3))

lemma Ej3_nonneg (j : ℕ) : 0 ≤ Ej3 j := (Real.exp_pos _).le

lemma Ej3_eq (j : ℕ) : Ej3 j = Real.exp (-(Real.log 3 / 2)) * (1 / 9) ^ j := by
  unfold Ej3
  have h9 : (1 / 9 : ℝ) = Real.exp (-(2 * Real.log 3)) := by
    rw [Real.exp_neg, show 2 * Real.log 3 = Real.log 9 by
      rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.log_pow]; norm_num, Real.exp_log (by norm_num)]
    norm_num
  rw [h9, ← Real.exp_nat_mul, ← Real.exp_add]
  congr 1
  ring

lemma hasSum_Ej3 : HasSum Ej3 (Real.exp (-(Real.log 3 / 2)) * (9 / 8)) := by
  have hg := hasSum_geometric_of_lt_one (r := (1 / 9 : ℝ)) (by norm_num) (by norm_num)
  have := hg.mul_left (Real.exp (-(Real.log 3 / 2)))
  have e : (1 - (1 / 9 : ℝ))⁻¹ = 9 / 8 := by norm_num
  rw [e] at this
  convert this using 1
  funext j; exact Ej3_eq j

/-- `β_j² E_j`. -/
def Bsq3 (j : ℕ) : ℝ := (2 * (j : ℝ) + 1 / 2) ^ 2 * Ej3 j

lemma hasSum_Bsq3 : HasSum Bsq3 (Real.exp (-(Real.log 3 / 2)) * (81 / 64)) := by
  have hr : ‖(1 / 9 : ℝ)‖ < 1 := by rw [Real.norm_eq_abs]; norm_num
  have h2 := hasSum_sq_mul_geometric_of_norm_lt_one hr
  have h1 := hasSum_coe_mul_geometric_of_norm_lt_one hr
  have h0 := hasSum_geometric_of_lt_one (r := (1 / 9 : ℝ)) (by norm_num) (by norm_num)
  have := ((h2.mul_left 4).add (h1.mul_left 2)).add (h0.mul_left (1 / 4))
  have := this.mul_left (Real.exp (-(Real.log 3 / 2)))
  convert this using 1
  · funext j; unfold Bsq3; rw [Ej3_eq]; ring
  · norm_num

lemma summable_fcE3 {c : ℝ} (hc : 0 < c) : Summable fun j : ℕ => fc c j * Ej3 j := by
  refine Summable.of_nonneg_of_le (fun j => mul_nonneg (fc_nonneg hc.le _) (Ej3_nonneg j))
    (fun j => ?_) (hasSum_Ej3.summable.mul_left (1 / c))
  exact mul_le_mul_of_nonneg_right (fc_le_inv hc _) (Ej3_nonneg j)

lemma SS3_eq_fc (k : ℕ) (j : ℕ) :
    SS3 (2 * (j : ℝ) + 1 / 2) k = fc (cc (Real.log 3) k) j - fc (cc (Real.log 3) k) j * Ej3 j := by
  unfold SS3 Sf fc Ej3
  ring

lemma summable_SS3_all (k : ℕ) : Summable fun j : ℕ => SS3 (2 * (j : ℝ) + 1 / 2) k := by
  rw [← summable_nat_add_iff 1]
  refine (summable_SS3 k).congr fun j => ?_
  congr 1
  push_cast
  ring

/-- `S_{1/2} + Σ_j S_{2j+5/2} = Σ_j f_c(j) − Σ_j f_c(j) E_j` at `L = log 3`. -/
theorem sum_S3_eq {k : ℕ} {c : ℝ} (hc : 0 < c) (hk : cc (Real.log 3) k = c) :
    SS3 (1 / 2) k + ∑' j : ℕ, SS3 (2 * j + 5 / 2) k = ∑' j : ℕ, fc c j - ∑' j : ℕ, fc c j * Ej3 j := by
  have hs := summable_SS3_all k
  have e0 : SS3 (1 / 2) k = SS3 (2 * ((0 : ℕ) : ℝ) + 1 / 2) k := by norm_num
  have e1 : (fun j : ℕ => SS3 (2 * (j : ℝ) + 5 / 2) k) = fun j : ℕ => SS3 (2 * ((j + 1 : ℕ) : ℝ) + 1 / 2) k := by
    funext j; congr 1; push_cast; ring
  rw [e0, e1, ← hs.tsum_eq_zero_add, ← (summable_fc_gen hc).tsum_sub (summable_fcE3 hc)]
  refine tsum_congr fun j => ?_
  rw [SS3_eq_fc, hk]

/-! ## `A`, `B`, pole in powers of `1/c` (generic `c`) -/

/-- `LemmaEX2.A_near` without the `L = log 2` tie (it only served summability). -/
theorem A_near3 {c : ℝ} (hc : 0 < c) :
    |(∑' j : ℕ, fc c j) - π / 4 + Gf c (-1 / 2)| ≤ ((1 + π) / (4 * c ^ 3) + 1 / (2 * c ^ 4)) / 2 := by
  have hs : Summable fun j : ℕ => fc c j := summable_fc_gen hc
  have hT : Tendsto (fun J : ℕ => ∑ j ∈ range J, fc c j) atTop (𝓝 (∑' j : ℕ, fc c j)) :=
    hs.hasSum.tendsto_sum_nat
  have hlim := ((hT.sub (tendsto_Gf hc)).add_const (Gf c (-1 / 2))).abs
  refine le_of_tendsto' hlim fun J => ?_
  have h := sum_cells hc J
  have hfc : ∑ j ∈ range J, fc c j = ∑ j ∈ range J, h0 c (2 * j + 1 / 2) := by
    apply Finset.sum_congr rfl; intro j _; rfl
  rw [hfc]
  have e : (∑ j ∈ range J, h0 c (2 * j + 1 / 2)) - Gf c (2 * J - 1 / 2) + Gf c (-1 / 2) =
      (∑ j ∈ range J, h0 c (2 * j + 1 / 2)) - (Gf c (2 * J - 1 / 2) - Gf c (-1 / 2)) := by ring
  rw [e]
  refine h.trans ?_
  have := Qf_le hc (2 * J - 1 / 2)
  have := neg_Qf_half hc
  linarith

/-- `LemmaEX2.A_expand`, generic `c`. -/
theorem A_expand3 {c : ℝ} (hc : 0 < c) :
    -(1 / 48 + ((1 + π) / 4 + 1 / (2 * c)) / 2) / c ^ 3 ≤ (∑' j : ℕ, fc c j) - π / 4 - 1 / (4 * c) ∧
      (∑' j : ℕ, fc c j) - π / 4 - 1 / (4 * c) ≤ (1 / 12 + ((1 + π) / 4 + 1 / (2 * c)) / 2) / c ^ 3 := by
  have hA := abs_le.mp (A_near3 hc)
  have hG : Gf c (-1 / 2) = -(Real.arctan (1 / (2 * c)) / 2) - c / (1 / 4 + c ^ 2) ^ 2 / 12 := by
    unfold Gf h1
    rw [show (-1 / 2 : ℝ) / c = -(1 / (2 * c)) by field_simp, Real.arctan_neg,
      show ((-1 / 2 : ℝ)) ^ 2 + c ^ 2 = 1 / 4 + c ^ 2 by norm_num]
    ring
  rw [hG] at hA
  set z := 1 / (2 * c) with hz
  have hz0 : 0 ≤ z := by positivity
  have hat1 := Real.arctan_le_self hz0
  have hat2 := arctan_ge_cubic hz0
  have hc3 : 0 < c ^ 3 := by positivity
  have hp : 0 ≤ c / (1 / 4 + c ^ 2) ^ 2 / 12 := by positivity
  have hp2 : c / (1 / 4 + c ^ 2) ^ 2 / 12 ≤ 1 / 12 / c ^ 3 := by
    rw [div_div, div_le_div_iff₀ (by positivity) hc3]
    nlinarith [pow_pos hc 2, pow_pos hc 4, mul_pos hc hc3]
  have hz3 : z ^ 3 / 3 / 2 = 1 / 48 / c ^ 3 := by rw [hz]; field_simp; ring
  have e1 : (1 : ℝ) / (4 * c) = z / 2 := by rw [hz]; field_simp; ring
  have eR : ((1 + π) / (4 * c ^ 3) + 1 / (2 * c ^ 4)) / 2 = ((1 + π) / 4 + 1 / (2 * c)) / 2 / c ^ 3 := by
    field_simp
  rw [eR] at hA
  rw [e1]
  constructor
  · rw [neg_div, add_div]; linarith
  · rw [add_div]; linarith

/-- `ΣE/c − B ∈ [0, (Σ E_j β_j²)/c³]` at `L = log 3`. -/
theorem B_expand3 {c : ℝ} (hc : 0 < c) :
    0 ≤ (∑' j, Ej3 j) / c - ∑' j : ℕ, fc c j * Ej3 j ∧
      (∑' j, Ej3 j) / c - ∑' j : ℕ, fc c j * Ej3 j ≤ (∑' j, Bsq3 j) / c ^ 3 := by
  have hsE := hasSum_Ej3.summable
  have hsB := hasSum_Bsq3.summable
  have hsF := summable_fcE3 hc
  have e : (∑' j, Ej3 j) / c - ∑' j : ℕ, fc c j * Ej3 j = ∑' j, (Ej3 j / c - fc c j * Ej3 j) := by
    rw [Summable.tsum_sub (hsE.div_const c) hsF, tsum_div_const]
  rw [e, ← tsum_div_const]
  have term : ∀ j : ℕ, 0 ≤ Ej3 j / c - fc c j * Ej3 j ∧ Ej3 j / c - fc c j * Ej3 j ≤ Bsq3 j / c ^ 3 := by
    intro j
    have hE := Ej3_nonneg j
    set β := 2 * (j : ℝ) + 1 / 2
    have hβ : 0 ≤ β ^ 2 := sq_nonneg _
    have e2 : Ej3 j / c - fc c j * Ej3 j = β ^ 2 * Ej3 j / (c * (β ^ 2 + c ^ 2)) := by
      unfold fc; field_simp; ring
    rw [e2]
    constructor
    · positivity
    · show β ^ 2 * Ej3 j / (c * (β ^ 2 + c ^ 2)) ≤ β ^ 2 * Ej3 j / c ^ 3
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have : 0 ≤ β ^ 2 * Ej3 j := mul_nonneg hβ hE
      nlinarith [mul_nonneg (mul_nonneg this hβ) hc.le, pow_pos hc 3]
  constructor
  · exact tsum_nonneg fun j => (term j).1
  · exact Summable.tsum_le_tsum (fun j => (term j).2) ((hsE.div_const c).sub hsF) (hsB.div_const _)

/-- Pole: `bPole3 k − (4 sinh²(L/4)/π)/c ∈ [−(sinh²(L/4)/π)/c³, 0]`. -/
theorem pole_expand3 {k : ℕ} (hk : 1 ≤ k) :
    -(Real.sinh (Real.log 3 / 4) ^ 2 / π) / cc (Real.log 3) k ^ 3 ≤
        bPole3 k - 4 * Real.sinh (Real.log 3 / 4) ^ 2 / π / cc (Real.log 3) k ∧
      bPole3 k - 4 * Real.sinh (Real.log 3 / 4) ^ 2 / π / cc (Real.log 3) k ≤ 0 := by
  set c := cc (Real.log 3) k with hcdef
  have hc : 0 < c := cc3_pos hk
  have hπ := Real.pi_pos
  have hL := log3_pos
  have hkc : (k : ℝ) = c * Real.log 3 / (2 * π) := k_eq3 k
  set s2 := Real.sinh (Real.log 3 / 4) ^ 2
  have hs2 : 0 ≤ s2 := sq_nonneg _
  have hP : bPole3 k = 4 * s2 / π * (c / (c ^ 2 + 1 / 4)) := by
    unfold bPole3; rw [← hcdef, hkc]; field_simp; simp only [s2]; ring
  rw [hP]
  have e : 4 * s2 / π * (c / (c ^ 2 + 1 / 4)) - 4 * s2 / π / c = -(s2 / π) / (c * (c ^ 2 + 1 / 4)) := by
    field_simp; ring
  rw [e]
  constructor
  · rw [neg_div, neg_div, neg_le_neg_iff]
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    nlinarith [pow_pos hc 3]
  · rw [neg_div]; exact neg_nonpos.mpr (by positivity)

/-! ## `α₃` and the cubic remainder -/

/-- **`α₃ = (log 3/(2π²)) (23√3/24 − 7/4)`**, the exact `1/k` coefficient of `b_k − 1/4 − sP3 k` (`≈ −0.0050157`). -/
def alpha3 : ℝ := Real.log 3 / (2 * π ^ 2) * (23 / 24 * Real.sqrt 3 - 7 / 4)

/-- **`η₃ = 1/400`.** -/
def eta3 : ℝ := 1 / 400

/-- `α₃` in the form the proof produces. -/
lemma alpha3_eq :
    alpha3 = Real.log 3 / (2 * π ^ 2) *
      (4 * Real.sinh (Real.log 3 / 4) ^ 2 + 1 / 4 - Real.exp (-(Real.log 3 / 2)) * (9 / 8)) := by
  unfold alpha3
  rw [s2_eq, sqrt3_eq]
  ring

lemma sqrt3_bounds : 1.7320508 < Real.sqrt 3 ∧ Real.sqrt 3 < 1.7320509 := by
  have h0 : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  have h2 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  constructor <;> nlinarith

/-- `−0.0051 ≤ α₃ ≤ −0.0049`. -/
theorem alpha3_mem : -0.0051 ≤ alpha3 ∧ alpha3 ≤ -0.0049 := by
  obtain ⟨s1, s2⟩ := sqrt3_bounds
  have l1 := log3_gt
  have l2 := log3_lt
  have p1 := Real.pi_gt_d6
  have p2 := Real.pi_lt_d6
  unfold alpha3
  set u := 23 / 24 * Real.sqrt 3 - 7 / 4
  have hu1 : -0.0901181 < u := by simp only [u]; linarith
  have hu2 : u < -0.0901178 := by simp only [u]; linarith
  have hπ2a : (9.8696 : ℝ) < π ^ 2 := by nlinarith
  have hπ2b : π ^ 2 < (9.869607 : ℝ) := by nlinarith
  have hπ2 : 0 < 2 * π ^ 2 := by positivity
  have hL0 : 0 < Real.log 3 := log3_pos
  rw [div_mul_eq_mul_div]
  constructor
  · rw [le_div_iff₀ hπ2]
    nlinarith [mul_pos hL0 (by linarith : (0 : ℝ) < u + 0.0901181)]
  · rw [div_le_iff₀ hπ2]
    nlinarith [mul_pos (by linarith : (0 : ℝ) < Real.log 3 - 1.098) (by linarith : (0 : ℝ) < -0.0901178 - u)]

lemma alpha3_div {k : ℕ} (hk : 1 ≤ k) :
    alpha3 / k = (4 * Real.sinh (Real.log 3 / 4) ^ 2 + 1 / 4 - Real.exp (-(Real.log 3 / 2)) * (9 / 8))
      / (π * cc (Real.log 3) k) := by
  rw [div_eq_mul_one_div _ (π * _), inv_pi_cc3 hk, alpha3_eq]
  ring

/-- `c³ ε_k ∈ [−1.4/π, 1.4/π]`. -/
theorem eps3_c3 {k : ℕ} (hk : 1 ≤ k) :
    |bPos3 k - 1 / 4 - sP3 k - alpha3 / k| ≤ 14 / 10 / π / cc (Real.log 3) k ^ 3 := by
  set c := cc (Real.log 3) k with hcdef
  have hc : 0 < c := cc3_pos hk
  have hc5 : 5 ≤ c := by
    rw [hcdef, cc3_eq]
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have hl := log3_lt
    have hL := log3_pos
    have h2 : (5 : ℝ) ≤ 2 * π / Real.log 3 := by
      rw [le_div_iff₀ hL]; nlinarith [Real.pi_gt_d2]
    nlinarith
  have hπ := Real.pi_pos
  have hπ4 := Real.pi_lt_d2
  have hS := sum_S3_eq hc hcdef.symm
  obtain ⟨hA1, hA2⟩ := A_expand3 hc
  obtain ⟨hB1, hB2⟩ := B_expand3 hc
  obtain ⟨hP1, hP2⟩ := pole_expand3 hk
  rw [← hcdef] at hP1 hP2
  rw [hasSum_Ej3.tsum_eq] at hB1 hB2
  rw [hasSum_Bsq3.tsum_eq] at hB2
  have hE := e3_le
  have hs2 := s2_le
  have hc3 : 0 < c ^ 3 := by positivity
  have h2c : 1 / (2 * c) ≤ 1 / 10 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hsP : bPos3 k - 1 / 4 - sP3 k =
      bPole3 k + (SS3 (1 / 2) k + ∑' j : ℕ, SS3 (2 * j + 5 / 2) k) / π - 1 / 4 := by
    unfold bPos3; ring
  rw [hsP, hS, alpha3_div hk, ← hcdef]
  set A := ∑' j : ℕ, fc c j
  set B := ∑' j : ℕ, fc c j * Ej3 j
  set s2 := Real.sinh (Real.log 3 / 4) ^ 2
  set e := Real.exp (-(Real.log 3 / 2))
  set R := ((1 + π) / 4 + 1 / (2 * c)) / 2
  have hR : R ≤ ((1 + 3.15) / 4 + 1 / 10) / 2 := by simp only [R]; linarith
  have hR0 : 0 ≤ R := by positivity
  have hs20 : 0 ≤ s2 := sq_nonneg _
  set X := bPole3 k - 4 * s2 / π / c
  set Y1 := A - π / 4 - 1 / (4 * c)
  set Y2 := e * (9 / 8) / c - B
  have key : bPole3 k + (A - B) / π - 1 / 4 - (4 * s2 + 1 / 4 - e * (9 / 8)) / (π * c) =
      (π * X + (Y1 + Y2)) / π := by
    simp only [X, Y1, Y2]; field_simp; ring
  rw [key, abs_div, abs_of_pos hπ, show (14 / 10 : ℝ) / π / c ^ 3 = (14 / 10 / c ^ 3) / π by ring]
  apply div_le_div_of_nonneg_right _ hπ.le
  have hPX1 : -(s2 / c ^ 3) ≤ π * X := by
    have := mul_le_mul_of_nonneg_left hP1 hπ.le
    rwa [show π * (-(s2 / π) / c ^ 3) = -(s2 / c ^ 3) by field_simp] at this
  have hPX2 : π * X ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hπ.le hP2
  have up : (1 / 12 + R) / c ^ 3 + e * (81 / 64) / c ^ 3 ≤ 14 / 10 / c ^ 3 := by
    rw [← add_div]; apply div_le_div_of_nonneg_right _ hc3.le; linarith
  have lo : s2 / c ^ 3 + (1 / 48 + R) / c ^ 3 ≤ 14 / 10 / c ^ 3 := by
    rw [← add_div]; apply div_le_div_of_nonneg_right _ hc3.le; linarith
  rw [neg_div] at hA1
  rw [abs_le]; constructor <;> linarith

/-- **Lemma E at x = 3**: every `k ≥ 1`, `k³ |b_k − 1/4 − sP3 k − α₃/k| ≤ 1/400`. -/
theorem eps3_cube_bound {k : ℕ} (hk : 1 ≤ k) :
    (k : ℝ) ^ 3 * |bPos3 k - 1 / 4 - sP3 k - alpha3 / k| ≤ eta3 := by
  have h := eps3_c3 hk
  set c := cc (Real.log 3) k with hcdef
  have hc : 0 < c := cc3_pos hk
  have hπ := Real.pi_pos
  have hL := log3_pos
  have hkc : (k : ℝ) = c * Real.log 3 / (2 * π) := k_eq3 k
  have hk3 : (0 : ℝ) ≤ (k : ℝ) ^ 3 := by positivity
  refine (mul_le_mul_of_nonneg_left h hk3).trans ?_
  rw [hkc]
  have e : (c * Real.log 3 / (2 * π)) ^ 3 * (14 / 10 / π / c ^ 3) = 14 / 10 * Real.log 3 ^ 3 / (8 * π ^ 4) := by
    field_simp; ring
  rw [e, eta3, div_le_iff₀ (by positivity)]
  have l3 := log3_lt
  have p1 := Real.pi_gt_d2
  have hL3 : Real.log 3 ^ 3 ≤ 1.0987 ^ 3 := by
    apply pow_le_pow_left₀ hL.le; linarith
  have hπ4 : (3.14 : ℝ) ^ 4 ≤ π ^ 4 := pow_le_pow_left₀ (by norm_num) p1.le 4
  nlinarith

/-! ## The E1 statements for `b` -/

/-- `P_b = √2 log 2/(2π)`. -/
def Pb3 : ℝ := Real.sqrt 2 * Real.log 2 / (2 * π)

/-- `θ_k = c_k log 2 = 2πk log 2/log 3`. -/
def theta3 (k : ℕ) : ℝ := cc (Real.log 3) k * Real.log 2

/-- **The prime part is exactly `P_b sin θ_k`.** -/
lemma sP3_eq (k : ℕ) : sP3 k = Pb3 * Real.sin (theta3 k) := by
  unfold sP3 Pb3 theta3; ring

/-- `E_b = 1/125`. -/
def Eb3 : ℝ := 1 / 125

/-- `B_MAX = 0.4061`. -/
def BMAX3 : ℝ := 4061 / 10000

lemma Pb3_nonneg : 0 ≤ Pb3 := by
  unfold Pb3; have := WeilCvS.log2_pos; have := Real.pi_pos; positivity

lemma Pb3_le : Pb3 ≤ 15602 / 100000 := by
  obtain ⟨_, s2⟩ := sqrt2_bounds
  have l2 := Real.log_two_lt_d9
  have l0 := WeilCvS.log2_pos
  have p1 := Real.pi_gt_d6
  unfold Pb3
  rw [div_le_iff₀ (by positivity)]
  nlinarith [mul_le_mul s2.le l2.le l0.le (by norm_num : (0 : ℝ) ≤ 1.41421357)]

lemma rb3_split {k : ℕ} (hk : 1 ≤ k) :
    |bPos3 k - 1 / 4 - sP3 k - alpha3 / k| ≤ eta3 / k := by
  have h := eps3_cube_bound hk
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have hk3 : (k : ℝ) ≤ (k : ℝ) ^ 3 := by
    nlinarith [mul_nonneg (mul_nonneg hk0.le (sub_nonneg.2 hk1)) (by linarith : (0 : ℝ) ≤ k + 1)]
  rw [le_div_iff₀ hk0]
  have ha := abs_nonneg (bPos3 k - 1 / 4 - sP3 k - alpha3 / k)
  nlinarith [mul_le_mul_of_nonneg_right hk3 ha]

/-- **`|b_k − 1/4 − P_b sin θ_k| ≤ E_b/k`**, every `k ≥ 1`. -/
theorem rb3_bound {k : ℕ} (hk : 1 ≤ k) : |bPos3 k - 1 / 4 - Pb3 * Real.sin (theta3 k)| ≤ Eb3 / k := by
  rw [← sP3_eq]
  have h := rb3_split hk
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  obtain ⟨a1, a2⟩ := alpha3_mem
  have hα : |alpha3 / k| ≤ 51 / 10000 / k := by
    rw [abs_div, abs_of_pos hk0]
    exact div_le_div_of_nonneg_right (abs_le.2 ⟨by linarith, by linarith⟩) hk0.le
  have e : bPos3 k - 1 / 4 - sP3 k = (bPos3 k - 1 / 4 - sP3 k - alpha3 / k) + alpha3 / k := by ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  have e2 : Eb3 / k = eta3 / k + 51 / 10000 / k + (1 / 125 - 1 / 400 - 51 / 10000) / k := by
    unfold Eb3 eta3; ring
  have h3 : (0 : ℝ) ≤ (1 / 125 - 1 / 400 - 51 / 10000) / k := by
    apply div_nonneg (by norm_num) hk0.le
  linarith

/-- `b_k − 1/4 − sP3 k ≤ 0`, every `k ≥ 1` (the `1/k` coefficient `α₃` is negative and dominates). -/
theorem rb3_nonpos {k : ℕ} (hk : 1 ≤ k) : bPos3 k - 1 / 4 - sP3 k ≤ 0 := by
  have h := (abs_le.1 (rb3_split hk)).2
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  obtain ⟨_, a2⟩ := alpha3_mem
  have hα : alpha3 / k ≤ -(49 / 10000) / k := div_le_div_of_nonneg_right (by linarith) hk0.le
  have e : eta3 / k + -(49 / 10000) / k = -(24 / 10000) / k := by unfold eta3; ring
  have : -(24 / 10000 : ℝ) / k ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by norm_num) hk0.le
  linarith

/-- `b_k ≤ 1/4 + P_b`, every `k ≥ 1`. -/
theorem bPos3_le {k : ℕ} (hk : 1 ≤ k) : bPos3 k ≤ 1 / 4 + Pb3 := by
  have h := rb3_nonpos hk
  rw [sP3_eq] at h
  have := Real.sin_le_one (theta3 k)
  have := Pb3_nonneg
  nlinarith

/-- `b_k > 0`, every `k ≥ 1`. -/
theorem bPos3_pos {k : ℕ} (hk : 1 ≤ k) : 0 < bPos3 k := by
  have h := (abs_le.1 (rb3_bound hk)).1
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hE : Eb3 / k ≤ 1 / 125 := by unfold Eb3; rw [div_le_iff₀ (by linarith)]; nlinarith
  have := Real.neg_one_le_sin (theta3 k)
  have := Pb3_nonneg
  have := Pb3_le
  nlinarith

/-- **`|b_i| ≤ B_MAX = 0.4061` for every `i : ℤ`.** -/
theorem abs_bW3_le (i : ℤ) : |bW3 i| ≤ BMAX3 := by
  have key : ∀ k : ℕ, |bPos3 k| ≤ BMAX3 := by
    intro k
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · rw [bPos3_zero, abs_zero]; unfold BMAX3; norm_num
    · rw [abs_of_pos (bPos3_pos hk)]
      have := bPos3_le hk
      have := Pb3_le
      unfold BMAX3; linarith
  rcases le_or_gt 0 i with h | h
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le h
    rw [bW3_nat]; exact key n
  · obtain ⟨n, hn⟩ : ∃ n : ℕ, i = -(n : ℤ) := ⟨(-i).toNat, by omega⟩
    subst hn
    rw [bW3_neg_nat, abs_neg]; exact key n

/-! ## The diagonal -/

/-- `P_a = √2 log 2 (1 − log 2/log 3)`. -/
def Pa3 : ℝ := Real.sqrt 2 * Real.log 2 * (1 - Real.log 2 / Real.log 3)

/-- `C_A = 1.31`. -/
def CA3 : ℝ := 131 / 100

/-- `r_j = (4/L) β_j² (1 − e^{−β_j L})/(β_j² + c²)²` at `L = log 3`, `β_j = 2j + 5/2`. -/
def rc3 (c : ℝ) (j : ℕ) : ℝ :=
  4 / Real.log 3 * (2 * (j : ℝ) + 5 / 2) ^ 2 * (1 - Real.exp (-((2 * (j : ℝ) + 5 / 2) * Real.log 3))) /
    ((2 * (j : ℝ) + 5 / 2) ^ 2 + c ^ 2) ^ 2

lemma k0_diag3 {n : ℕ} (hn : 1 ≤ n) : k0 (Real.log 3) n n = Real.log 3 / 2 := by
  unfold k0
  rw [if_neg (by omega), if_pos rfl]
  ring

lemma poleR_diag_nonneg3 (n : ℕ) : 0 ≤ poleR (Real.log 3) n n := by
  unfold poleR
  rw [sigma_diag]
  positivity

lemma Ik_diag3 {n : ℕ} (hn : 1 ≤ n) {b : ℝ} (hb : 0 < b) :
    2 / Real.log 3 * Ik (Real.log 3) n n b =
      2 * b / (b ^ 2 + cc (Real.log 3) n ^ 2) -
      4 / Real.log 3 * b ^ 2 * (1 - Real.exp (-(b * Real.log 3))) / (b ^ 2 + cc (Real.log 3) n ^ 2) ^ 2 := by
  have hc := cc3_pos hn
  have hL := log3_pos
  unfold Ik Sf LCf
  rw [if_neg (by omega), if_pos rfl, sigma_diag]
  have hD : 0 < b ^ 2 + cc (Real.log 3) n ^ 2 := by positivity
  field_simp
  ring

/-- The prime term on the diagonal: `sP3 n/n − P_a cos θ_n`. -/
lemma prime_diag3 {n : ℕ} (hn : 1 ≤ n) :
    2 / Real.log 3 * (-(Real.sqrt 2 * Real.log 2 *
        ((F1 (Real.log 3) n n (Real.log 2) + F2 (Real.log 3) n n (Real.log 2)) / 2))) =
      sP3 n / n - Pa3 * Real.cos (theta3 n) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hL := log3_pos
  have hπ := Real.pi_pos
  have hc := cc3_pos hn
  unfold F1 F2
  rw [if_neg (by omega), if_pos rfl, sigma_diag]
  unfold sP3 Pa3 theta3
  unfold cc
  field_simp
  ring

lemma one_sub_exp_mem3 (j : ℕ) : 0 ≤ 1 - Real.exp (-((2 * (j : ℝ) + 5 / 2) * Real.log 3)) ∧
    1 - Real.exp (-((2 * (j : ℝ) + 5 / 2) * Real.log 3)) ≤ 1 := by
  have hL := log3_pos
  have hE1 : Real.exp (-((2 * (j : ℝ) + 5 / 2) * Real.log 3)) ≤ 1 := by
    rw [Real.exp_le_one_iff]; nlinarith [Nat.cast_nonneg (α := ℝ) j]
  exact ⟨by linarith, by linarith [Real.exp_pos (-((2 * (j : ℝ) + 5 / 2) * Real.log 3))]⟩

lemma rc3_nonneg (c : ℝ) (j : ℕ) : 0 ≤ rc3 c j := by
  have hL := log3_pos
  have := (one_sub_exp_mem3 j).1
  unfold rc3; positivity

lemma rc3_le (c : ℝ) (j : ℕ) : rc3 c j ≤ 4 / Real.log 3 * (1 / ((j : ℝ) + 1) ^ 2) := by
  have hL := log3_pos
  obtain ⟨hE0, hE1⟩ := one_sub_exp_mem3 j
  have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  unfold rc3
  set β := 2 * (j : ℝ) + 5 / 2 with hβ
  set E := 1 - Real.exp (-(β * Real.log 3))
  have hjb : (j : ℝ) + 1 ≤ β := by rw [hβ]; linarith
  have h1 : (0 : ℝ) < (j : ℝ) + 1 := by positivity
  have hc2 := sq_nonneg c
  have hK : (0 : ℝ) < 4 / Real.log 3 := by positivity
  have hA : β ^ 2 * E * ((j : ℝ) + 1) ^ 2 ≤ (β ^ 2 + c ^ 2) ^ 2 := by
    have s1 : ((j : ℝ) + 1) ^ 2 ≤ β ^ 2 := by nlinarith
    have s2 : β ^ 2 * E * ((j : ℝ) + 1) ^ 2 ≤ β ^ 2 * 1 * β ^ 2 := by
      apply mul_le_mul (mul_le_mul_of_nonneg_left hE1 (sq_nonneg _)) s1 (sq_nonneg _)
      positivity
    nlinarith [mul_nonneg hc2 (sq_nonneg β), mul_nonneg hc2 hc2]
  rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
  have := mul_le_mul_of_nonneg_left hA hK.le
  nlinarith [this]

lemma summable_rc3 (c : ℝ) : Summable (rc3 c) :=
  Summable.of_nonneg_of_le (rc3_nonneg c) (rc3_le c) (summable_inv_sq.mul_left _)

/-- **`a_n` on the diagonal, split** (x = 3). -/
theorem aW3_eq {n : ℕ} (hn : 1 ≤ n) :
    aW3 n = 2 / Real.log 3 * poleR (Real.log 3) n n - Real.eulerMascheroniConstant - Real.log π
      - 2 / Real.log 3 * Ik (Real.log 3) n n (1 / 2)
      + ∑' j : ℕ, (tc (cc (Real.log 3) n) j + rc3 (cc (Real.log 3) n) j)
      + (sP3 n / n - Pa3 * Real.cos (theta3 n)) - bPos3 n / n := by
  have hL := log3_pos
  have hn0 : (n : ℤ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hterm : ∀ j : ℕ, 2 / Real.log 3 * (k0 (Real.log 3) n n / ((j : ℝ) + 1) -
      Ik (Real.log 3) n n (2 * j + 5 / 2)) = tc (cc (Real.log 3) n) j + rc3 (cc (Real.log 3) n) j := by
    intro j
    rw [mul_sub, Ik_diag3 hn (by positivity), k0_diag3 hn]
    unfold tc gc rc3
    have : (0 : ℝ) < (j : ℝ) + 1 := by positivity
    field_simp
    ring
  have hsum : 2 / Real.log 3 * ∑' j : ℕ, (k0 (Real.log 3) n n / ((j : ℝ) + 1) -
      Ik (Real.log 3) n n (2 * j + 5 / 2)) = ∑' j : ℕ, (tc (cc (Real.log 3) n) j + rc3 (cc (Real.log 3) n) j) := by
    rw [← tsum_mul_left]; exact tsum_congr hterm
  have hB : 2 / Real.log 3 * Bclosed3 n n = 2 / Real.log 3 * poleR (Real.log 3) n n +
      2 / Real.log 3 * (-(Real.sqrt 2 * Real.log 2 *
        ((F1 (Real.log 3) n n (Real.log 2) + F2 (Real.log 3) n n (Real.log 2)) / 2))) +
      2 / Real.log 3 * ((-Real.eulerMascheroniConstant - Real.log π) * k0 (Real.log 3) n n) -
      2 / Real.log 3 * Ik (Real.log 3) n n (1 / 2) +
      2 / Real.log 3 * ∑' j : ℕ, (k0 (Real.log 3) n n / ((j : ℝ) + 1) - Ik (Real.log 3) n n (2 * j + 5 / 2)) := by
    unfold Bclosed3; ring
  have hk : 2 / Real.log 3 * ((-Real.eulerMascheroniConstant - Real.log π) * k0 (Real.log 3) n n) =
      -Real.eulerMascheroniConstant - Real.log π := by
    rw [k0_diag3 hn]; field_simp
  unfold aW3
  rw [if_neg hn0, Int.natAbs_natCast, hB, hsum, hk, prime_diag3 hn]
  ring

lemma log_cc3 {n : ℕ} (hn : 1 ≤ n) :
    Real.log (cc (Real.log 3) n) = Real.log 2 + Real.log π - Real.log (Real.log 3) + Real.log n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hL := log3_pos
  rw [cc3_eq, Real.log_mul (by positivity) hn'.ne', Real.log_div (by positivity) hL.ne',
    Real.log_mul (by norm_num) Real.pi_pos.ne']

/-- **Diagonal lower bound at x = 3, every `n ≥ 1`, no hypothesis**:
`a_n ≥ log n − log log 3 − P_a cos θ_n − (21/25)/n`. -/
theorem diag_lower3 {n : ℕ} (hn : 1 ≤ n) :
    Real.log n - Real.log (Real.log 3) - Pa3 * Real.cos (theta3 n) - 21 / 25 / n ≤ aW3 n := by
  set c := cc (Real.log 3) n with hcdef
  have hc : 0 < c := cc3_pos hn
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hL := log3_pos
  have hL1 := log3_lt
  have hπ := Real.pi_pos
  have hπ3 := Real.pi_gt_three
  rw [aW3_eq hn]
  have hT := tsum_tc_ge hc
  have hS : ∑' j, (tc c j + rc3 c j) = ∑' j, tc c j + ∑' j, rc3 c j :=
    (summable_tc c).tsum_add (summable_rc3 c)
  have hR : 0 ≤ ∑' j, rc3 c j := tsum_nonneg (rc3_nonneg c)
  have hP : 0 ≤ 2 / Real.log 3 * poleR (Real.log 3) n n := mul_nonneg (by positivity) (poleR_diag_nonneg3 n)
  have hI : 2 / Real.log 3 * Ik (Real.log 3) n n (1 / 2) ≤ 1 / c ^ 2 := by
    rw [Ik_diag3 hn (by norm_num)]
    have hE : 0 ≤ 1 - Real.exp (-(1 / 2 * Real.log 3)) := by
      have : Real.exp (-(1 / 2 * Real.log 3)) ≤ 1 := by rw [Real.exp_le_one_iff]; linarith
      linarith
    have h0 : 0 ≤ 4 / Real.log 3 * (1 / 2) ^ 2 * (1 - Real.exp (-(1 / 2 * Real.log 3))) /
        ((1 / 2) ^ 2 + c ^ 2) ^ 2 := by positivity
    have h1 : 2 * (1 / 2) / ((1 / 2 : ℝ) ^ 2 + c ^ 2) ≤ 1 / c ^ 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
    linarith
  -- b_n − sP3 n ≤ 1/4
  have hb : -(1 / 4 / n) ≤ sP3 n / n - bPos3 n / n := by
    have := rb3_nonpos hn
    rw [← sub_div, ← neg_div]
    exact div_le_div_of_nonneg_right (by linarith) hn0.le
  have hlc := log_cc3 hn
  have hpc : π / c = Real.log 3 / 2 / n := by rw [hcdef, cc3_eq]; field_simp
  have hpc' : π / c ≤ 55 / 100 / n := by rw [hpc]; exact div_le_div_of_nonneg_right (by linarith) hn0.le
  have hc2 : 1 / c ^ 2 ≤ 4 / 100 / n := by
    rw [hcdef, cc3_eq, div_le_div_iff₀ (by positivity) hn0]
    have hπ2 : 9 < π ^ 2 := pi_sq_gt
    have : (2 * π / Real.log 3 * n) ^ 2 = 4 * π ^ 2 * n ^ 2 / Real.log 3 ^ 2 := by
      field_simp; norm_num
    rw [this, mul_div_assoc', le_div_iff₀ (by positivity)]
    have hL2 : Real.log 3 ^ 2 ≤ 121 / 100 := by nlinarith
    have q1 : (n : ℝ) * Real.log 3 ^ 2 ≤ n * (121 / 100) := mul_le_mul_of_nonneg_left hL2 hn0.le
    have q2 : (n : ℝ) ≤ n ^ 2 := by nlinarith
    have q3 : 9 * (n : ℝ) ^ 2 ≤ π ^ 2 * n ^ 2 := mul_le_mul_of_nonneg_right hπ2.le (sq_nonneg _)
    nlinarith
  have e : 21 / 25 / (n : ℝ) = 55 / 100 / n + 4 / 100 / n + 1 / 4 / n := by ring
  rw [hS]
  linarith

lemma Pa3_nonneg : 0 ≤ Pa3 := by
  unfold Pa3
  have hL := log3_pos
  have h2 := WeilCvS.log2_pos
  have : Real.log 2 / Real.log 3 ≤ 1 := by
    rw [div_le_one hL]; exact Real.log_le_log (by norm_num) (by norm_num)
  have : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have : 0 ≤ 1 - Real.log 2 / Real.log 3 := by linarith
  positivity

lemma Pa3_le : Pa3 ≤ 3619 / 10000 := by
  obtain ⟨_, s2⟩ := sqrt2_bounds
  have l2 := Real.log_two_lt_d9
  have l2' := Real.log_two_gt_d9
  have l0 := WeilCvS.log2_pos
  have l3 := log3_lt
  have hL := log3_pos
  unfold Pa3
  have hq : (63087 / 100000 : ℝ) ≤ Real.log 2 / Real.log 3 := by
    rw [le_div_iff₀ hL]; nlinarith
  have hs0 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have hsl : Real.sqrt 2 * Real.log 2 ≤ 1.41421357 * 0.6931471808 :=
    mul_le_mul s2.le l2.le l0.le (by norm_num)
  have hq1 : 1 - Real.log 2 / Real.log 3 ≤ 36913 / 100000 := by linarith
  have hq0 : 0 ≤ 1 - Real.log 2 / Real.log 3 := by
    have : Real.log 2 / Real.log 3 ≤ 1 := by
      rw [div_le_one hL]; exact Real.log_le_log (by norm_num) (by norm_num)
    linarith
  have := mul_le_mul hsl hq1 hq0 (by norm_num : (0 : ℝ) ≤ 1.41421357 * 0.6931471808)
  linarith

/-- `a_n ≥ log n − (log log 3 + P_a) − (21/25)/n`, every `n ≥ 1` (the DiagLower shape). -/
theorem diag_lower3_flat {n : ℕ} (hn : 1 ≤ n) :
    Real.log n - (Real.log (Real.log 3) + Pa3) - 21 / 25 / n ≤ aW3 n := by
  have h := diag_lower3 hn
  have := Real.cos_le_one (theta3 n)
  have := Pa3_nonneg
  nlinarith

/-- **`a_n ≥ log n − C_A`, `C_A = 1.31`, every `n ≥ 1`.** -/
theorem diag_lower3_CA {n : ℕ} (hn : 1 ≤ n) : Real.log n - CA3 ≤ aW3 n := by
  have h := diag_lower3_flat hn
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h21 : 21 / 25 / (n : ℝ) ≤ 21 / 25 := by rw [div_le_iff₀ (by linarith)]; nlinarith
  have hll : Real.log (Real.log 3) ≤ Real.log 3 - 1 := Real.log_le_sub_one_of_pos log3_pos
  have := log3_lt
  have := Pa3_le
  unfold CA3
  linarith

/-! ## E1 at x = 3 as a named Prop -/

/-- **X3_E1 in Lean (named Prop)**: over `bW3`, `aW3`, every `n ≥ 1`: `|b_n − 1/4 − P_b sin θ_n| ≤ E/n`,
`|b_i| ≤ B` for every `i : ℤ`, and `a_n ≥ log n − C`. -/
def E1X3 (E B C : ℝ) : Prop :=
  (∀ n : ℕ, 1 ≤ n → |bW3 n - 1 / 4 - Pb3 * Real.sin (theta3 n)| ≤ E / n) ∧
  (∀ i : ℤ, |bW3 i| ≤ B) ∧
  (∀ n : ℕ, 1 ≤ n → Real.log n - C ≤ aW3 n)

/-- **X3_E1 for Connes's x = 3 matrix, no hypothesis**: `E_b = 1/125`, `B_MAX = 0.4061`, `C_A = 1.31`. -/
theorem entryBoundsX3 : E1X3 Eb3 BMAX3 CA3 :=
  ⟨fun n hn => by rw [bW3_nat]; exact rb3_bound hn, abs_bW3_le, fun n hn => diag_lower3_CA hn⟩

end ConnesCvS.EntryBoundsX3
