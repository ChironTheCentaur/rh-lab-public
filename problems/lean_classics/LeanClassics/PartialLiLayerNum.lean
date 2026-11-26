import LeanClassics.PartialLiWindowLayer
import LeanClassics.PartialLiSharpNumeric
import LeanClassics.PartialLiCountNumeric

/-!
Partial Li, P3 rung D (D2b): numeric helpers for the generated layered cells (PartialLiCellsWindowFKS.lean,
generator problems/partial_li/window/gen_cells_d.py, model model_d.py).

* `layerW_le_of`: layerW a b N t ≤ E − El from exp(b x) ≤ E and El ≤ exp(a x) (φ(y) − φ(z) ≤ eʸ − eᶻ, z ≤ y).
* `layerBound_le`: with U j 0 = 0 and U j nondecreasing, layerBound ≤ Σ_{k<L} Wu_k (U j (k+1) − U j k) for any
  upper bounds Wu_k of the layer weight at the cell ends (summation by parts undone, `abel_range`).
* `integral_tail_kappa`: hB1 of the criterion, from `tail_num` at the last layer cell a.
* `fks_term_le`: the FKS row value c₁ b^p (log b)^q + c₂ (log b)² ≤ c₁ Ep Eq + c₂ Lb² from log b ≤ Lb,
  log Lb ≤ ℓ, exp(p Lb) ≤ Ep, exp(q ℓ) ≤ Eq.
-/

open Real MeasureTheory intervalIntegral Set

noncomputable section

namespace LeanClassics.PartialLi

open LeanClassics.Li LeanClassics.ZeroSum

theorem layerW_le_of {a b N t E El : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hN : 0 ≤ N)
    (hE : Real.exp (b * (N / (2 * t ^ 2))) ≤ E) (hEl : El ≤ Real.exp (a * (N / (2 * t ^ 2)))) :
    layerW a b N t ≤ E - El := by
  unfold layerW phi
  have hx : 0 ≤ N / (2 * t ^ 2) := div_nonneg hN (by positivity)
  have h1 : Real.exp (-(b * (N / (2 * t ^ 2)))) ≤ Real.exp (-(a * (N / (2 * t ^ 2)))) :=
    Real.exp_le_exp.2 (by nlinarith [mul_le_mul_of_nonneg_right hab hx])
  linarith

theorem layerBound_le (κ : ℕ → ℝ) (U : ℕ → ℕ → ℝ) (a : ℕ → ℝ) (N : ℝ) (L j : ℕ) (Wu : ℕ → ℝ)
    (hU0 : U j 0 = 0) (hUm : ∀ k < L, U j k ≤ U j (k + 1))
    (hW : ∀ k < L, layerW (κ j) (κ (j + 1)) N (a k) ≤ Wu k) :
    layerBound κ U a N L j ≤ ∑ k ∈ Finset.range L, Wu k * (U j (k + 1) - U j k) := by
  have hid := abel_range (fun k => layerW (κ j) (κ (j + 1)) N (a k)) (U j) L
  rw [hU0, mul_zero, sub_zero] at hid
  have hlb : layerBound κ U a N L j =
      ∑ k ∈ Finset.range L, layerW (κ j) (κ (j + 1)) N (a k) * (U j (k + 1) - U j k) := by
    unfold layerBound; rw [hid]
  rw [hlb]
  refine Finset.sum_le_sum fun k hk => ?_
  have hk' := Finset.mem_range.1 hk
  exact mul_le_mul_of_nonneg_right (hW k hk') (sub_nonneg.2 (hUm k hk'))

/-- hB1 of `liCoeff_pos_of_RH_upTo_genWL` from `tail_num`: beyond the last layer cell a ≥ T₀ ≥ Tpl. -/
theorem integral_tail_kappa {κ M a R T0 E La : ℝ} {N : ℕ} (hk0 : 0 ≤ κ) (hM : κ * (N : ℝ) ≤ M) (hM0 : 0 < M)
    (hT0 : Tpl ≤ T0) (hTa : T0 ≤ a) (haR : a ≤ R) (hLa : Real.log a ≤ La)
    (hE : Real.exp (M / (2 * a ^ 2)) ≤ E) :
    ∫ t in a..R, phi (κ * (N : ℝ) / (2 * t ^ 2)) * ufG 110 t ≤
      (1 + 2 * (110 - 2 / 5) / T0) * (E * (M ^ 2 / 4) *
        (2 * ((1 / (2 * 3.141592)) * (a ^ 3)⁻¹ * ((La - 1.8) / 3 + 1 / 9) + 1 / 10 * (a ^ 4)⁻¹))) := by
  have hpi0 := Real.pi_gt_d6
  have hpTpl : (0 : ℝ) < Tpl := by unfold Tpl; norm_num
  have hT0p : 0 < T0 := lt_of_lt_of_le hpTpl hT0
  have ha0 : 0 < a := lt_of_lt_of_le hT0p hTa
  have h2pi : 2 * π ≤ a := by
    have : (2 * π : ℝ) ≤ Tpl := by unfold Tpl; linarith [Real.pi_lt_d6]
    linarith
  set k := 2 * (110 - 2 / 5) / T0 with hkdef
  have hk : 0 ≤ k := by positivity
  have hpt : ∀ t ∈ Icc a R, phi (κ * (N : ℝ) / (2 * t ^ 2)) * ufG 110 t ≤
      (1 + k) * (phi (M / (2 * t ^ 2)) * uf t) := by
    intro t ht
    have ht0 : 0 < t := by linarith [ht.1]
    have hu := one_le_uf (hT0.trans (hTa.trans ht.1))
    have hinv : t⁻¹ ≤ T0⁻¹ := inv_anti₀ hT0p (hTa.trans ht.1)
    have hg : ufG 110 t ≤ (1 + k) * uf t := by
      rw [ufG_eq]
      have : 2 * (110 - 2 / 5) * t⁻¹ ≤ k * uf t := by
        calc 2 * (110 - 2 / 5) * t⁻¹ ≤ 2 * (110 - 2 / 5) * T0⁻¹ := by gcongr
          _ = k * 1 := by rw [hkdef]; ring
          _ ≤ k * uf t := by gcongr
      linarith
    have hug : 0 ≤ ufG 110 t := by
      rw [ufG_eq]
      have : 0 ≤ 2 * (110 - 2 / 5) * t⁻¹ := by positivity
      linarith
    have hx0 : 0 ≤ κ * (N : ℝ) / (2 * t ^ 2) := by positivity
    have hx : κ * (N : ℝ) / (2 * t ^ 2) ≤ M / (2 * t ^ 2) := div_le_div_of_nonneg_right hM (by positivity)
    have hp := phi_nonneg (M / (2 * t ^ 2))
    calc phi (κ * (N : ℝ) / (2 * t ^ 2)) * ufG 110 t
        ≤ phi (M / (2 * t ^ 2)) * ufG 110 t := mul_le_mul_of_nonneg_right (phi_mono hx0 hx) hug
      _ ≤ phi (M / (2 * t ^ 2)) * ((1 + k) * uf t) := by gcongr
      _ = (1 + k) * (phi (M / (2 * t ^ 2)) * uf t) := by ring
  have hint1 : IntervalIntegrable (fun t => phi (κ * (N : ℝ) / (2 * t ^ 2)) * ufG 110 t) volume a R :=
    ((continuousOn_Gphi _ ha0).mul (continuousOn_ufG 110 ha0)).intervalIntegrable_of_Icc haR
  have hint2 : IntervalIntegrable (fun t => (1 + k) * (phi (M / (2 * t ^ 2)) * uf t)) volume a R :=
    (ii_Gu ha0 haR).const_mul _
  refine (integral_mono_on haR hint1 hint2 hpt).trans ?_
  rw [intervalIntegral.integral_const_mul]
  refine mul_le_mul_of_nonneg_left ?_ (by linarith)
  exact tail_num hM0 h2pi haR hLa log_two_pi_ge_sharp hpi0.le (by norm_num) hE

/-- One FKS row value at a height b, bounded by rationals. -/
theorem fks_term_le {c1 c2 σ b Lb ℓ Ep Eq : ℝ} (hc1 : 0 ≤ c1) (hc2 : 0 ≤ c2) (hσ : σ ≤ 1) (hσ2 : σ ≤ 5 / 2)
    (hb : Real.exp 1 ≤ b) (hLb : Real.log b ≤ Lb) (hℓ : Real.log Lb ≤ ℓ)
    (hEp : Real.exp (8 / 3 * (1 - σ) * Lb) ≤ Ep) (hEq : Real.exp ((5 - 2 * σ) * ℓ) ≤ Eq) :
    c1 * b ^ (8 / 3 * (1 - σ)) * Real.log b ^ (5 - 2 * σ) + c2 * Real.log b ^ (2 : ℝ) ≤
      c1 * Ep * Eq + c2 * Lb ^ 2 := by
  have hb0 : 0 < b := lt_of_lt_of_le (Real.exp_pos 1) hb
  have hlb1 : 1 ≤ Real.log b := by rw [Real.le_log_iff_exp_le hb0]; exact hb
  have hlb0 : 0 < Real.log b := by linarith
  have hLb0 : 0 < Lb := by linarith
  have hp : 0 ≤ 8 / 3 * (1 - σ) := by nlinarith
  have hq : 0 ≤ 5 - 2 * σ := by linarith
  have h1 : b ^ (8 / 3 * (1 - σ)) ≤ Ep := by
    rw [Real.rpow_def_of_pos hb0]
    refine le_trans (Real.exp_le_exp.2 ?_) (by rwa [mul_comm] at hEp)
    exact mul_le_mul_of_nonneg_right hLb hp
  have h2 : Real.log b ^ (5 - 2 * σ) ≤ Eq := by
    rw [Real.rpow_def_of_pos hlb0]
    refine le_trans (Real.exp_le_exp.2 ?_) (by rwa [mul_comm] at hEq)
    have : Real.log (Real.log b) ≤ ℓ := (Real.log_le_log hlb0 hLb).trans hℓ
    exact mul_le_mul_of_nonneg_right this hq
  have h3 : Real.log b ^ (2 : ℝ) ≤ Lb ^ 2 := by
    rw [Real.rpow_two]; exact pow_le_pow_left₀ hlb0.le hLb 2
  have e1 : 0 ≤ b ^ (8 / 3 * (1 - σ)) := Real.rpow_nonneg hb0.le _
  have e2 : 0 ≤ Real.log b ^ (5 - 2 * σ) := Real.rpow_nonneg hlb0.le _
  have hEp0 : 0 ≤ Ep := le_trans e1 h1
  have := mul_le_mul h1 h2 e2 hEp0
  have h4 : c1 * (b ^ (8 / 3 * (1 - σ)) * Real.log b ^ (5 - 2 * σ)) ≤ c1 * (Ep * Eq) :=
    mul_le_mul_of_nonneg_left this hc1
  have h5 := mul_le_mul_of_nonneg_left h3 hc2
  nlinarith

end LeanClassics.PartialLi
