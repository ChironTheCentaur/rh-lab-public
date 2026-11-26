import LeanClassics.IdonealCoverAtoms
import LeanClassics.IdonealCoverZeta

/-!
# Idoneal E4a, part 3: the four ζ enclosures at s = 13/12 and 13/6

From `IdonealCoverZeta` with `N = 10` (E4_BUDGET.md), the finite sums written as `exp(−s log n)` and closed by
LeanCert (`trust := kernel`, no `native_decide`):

* `zeta_thirteen_twelfths_le`, `zeta_thirteen_twelfths_ge` : `Atoms.Z1lo ≤ ζ(13/12) ≤ Atoms.Z1hi`
* `tsum_log_thirteen_twelfths_le` : `−ζ'(13/12) = ∑ log n · n^{−13/12} ≤ Atoms.ZDhi`
* `zeta_thirteen_sixths_ge` : `Atoms.Z2lo ≤ ζ(13/6)`
* `neg_logDeriv_zeta_thirteen_twelfths_le` : `−ζ'/ζ(13/12) ≤ Atoms.ZDhi / Atoms.Z1lo`

The constants are rationals generated with the term lemmas in `IdonealCoverAtoms` (gen_numeric.py; values there).
-/

open Real

noncomputable section

namespace LeanClassics.IdonealCover

theorem tsum_thirteen_twelfths_le : ∑' n : ℕ, (n : ℝ) ^ (-(13 / 12 : ℝ)) ≤ (Atoms.Z1hi : ℝ) := by
  refine (tsum_rpow_le (s := 13 / 12) (by norm_num) (N := 10) (by norm_num)).trans ?_
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one,
    zero_add]
  rw [Real.zero_rpow (by norm_num), Real.one_rpow]
  simp (disch := norm_num) only [Real.rpow_def_of_pos]
  rw [Atoms.Z1hi]; push_cast
  simp only [show (13 / 12 : ℝ) - 1 = 1 / 12 by norm_num]
  linarith [Atoms.e1_2_le, Atoms.e1_3_le, Atoms.e1_4_le, Atoms.e1_5_le, Atoms.e1_6_le, Atoms.e1_7_le, Atoms.e1_8_le, Atoms.e1_9_le, Atoms.e1_10_le, Atoms.x10_le]

theorem tsum_thirteen_twelfths_ge : (Atoms.Z1lo : ℝ) ≤ ∑' n : ℕ, (n : ℝ) ^ (-(13 / 12 : ℝ)) := by
  refine le_trans ?_ (le_tsum_rpow (s := 13 / 12) (by norm_num) 10)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one,
    zero_add]
  rw [Real.zero_rpow (by norm_num), Real.one_rpow]
  simp (disch := norm_num) only [Real.rpow_def_of_pos]
  rw [Atoms.Z1lo]; push_cast
  simp only [show (13 / 12 : ℝ) - 1 = 1 / 12 by norm_num]
  linarith [Atoms.e1_2_ge, Atoms.e1_3_ge, Atoms.e1_4_ge, Atoms.e1_5_ge, Atoms.e1_6_ge, Atoms.e1_7_ge, Atoms.e1_8_ge, Atoms.e1_9_ge, Atoms.e1_10_ge, Atoms.x11_ge]

theorem tsum_log_thirteen_twelfths_le :
    ∑' n : ℕ, Real.log n * (n : ℝ) ^ (-(13 / 12 : ℝ)) ≤ (Atoms.ZDhi : ℝ) := by
  refine (tsum_log_rpow_le (s := 13 / 12) (by norm_num) (N := 10) (by norm_num)).trans ?_
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one,
    zero_add]
  simp (disch := norm_num) only [Real.rpow_def_of_pos]
  simp only [Real.log_zero, zero_mul, Real.log_one]
  have hx := Atoms.x10_le
  have hl := Atoms.lg10_le
  have hprod : Real.exp (Real.log 10 * (1 - 13 / 12)) * Real.log 10 ≤
      0.8254042 * 2.3025851 :=
    mul_le_mul hx hl (Real.log_nonneg (by norm_num)) (by norm_num)
  rw [Atoms.ZDhi]; push_cast
  rw [show (13 / 12 : ℝ) - 1 = 1 / 12 by norm_num]
  nlinarith [Atoms.l1_2_le, Atoms.l1_3_le, Atoms.l1_4_le, Atoms.l1_5_le, Atoms.l1_6_le, Atoms.l1_7_le, Atoms.l1_8_le, Atoms.l1_9_le, Atoms.l1_10_le, hx, hprod, Real.exp_pos (Real.log 10 * (1 - 13 / 12))]

theorem tsum_thirteen_sixths_ge : (Atoms.Z2lo : ℝ) ≤ ∑' n : ℕ, (n : ℝ) ^ (-(13 / 6 : ℝ)) := by
  refine le_trans ?_ (le_tsum_rpow (s := 13 / 6) (by norm_num) 10)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one,
    zero_add]
  rw [Real.zero_rpow (by norm_num), Real.one_rpow]
  simp (disch := norm_num) only [Real.rpow_def_of_pos]
  rw [Atoms.Z2lo]; push_cast
  simp only [show (13 / 6 : ℝ) - 1 = 7 / 6 by norm_num]
  linarith [Atoms.e2_2_ge, Atoms.e2_3_ge, Atoms.e2_4_ge, Atoms.e2_5_ge, Atoms.e2_6_ge, Atoms.e2_7_ge, Atoms.e2_8_ge, Atoms.e2_9_ge, Atoms.e2_10_ge, Atoms.y11_ge]

theorem zeta_thirteen_twelfths_le : (riemannZeta ((13 / 12 : ℝ) : ℂ)).re ≤ (Atoms.Z1hi : ℝ) := by
  rw [zeta_ofReal_eq_tsum (by norm_num), Complex.ofReal_re]; exact tsum_thirteen_twelfths_le

theorem zeta_thirteen_twelfths_ge : (Atoms.Z1lo : ℝ) ≤ (riemannZeta ((13 / 12 : ℝ) : ℂ)).re := by
  rw [zeta_ofReal_eq_tsum (by norm_num), Complex.ofReal_re]; exact tsum_thirteen_twelfths_ge

theorem zeta_thirteen_sixths_ge : (Atoms.Z2lo : ℝ) ≤ (riemannZeta ((13 / 6 : ℝ) : ℂ)).re := by
  rw [zeta_ofReal_eq_tsum (by norm_num), Complex.ofReal_re]; exact tsum_thirteen_sixths_ge

theorem neg_logDeriv_zeta_thirteen_twelfths_le :
    (-(logDeriv riemannZeta ((13 / 12 : ℝ) : ℂ))).re ≤ (Atoms.ZDhi : ℝ) / (Atoms.Z1lo : ℝ) := by
  have hz := zeta_ofReal_eq_tsum (s := 13 / 12) (by norm_num)
  have hd := deriv_zeta_ofReal_eq (s := 13 / 12) (by norm_num)
  set A := ∑' n : ℕ, (n : ℝ) ^ (-(13 / 12 : ℝ))
  set B := ∑' n : ℕ, Real.log n * (n : ℝ) ^ (-(13 / 12 : ℝ))
  have hA : (Atoms.Z1lo : ℝ) ≤ A := tsum_thirteen_twelfths_ge
  have hB : B ≤ (Atoms.ZDhi : ℝ) := tsum_log_thirteen_twelfths_le
  have hB0 : 0 ≤ B := tsum_nonneg fun n => mul_nonneg (Real.log_natCast_nonneg n) (Real.rpow_nonneg (Nat.cast_nonneg n) _)
  rw [logDeriv_apply, hz, hd, neg_div, neg_neg, ← Complex.ofReal_div, Complex.ofReal_re]
  have hZ : (0 : ℝ) < (Atoms.Z1lo : ℝ) := by rw [Atoms.Z1lo]; norm_num
  have hApos : (0 : ℝ) < A := by linarith
  have hD : (0 : ℝ) ≤ (Atoms.ZDhi : ℝ) := hB0.trans hB
  calc B / A ≤ (Atoms.ZDhi : ℝ) / A := by gcongr
    _ ≤ (Atoms.ZDhi : ℝ) / (Atoms.Z1lo : ℝ) := by gcongr

end LeanClassics.IdonealCover
