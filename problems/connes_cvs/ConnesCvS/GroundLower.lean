import ConnesCvS.OddRowsHi
import ConnesCvS.WindowShape

/-!
# Lean rung W-2: the ground eigenvalue of Connes's x = 2 form is at least `−1/50`, every `N`

`WeilGround.weil_ground_exists` gives, at every truncation `N`, an even ground state `ξ` of Connes's x = 2 form with
eigenvalue `μ` (`WeilCvS.WeilEig N ξ μ`), and `OddRowTest.ground_lt_fiftieth` bounds `μ < 1/50`. The window-weight
certificate (W_PLAN.md, rungs W-5/W-6) needs a LOWER bound `μ ≥ m` with `m ≥ −0.05`. This file proves `m = −1/50`
for every `N ≥ 1`, with no hypothesis.

Route (not Temple + interlacing; a Schur-type split of the quadratic form, entries only, no spectral theory). With
`F(u, v) = Bq₀₀ u² + 2u Σ_{k=1}^N Bq₀ₖ vₖ + Σ_{j,k=1}^N Bq_jk v_j v_k` (the form of `WeilEig` in `u = ξ₀/2`,
`v_k = ξ_k`, norm `2u² + Σ vₖ²`), write `s = v₁`, `z = (v_k)_{k=2..N}`, `c_k = Bq₀ₖ u + Bq₁ₖ s`:

* **Row test on the even block without indices 0, 1** (`quadE`): `Σ_{j,k ≥ 2} Bq_jk z_j z_k ≥ (4/5) |z|²`, weights
  `1/k`. Rows `j ≤ 20`: rational check `rowsE_spec` (entry boxes `2^-21`, tail `k > 20` from Lemma A and the
  telescoping `T_j` of `OddRowsLow`). Rows `j > 20`: `|Bq_jk| ≤ 1/(2(j+k)) + (1/5)/|j² − k²|` (Lemma A), the sums
  `p1`, `p3` of `OddRowsHi`, and `Bq_jj = a_j + b_j/j ≥ log j + 0.3665 − 0.7/j` (`DiagLower`).
* **Cross terms:** `2 c_k z_k ≥ −c_k²/δ − δ z_k²`, `δ = 4/5 + 1/50`.
* **`Σ c_k²`:** `k ≤ 20` from the boxes (rational Gram sums `A2`, `AB`, `B2`, split `(1 + 1/20)`); `k > 20` from
  `c_k = (u + s)/(2k) + O(1/k²)` (Lemma A) and `Σ_{k > 20} 1/(k(k − 1)) ≤ 1/20`.
* **A 2×2 rational check** in `(u, s)` (`two_spec`, kernel `decide`).

| Lean name | statement |
|---|---|
| `quad_ge_rows` | the weighted row test for any symmetric `M` on any finset of `ℤ` |
| `Bq_off`, `Bq_diag` | `Bq j k = 2(j b_j − k b_k)/(j² − k²)` (`j ≠ k ≥ 1`), `Bq j j = a_j + b_j/j` |
| `rowsE_spec` | rows `j = 2..20`: the rational row check (`decide +kernel`) |
| `rowE_low`, `rowE_hi` | every row `j ∈ {2..N}` of every `N`: `Σ_{k≠j} |Bq_jk|/k ≤ (Bq_jj − 4/5)/j` |
| **`quadE`** | every `N`: `(4/5) Σ_{k=2}^N z_k² ≤ Σ_{j,k=2}^N Bq_jk z_j z_k` |
| `two_spec` | the 2×2 rational check (`decide +kernel`) |
| **`form_ge`** | every `N ≥ 1`, every `u, v`: `−(1/50)(2u² + Σ_{k=1}^N v_k²) ≤ F(u, v)` |
| **`weilEig_ge`** | every `N ≥ 1`: `WeilEig N ξ μ`, `ξ` even, `ξ ≠ 0` on `{−N..N}` ⟹ `−1/50 ≤ μ` |
| **`I_neg_ground_weil_m`** | `WindowShape.I_neg_ground_weil_shapes` with `−1/50 ≤ μ < 1/50` exported |

Float design (not a certificate): project folder connes-w23-2026-11-19/W2/ (`s1.py`..`s5.py`, `exact.py`): with every
bound used here the best `m` is about `−0.0095`; the smallest row margin is `0.090` (diagonal units) at `j = 2`.
No `sorry`, no new axiom.
-/

open Real Finset

noncomputable section

namespace ConnesCvS.GroundLower

open WindowSign WeilCvS WeilGround EveryNX2 OddRowTest OddRowsLow OddRowsHi

/-- The lower bound `m` on the ground eigenvalue (rung W-2). -/
def mW2 : ℝ := -1 / 50

/-! ## 1. The weighted row test, any symmetric matrix -/

/-- **The row test.** `M` symmetric on `S`, `w > 0` and `Σ_{k ≠ j} |M_jk| w_k ≤ (M_jj − c) w_j` for every row give
`xᵀ M x ≥ c |x|²` on `S`. -/
theorem quad_ge_rows {S : Finset ℤ} {M : ℤ → ℤ → ℝ} {w : ℤ → ℝ} {c : ℝ}
    (hsym : ∀ j ∈ S, ∀ k ∈ S, M j k = M k j) (hw : ∀ j ∈ S, 0 < w j)
    (hrow : ∀ j ∈ S, ∑ k ∈ S.erase j, |M j k| * w k ≤ (M j j - c) * w j) (x : ℤ → ℝ) :
    c * ∑ j ∈ S, x j ^ 2 ≤ ∑ j ∈ S, ∑ k ∈ S, M j k * x j * x k := by
  set T : ℤ → ℤ → ℝ := fun j k => if k = j then 0 else |M j k| * (w k / w j * x j ^ 2 + w j / w k * x k ^ 2) / 2
    with hT
  have hpair : ∀ j ∈ S, ∀ k ∈ S, (if k = j then M j j * x j ^ 2 else 0) - T j k ≤ M j k * x j * x k := by
    intro j hj k hk
    by_cases hkj : k = j
    · subst hkj; simp only [hT, if_pos rfl, sub_zero, if_true]; exact le_of_eq (by ring)
    · simp only [hT, if_neg hkj, zero_sub]
      have hr : 0 < w k / w j := div_pos (hw k hk) (hw j hj)
      have h1 := abs_mul_le_weighted (u := x j) (v := x k) hr
      have e : x k ^ 2 / (w k / w j) = w j / w k * x k ^ 2 := by
        have := (hw k hk).ne'; have := (hw j hj).ne'; field_simp
      rw [e] at h1
      have h2 : -(|M j k| * |x j * x k|) ≤ M j k * x j * x k := by
        rw [mul_assoc]
        have := neg_abs_le (M j k * (x j * x k))
        rw [abs_mul] at this; linarith
      have h3 : |M j k| * |x j * x k| ≤ |M j k| * ((w k / w j * x j ^ 2 + w j / w k * x k ^ 2) / 2) :=
        mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
      have : |M j k| * (w k / w j * x j ^ 2 + w j / w k * x k ^ 2) / 2 =
          |M j k| * ((w k / w j * x j ^ 2 + w j / w k * x k ^ 2) / 2) := by ring
      linarith
  have hTsym : ∑ j ∈ S, ∑ k ∈ S, T j k =
      ∑ j ∈ S, ∑ k ∈ S, (if k = j then 0 else |M j k| * (w k / w j) * x j ^ 2) := by
    have hsplit : ∀ j k, T j k = (if k = j then 0 else |M j k| * (w k / w j) * x j ^ 2) / 2 +
        (if k = j then 0 else |M j k| * (w j / w k) * x k ^ 2) / 2 := by
      intro j k; simp only [hT]; split_ifs <;> ring
    simp_rw [hsplit, Finset.sum_add_distrib]
    have hswap : ∑ j ∈ S, ∑ k ∈ S, (if k = j then 0 else |M j k| * (w j / w k) * x k ^ 2) / 2 =
        ∑ j ∈ S, ∑ k ∈ S, (if k = j then 0 else |M j k| * (w k / w j) * x j ^ 2) / 2 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j hj => Finset.sum_congr rfl fun k hk => ?_
      by_cases hkj : k = j
      · subst hkj; simp
      · rw [if_neg (Ne.symm hkj), if_neg hkj, hsym k hk j hj]
    rw [hswap, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  have hrowT : ∀ j ∈ S, ∑ k ∈ S, (if k = j then 0 else |M j k| * (w k / w j) * x j ^ 2) ≤
      (M j j - c) * x j ^ 2 := by
    intro j hj
    have e : ∑ k ∈ S, (if k = j then 0 else |M j k| * (w k / w j) * x j ^ 2) =
        (∑ k ∈ S.erase j, |M j k| * w k) * (x j ^ 2 / w j) := by
      rw [← Finset.sum_erase_add S _ hj, if_pos rfl, add_zero, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [if_neg (Finset.ne_of_mem_erase hk)]
      ring
    rw [e]
    have hq : 0 ≤ x j ^ 2 / w j := div_nonneg (sq_nonneg _) (hw j hj).le
    have := mul_le_mul_of_nonneg_right (hrow j hj) hq
    have e2 : (M j j - c) * w j * (x j ^ 2 / w j) = (M j j - c) * x j ^ 2 := by
      have := (hw j hj).ne'; field_simp
    linarith
  have hdiag : ∑ j ∈ S, ∑ k ∈ S, (if k = j then M j j * x j ^ 2 else 0) = ∑ j ∈ S, M j j * x j ^ 2 := by
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.sum_ite_eq' S j]; rw [if_pos hj]
  have hlow : ∑ j ∈ S, ∑ k ∈ S, ((if k = j then M j j * x j ^ 2 else 0) - T j k) ≤
      ∑ j ∈ S, ∑ k ∈ S, M j k * x j * x k :=
    Finset.sum_le_sum fun j hj => Finset.sum_le_sum fun k hk => hpair j hj k hk
  simp_rw [Finset.sum_sub_distrib] at hlow
  rw [hdiag, hTsym] at hlow
  have hsum : ∑ j ∈ S, ∑ k ∈ S, (if k = j then 0 else |M j k| * (w k / w j) * x j ^ 2) ≤
      ∑ j ∈ S, (M j j - c) * x j ^ 2 := Finset.sum_le_sum hrowT
  have e3 : ∑ j ∈ S, (M j j - c) * x j ^ 2 = ∑ j ∈ S, M j j * x j ^ 2 - c * ∑ j ∈ S, x j ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  linarith

/-! ## 2. The entries -/

/-- `b_k/k = Bq 0 k / 2` on `ℕ`. -/
lemma bq0 {k : ℕ} (hk : 1 ≤ k) : Bq 0 k = 2 * bW k / k := by
  have h := bdiv_eq (j := (k : ℤ)) (by exact_mod_cast hk)
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  simp only [Int.toNat_natCast] at h
  push_cast at h
  field_simp at h ⊢
  linarith

/-- Lemma A on `ℕ`. -/
lemma bAn {k : ℕ} (hk : 1 ≤ k) : |bW k - 1 / 4| ≤ 1 / 20 / k := by
  have := bA (n := (k : ℤ)) (by exact_mod_cast hk)
  simpa using this

/-- `|k b_k − k/4| ≤ 1/20`. -/
lemma kb_near {k : ℕ} (hk : 1 ≤ k) : |(k : ℝ) * bW k - k / 4| ≤ 1 / 20 := by
  have h := bAn hk
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have e : (k : ℝ) * bW k - k / 4 = k * (bW k - 1 / 4) := by ring
  rw [e, abs_mul, abs_of_pos hk0]
  calc (k : ℝ) * |bW k - 1 / 4| ≤ k * (1 / 20 / k) := mul_le_mul_of_nonneg_left h hk0.le
    _ = 1 / 20 := by field_simp

/-- **Off the diagonal**: `Bq j k = 2(j b_j − k b_k)/(j² − k²)`, `j ≠ k ≥ 1`. -/
lemma Bq_off {j k : ℕ} (hj : 1 ≤ j) (hk : 1 ≤ k) (hjk : j ≠ k) :
    Bq j k = 2 * ((j : ℝ) * bW j - (k : ℝ) * bW k) / ((j : ℝ) ^ 2 - (k : ℝ) ^ 2) := by
  rw [Bq_cvs]
  have h1 : (j : ℤ) ≠ k := by exact_mod_cast hjk
  have h2 : (j : ℤ) ≠ -(k : ℤ) := by omega
  simp only [cvsMatrix, if_neg h1, if_neg h2, bW_odd]
  have hd1 : (j : ℝ) - k ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hjk)
  have hj0 : (0 : ℝ) < j := by exact_mod_cast hj
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hd2 : (j : ℝ) + k ≠ 0 := by positivity
  have hd3 : (j : ℝ) ^ 2 - (k : ℝ) ^ 2 ≠ 0 := by
    have : (j : ℝ) ^ 2 - (k : ℝ) ^ 2 = ((j : ℝ) - k) * ((j : ℝ) + k) := by ring
    rw [this]; exact mul_ne_zero hd1 hd2
  push_cast
  rw [show (j : ℝ) - -(k : ℝ) = j + k by ring]
  field_simp
  ring

/-- **The diagonal**: `Bq j j = a_j + b_j/j`, `j ≥ 1`. -/
lemma Bq_diag {j : ℕ} (hj : 1 ≤ j) : Bq j j = aW j + bW j / j := by
  rw [Bq_cvs]
  have h2 : (j : ℤ) ≠ -(j : ℤ) := by omega
  have hj0 : (0 : ℝ) < j := by exact_mod_cast hj
  simp only [cvsMatrix, if_pos rfl, if_neg h2, bW_odd]
  push_cast
  rw [show (j : ℝ) - -(j : ℝ) = 2 * j by ring]
  field_simp
  ring

/-! ## 3. Rows `j = 2..20` -/

/-- Upper bound of `|Bq j k|/k`, `j ≠ k ≤ 20`. -/
def UE (j k : ℤ) : ℚ := (|cq j.toNat k.toNat| + rq) / k

/-- **The rational row check** for `j = 2..20` (kernel `decide`): `1/20 ≤ j b_j ≤ 21/4 − 1/20` (in the box of
`Bq 0 j = 2 b_j/j`) and the `k ≤ 20` upper bounds plus the tail bound `T_j(0)/(4j)` are at most the lower bound of
`(Bq_jj − 4/5)/j`. -/
theorem rowsE_spec : ∀ j ∈ Finset.Icc (2 : ℤ) 20,
    (1 / 20 : ℚ) ≤ j ^ 2 * (cx j - rq) / 2 ∧ j ^ 2 * (cx j + rq) / 2 ≤ 21 / 4 - 1 / 20 ∧
    (∑ k ∈ (Finset.Icc (2 : ℤ) 20).erase j, UE j k) + TQ j / (4 * j) ≤ (cy j - rq - 4 / 5) / j := by
  decide +kernel

/-- The even block on `ℤ` indices. -/
def ME (j k : ℤ) : ℝ := Bq j.toNat k.toNat

/-- The weights `1/k`. -/
def wE (k : ℤ) : ℝ := 1 / k

lemma wE_pos {k : ℤ} (hk : 1 ≤ k) : 0 < wE k := by
  have : (0 : ℝ) < k := by exact_mod_cast (show (0 : ℤ) < k by omega)
  unfold wE; positivity

lemma term_E {j k : ℤ} (hj : j ∈ Finset.Icc (2 : ℤ) 20) (hk : k ∈ (Finset.Icc (2 : ℤ) 20).erase j) :
    |ME j k| * wE k ≤ (UE j k : ℝ) := by
  have hk' := Finset.mem_of_mem_erase hk
  rw [Finset.mem_Icc] at hj hk'
  have hb := Bq_box (i := j.toNat) (j := k.toNat) (by omega) (by omega)
  have hkr : (0 : ℝ) < k := by exact_mod_cast (show (0 : ℤ) < k by omega)
  have habs : |ME j k| ≤ |(cq j.toNat k.toNat : ℝ)| + 1 / 2097152 := by
    unfold ME
    have := abs_sub_abs_le_abs_sub (Bq j.toNat k.toNat) (cq j.toNat k.toNat : ℝ)
    linarith
  unfold UE wE
  push_cast
  rw [show ((rq : ℚ) : ℝ) = 1 / 2097152 by simp [rq]]
  rw [mul_one_div]
  exact div_le_div_of_nonneg_right habs hkr.le

/-- The tail entry `k > 20` of a row `j ≤ 20`: `|Bq j k|/k ≤ (1/2)/((k − j)(k + j))`. -/
lemma tail_E {j k : ℕ} (hj : 2 ≤ j) (hj20 : j ≤ 20) (hk : 21 ≤ k)
    (hlo : (1 : ℝ) / 20 ≤ j * bW j) (hhi : (j : ℝ) * bW j ≤ 21 / 4 - 1 / 20) :
    |Bq j k| * (1 / (k : ℝ)) ≤ 1 / 2 * (1 / (((k : ℝ) - j) * ((k : ℝ) + j))) := by
  have hjk : j ≠ k := by omega
  rw [Bq_off (by omega) (by omega) hjk]
  have hkr : (21 : ℝ) ≤ k := by exact_mod_cast hk
  have hjr : (j : ℝ) ≤ 20 := by exact_mod_cast hj20
  have hj2 : (2 : ℝ) ≤ j := by exact_mod_cast hj
  have hK := abs_le.mp (kb_near (show 1 ≤ k by omega))
  set t := (k : ℝ) * bW k - j * bW j with ht
  have ht0 : 0 ≤ t := by linarith
  have ht1 : t ≤ k / 4 := by linarith
  have hD : 0 < ((k : ℝ) - j) * ((k : ℝ) + j) := by nlinarith
  have e : 2 * ((j : ℝ) * bW j - (k : ℝ) * bW k) / ((j : ℝ) ^ 2 - (k : ℝ) ^ 2) =
      2 * t / (((k : ℝ) - j) * ((k : ℝ) + j)) := by
    have : (j : ℝ) ^ 2 - (k : ℝ) ^ 2 = -(((k : ℝ) - j) * ((k : ℝ) + j)) := by ring
    rw [this, ht, div_neg, ← neg_div]
    congr 1; ring
  rw [e, abs_of_nonneg (by positivity)]
  have h4 : 2 * t * (1 / (k : ℝ)) ≤ 1 / 2 := by
    rw [mul_one_div, div_le_iff₀ (by linarith)]; linarith
  calc 2 * t / (((k : ℝ) - j) * ((k : ℝ) + j)) * (1 / (k : ℝ))
      = 2 * t * (1 / (k : ℝ)) / (((k : ℝ) - j) * ((k : ℝ) + j)) := by ring
    _ ≤ 1 / 2 / (((k : ℝ) - j) * ((k : ℝ) + j)) := div_le_div_of_nonneg_right h4 hD.le
    _ = _ := by ring

/-- **Every row `j ≤ 20` of the even block (indices `≥ 2`), every `N`.** -/
theorem rowE_low {N : ℕ} {j : ℤ} (hj : j ∈ Finset.Icc (2 : ℤ) N) (hj20 : j ≤ 20) :
    ∑ k ∈ (Finset.Icc (2 : ℤ) N).erase j, |ME j k| * wE k ≤ (ME j j - 4 / 5) * wE j := by
  have hj2 : 2 ≤ j := (Finset.mem_Icc.mp hj).1
  have hjI : j ∈ Finset.Icc (2 : ℤ) 20 := Finset.mem_Icc.mpr ⟨hj2, hj20⟩
  obtain ⟨hloQ, hhiQ, hrowQ⟩ := rowsE_spec j hjI
  set f : ℤ → ℝ := fun k => |ME j k| * wE k with hf
  have hf0 : ∀ k, 1 ≤ k → 0 ≤ f k := fun k hk => mul_nonneg (abs_nonneg _) (wE_pos hk).le
  set A := (Finset.Icc (2 : ℤ) 20).erase j
  set B := Finset.Icc (21 : ℤ) N
  have hsub : (Finset.Icc (2 : ℤ) N).erase j ⊆ A ∪ B := by
    intro k hk
    have hkj := Finset.ne_of_mem_erase hk
    have hk' := Finset.mem_Icc.mp (Finset.mem_of_mem_erase hk)
    rw [Finset.mem_union]
    by_cases h : k ≤ 20
    · left; exact Finset.mem_erase.mpr ⟨hkj, Finset.mem_Icc.mpr ⟨hk'.1, h⟩⟩
    · right; exact Finset.mem_Icc.mpr ⟨by omega, hk'.2⟩
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro k hkA hkB
    have := Finset.mem_Icc.mp (Finset.mem_of_mem_erase hkA)
    have := Finset.mem_Icc.mp hkB
    omega
  have hsplit : ∑ k ∈ (Finset.Icc (2 : ℤ) N).erase j, f k ≤ ∑ k ∈ A, f k + ∑ k ∈ B, f k := by
    rw [← Finset.sum_union hdisj]
    refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun k hk _ => hf0 k ?_
    rcases Finset.mem_union.mp hk with h | h
    · have := (Finset.mem_Icc.mp (Finset.mem_of_mem_erase h)).1; omega
    · have := (Finset.mem_Icc.mp h).1; omega
  have hA : ∑ k ∈ A, f k ≤ ((∑ k ∈ A, UE j k : ℚ) : ℝ) := by
    push_cast
    exact Finset.sum_le_sum fun k hk => term_E hjI hk
  obtain ⟨jn, rfl⟩ : ∃ jn : ℕ, j = jn := ⟨j.toNat, by omega⟩
  have hjn2 : 2 ≤ jn := by omega
  have hjn20 : jn ≤ 20 := by omega
  have hjr : (0 : ℝ) < jn := by exact_mod_cast (show 0 < jn by omega)
  -- `j b_j = j² Bq 0 j / 2` in its box
  have hx := abs_le.mp (x_box (j := (jn : ℤ)) (by omega) (by omega))
  have hjb : (jn : ℝ) * bW jn = (jn : ℝ) ^ 2 * Bq 0 jn / 2 := by
    rw [bq0 (by omega : 1 ≤ jn)]; field_simp
  simp only [Int.toNat_natCast] at hx
  have hlo : (1 : ℝ) / 20 ≤ jn * bW jn := by
    rw [hjb]
    have h := (Rat.cast_le (K := ℝ)).mpr hloQ
    push_cast at h
    have : (jn : ℝ) ^ 2 * ((cx jn : ℝ) - (rq : ℝ)) / 2 ≤ (jn : ℝ) ^ 2 * Bq 0 jn / 2 := by
      apply div_le_div_of_nonneg_right _ (by norm_num)
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith
  have hhi : (jn : ℝ) * bW jn ≤ 21 / 4 - 1 / 20 := by
    rw [hjb]
    have h := (Rat.cast_le (K := ℝ)).mpr hhiQ
    push_cast at h
    have : (jn : ℝ) ^ 2 * Bq 0 jn / 2 ≤ (jn : ℝ) ^ 2 * ((cx jn : ℝ) + (rq : ℝ)) / 2 := by
      apply div_le_div_of_nonneg_right _ (by norm_num)
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith
  have hB : ∑ k ∈ B, f k ≤ 1 / 2 * (Tj jn 0 / (2 * jn)) := by
    calc ∑ k ∈ B, f k ≤ ∑ k ∈ B, 1 / 2 * (1 / (((k : ℝ) - jn) * ((k : ℝ) + jn))) := by
          refine Finset.sum_le_sum fun k hk => ?_
          have hk21 := (Finset.mem_Icc.mp hk).1
          obtain ⟨kn, rfl⟩ : ∃ kn : ℕ, k = kn := ⟨k.toNat, by omega⟩
          have := tail_E hjn2 hjn20 (show 21 ≤ kn by omega) hlo hhi
          simpa [hf, ME, wE] using this
      _ = 1 / 2 * ∑ k ∈ B, 1 / (((k : ℝ) - jn) * ((k : ℝ) + jn)) := by rw [Finset.mul_sum]
      _ ≤ 1 / 2 * (Tj jn 0 / (2 * jn)) :=
          mul_le_mul_of_nonneg_left (tail_le (by omega) hjn20 N) (by norm_num)
  have hB' : ∑ k ∈ B, f k ≤ ((TQ jn / (4 * jn) : ℚ) : ℝ) := by
    push_cast
    rw [TQ_cast]
    have e : 1 / 2 * (Tj jn 0 / (2 * jn)) = Tj jn 0 / (4 * jn) := by field_simp; ring
    linarith
  have hy := abs_le.mp (y_box (j := (jn : ℤ)) (by omega) (by omega))
  simp only [Int.toNat_natCast] at hy
  have hR : (((cy jn - rq - 4 / 5) / jn : ℚ) : ℝ) ≤ (ME jn jn - 4 / 5) * wE jn := by
    push_cast
    unfold ME wE
    simp only [Int.toNat_natCast]
    rw [mul_one_div]
    apply div_le_div_of_nonneg_right _ hjr.le
    linarith [hy.1]
  have hQ : ((((∑ k ∈ A, UE jn k) + TQ jn / (4 * jn) : ℚ)) : ℝ) ≤ (((cy jn - rq - 4 / 5) / jn : ℚ) : ℝ) := by
    exact_mod_cast hrowQ
  push_cast at hQ hA hB' hR
  linarith

/-! ## 4. Rows `j > 20` -/

/-- The real-number core of `termE_hi`. -/
lemma coreE {j k d t : ℝ} (hj : 0 < j) (hk : 0 < k) (hd : 0 < d) (ht0 : 0 ≤ t) (ht : t ≤ d / 4 + 1 / 10) :
    2 * t / (d * (j + k)) * (1 / k) ≤ 1 / 2 * (1 / (k * (j + k))) + 1 / (5 * j) * (1 / (k * d)) := by
  have e1 : 2 * t / (d * (j + k)) * (1 / k) = 2 * t / (d * (j + k) * k) := by field_simp
  rw [e1]
  have s1 : 2 * t / (d * (j + k) * k) ≤ 2 * (d / 4 + 1 / 10) / (d * (j + k) * k) :=
    div_le_div_of_nonneg_right (by linarith) (by positivity)
  have e2 : 2 * (d / 4 + 1 / 10) / (d * (j + k) * k) = 1 / 2 * (1 / (k * (j + k))) + 1 / 5 / (d * (j + k) * k) := by
    field_simp; ring
  have s2 : 1 / 5 / (d * (j + k) * k) ≤ 1 / (5 * j) * (1 / (k * d)) := by
    rw [div_div, one_div_mul_one_div, one_div_le_one_div (by positivity) (by positivity)]
    nlinarith [mul_pos hd hk, mul_pos (mul_pos hd hk) hk]
  linarith

/-- **The per-entry bound**: `|Bq j k|/k ≤ (1/2)/(k(j + k)) + (1/(5j))/(k |j − k|)`, `j ≠ k ≥ 1`. -/
theorem termE_hi {j k : ℕ} (hj : 1 ≤ j) (hk : 1 ≤ k) (hjk : j ≠ k) :
    |Bq j k| * (1 / (k : ℝ)) ≤
      1 / 2 * (1 / ((k : ℝ) * ((j : ℝ) + k))) + 1 / (5 * (j : ℝ)) * (1 / ((k : ℝ) * |(j : ℝ) - k|)) := by
  rw [Bq_off hj hk hjk]
  have hj0 : (0 : ℝ) < j := by exact_mod_cast hj
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hd : 0 < |(j : ℝ) - k| := abs_pos.mpr (sub_ne_zero.mpr (by exact_mod_cast hjk))
  have hJ := abs_le.mp (kb_near hj)
  have hK := abs_le.mp (kb_near hk)
  have ht : |(j : ℝ) * bW j - k * bW k| ≤ |(j : ℝ) - k| / 4 + 1 / 10 := by
    have e : (j : ℝ) * bW j - k * bW k = ((j : ℝ) - k) / 4 + ((j * bW j - j / 4) - (k * bW k - k / 4)) := by ring
    rw [e]
    have h1 : |((j : ℝ) - k) / 4| = |(j : ℝ) - k| / 4 := by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    have h2 : |((j : ℝ) * bW j - j / 4) - (k * bW k - k / 4)| ≤ 1 / 10 := by
      rw [abs_le]; constructor <;> linarith
    calc _ ≤ |((j : ℝ) - k) / 4| + |((j : ℝ) * bW j - j / 4) - (k * bW k - k / 4)| := abs_add_le _ _
      _ ≤ _ := by rw [h1]; linarith
  have hden : (j : ℝ) ^ 2 - (k : ℝ) ^ 2 = ((j : ℝ) - k) * ((j : ℝ) + k) := by ring
  rw [hden, abs_div, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
    abs_of_pos (by positivity : (0 : ℝ) < j + k)]
  exact coreE hj0 hk0 hd (abs_nonneg _) ht

lemma log_ge_e {x : ℝ} (hx : 16 ≤ x) : 2772 / 1000 ≤ Real.log x := by
  have h16 : Real.log 16 = 4 * Real.log 2 := by
    rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; norm_num
  have := Real.log_two_gt_d9
  have := Real.log_le_log (by norm_num : (0 : ℝ) < 16) hx
  linarith

/-- **Every row `j > 20` of the even block (indices `≥ 2`), every `N`.** -/
theorem rowE_hi {N : ℕ} {j : ℤ} (hj : j ∈ Finset.Icc (2 : ℤ) N) (hj20 : 20 < j) :
    ∑ k ∈ (Finset.Icc (2 : ℤ) N).erase j, |ME j k| * wE k ≤ (ME j j - 4 / 5) * wE j := by
  have hjN : j ≤ N := (Finset.mem_Icc.mp hj).2
  obtain ⟨jn, rfl⟩ : ∃ jn : ℕ, j = jn := ⟨j.toNat, by omega⟩
  have hjn21 : 21 ≤ jn := by omega
  have hjnN : jn ≤ N := by omega
  have hJ : (21 : ℝ) ≤ (jn : ℝ) := by exact_mod_cast hjn21
  set J : ℝ := (jn : ℝ) with hJdef
  have hJc : (((jn : ℤ)) : ℝ) = J := by push_cast; rfl
  have hJ0 : (0 : ℝ) < J := by linarith
  set S := (Finset.Icc (2 : ℤ) N).erase (jn : ℤ)
  set p1 : ℤ → ℝ := fun k => 1 / ((k : ℝ) * (J + k))
  set p3 : ℤ → ℝ := fun k => 1 / ((k : ℝ) * |J - k|)
  have hp1 : ∀ k, 1 ≤ k → 0 ≤ p1 k := fun k hk => by
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    exact div_nonneg zero_le_one (by nlinarith)
  have hp3 : ∀ k, 1 ≤ k → 0 ≤ p3 k := fun k hk => by
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    exact div_nonneg zero_le_one (mul_nonneg (by linarith) (abs_nonneg _))
  have hfS : ∑ k ∈ S, |ME jn k| * wE k ≤ 1 / 2 * ∑ k ∈ S, p1 k + 1 / (5 * J) * ∑ k ∈ S, p3 k := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun k hk => ?_
    have hk' := Finset.mem_erase.mp hk
    have hk2 := (Finset.mem_Icc.mp hk'.2).1
    obtain ⟨kn, rfl⟩ : ∃ kn : ℕ, k = kn := ⟨k.toNat, by omega⟩
    have hkj : jn ≠ kn := fun h => hk'.1 (by rw [h])
    have := termE_hi (j := jn) (k := kn) (by omega) (by omega) hkj
    simp only [ME, wE, p1, p3, Int.toNat_natCast, Int.cast_natCast]
    exact this
  have hS1 : ∑ k ∈ S, p1 k ≤ Hz jn / J := by
    have hsub : ∑ k ∈ S, p1 k ≤ ∑ k ∈ Finset.Icc (1 : ℤ) N, p1 k := by
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun k hk _ => hp1 k (Finset.mem_Icc.mp hk).1)
      intro m hm; simp only [S, Finset.mem_erase, Finset.mem_Icc] at hm ⊢; omega
    have hall := p1_le (by omega : 1 ≤ jn) N
    simp only [p1] at hsub ⊢
    linarith
  have hS3 : ∑ k ∈ S, p3 k ≤ 3 * Hz jn / J := by
    have hsub : ∑ k ∈ S, p3 k ≤ ∑ k ∈ (Finset.Icc (1 : ℤ) N).erase (jn : ℤ), p3 k := by
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun k hk _ => hp3 k ?_)
      · intro m hm; simp only [S, Finset.mem_erase, Finset.mem_Icc] at hm ⊢; omega
      · have := (Finset.mem_Icc.mp (Finset.mem_of_mem_erase hk)).1; omega
    have hsplit : (Finset.Icc (1 : ℤ) N).erase (jn : ℤ) =
        Finset.Icc (1 : ℤ) ((jn : ℤ) - 1) ∪ Finset.Icc ((jn : ℤ) + 1) N := by
      ext m; simp only [Finset.mem_erase, Finset.mem_union, Finset.mem_Icc]; omega
    have hdisj : Disjoint (Finset.Icc (1 : ℤ) ((jn : ℤ) - 1)) (Finset.Icc ((jn : ℤ) + 1) N) := by
      rw [Finset.disjoint_left]; intro m h1 h2
      simp only [Finset.mem_Icc] at h1 h2; omega
    rw [hsplit, Finset.sum_union hdisj] at hsub
    have hlow : ∑ k ∈ Finset.Icc (1 : ℤ) ((jn : ℤ) - 1), p3 k ≤ 2 * Hz jn / J := by
      refine le_of_eq_of_le (Finset.sum_congr rfl fun k hk => ?_) (p3_low (by omega : 1 ≤ jn))
      have := Finset.mem_Icc.mp hk
      have hlt : (k : ℝ) < J := by
        rw [← hJc]; exact_mod_cast (show k < (jn : ℤ) by omega)
      simp only [p3]; rw [abs_of_pos (by linarith)]
    have hup : ∑ k ∈ Finset.Icc ((jn : ℤ) + 1) N, p3 k ≤ Hz jn / J := by
      refine le_of_eq_of_le (Finset.sum_congr rfl fun k hk => ?_) (p3_up (by omega : 1 ≤ jn) hjnN)
      have := Finset.mem_Icc.mp hk
      have hlt : J < k := by
        rw [← hJc]; exact_mod_cast (show (jn : ℤ) < k by omega)
      simp only [p3]; rw [abs_of_neg (by linarith), neg_sub]
    have : 2 * Hz jn / J + Hz jn / J = 3 * Hz jn / J := by ring
    linarith
  -- the diagonal
  have hdiag : Real.log J + 3665 / 10000 - 7 / 10 / 21 ≤ ME jn jn := by
    unfold ME
    simp only [Int.toNat_natCast]
    rw [Bq_diag (by omega)]
    have ha := DiagLower.diag_lower_num (by omega : 1 ≤ jn)
    obtain ⟨hb0, _⟩ := beta_small (j := jn) (by omega)
    rw [hJc] at hb0
    have : 7 / 10 / J ≤ 7 / 10 / 21 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hJ
    linarith
  have hw : wE (jn : ℤ) = 1 / J := by unfold wE; rw [hJc]
  rw [hw]
  have hH := Hz_le jn
  have hH0 := Hz_nonneg jn
  have hL := log_ge_e (show (16 : ℝ) ≤ J by linarith)
  set H := Hz jn
  set L := Real.log J
  have r1 : 1 / 2 * ∑ k ∈ S, p1 k ≤ 1 / 2 * H / J := by
    have := mul_le_mul_of_nonneg_left hS1 (by norm_num : (0 : ℝ) ≤ 1 / 2)
    rw [mul_div_assoc]; exact this
  have r3 : 1 / (5 * J) * ∑ k ∈ S, p3 k ≤ 3 / 105 * H / J := by
    have h1 : 1 / (5 * J) * ∑ k ∈ S, p3 k ≤ 1 / (5 * J) * (3 * H / J) :=
      mul_le_mul_of_nonneg_left hS3 (by positivity)
    have h2 : 1 / (5 * J) * (3 * H / J) ≤ 1 / (5 * 21) * (3 * H / J) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact one_div_le_one_div_of_le (by norm_num) (by linarith)
    have e : 1 / (5 * 21) * (3 * H / J) = 3 / 105 * H / J := by ring
    linarith
  have rR : (L + 3665 / 10000 - 7 / 10 / 21 - 4 / 5) / J ≤ (ME jn jn - 4 / 5) * (1 / J) := by
    rw [mul_one_div]
    exact div_le_div_of_nonneg_right (by linarith) hJ0.le
  have hnum : 1 / 2 * H + 3 / 105 * H ≤ L + 3665 / 10000 - 7 / 10 / 21 - 4 / 5 := by nlinarith
  have hsumJ : 1 / 2 * H / J + 3 / 105 * H / J ≤ (L + 3665 / 10000 - 7 / 10 / 21 - 4 / 5) / J := by
    rw [← add_div]; exact div_le_div_of_nonneg_right hnum hJ0.le
  linarith

/-! ## 5. The row test on the even block without indices 0, 1 -/

lemma ME_symm (j k : ℤ) : ME j k = ME k j := by unfold ME; exact Bq_symm _ _

/-- **Every row of the even block on `{2..N}`, every `N`, no hypothesis.** -/
theorem rowE {N : ℕ} {j : ℤ} (hj : j ∈ Finset.Icc (2 : ℤ) N) :
    ∑ k ∈ (Finset.Icc (2 : ℤ) N).erase j, |ME j k| * wE k ≤ (ME j j - 4 / 5) * wE j := by
  rcases le_or_gt j 20 with h | h
  · exact rowE_low hj h
  · exact rowE_hi hj h

/-- **The even block without indices 0, 1 is at least `4/5`**, every `N`. -/
theorem quadE (N : ℕ) (z : ℤ → ℝ) :
    4 / 5 * ∑ j ∈ Finset.Icc (2 : ℤ) N, z j ^ 2 ≤
      ∑ j ∈ Finset.Icc (2 : ℤ) N, ∑ k ∈ Finset.Icc (2 : ℤ) N, ME j k * z j * z k :=
  quad_ge_rows (fun j _ k _ => ME_symm j k) (fun j hj => wE_pos (by have := (Finset.mem_Icc.mp hj).1; omega))
    (fun j hj => rowE hj) z

/-! ## 6. The column sums `Σ c_k²` -/

lemma sum_nat_int (N : ℕ) (f : ℕ → ℝ) :
    ∑ k ∈ Finset.Icc 2 N, f k = ∑ k ∈ Finset.Icc (2 : ℤ) N, f k.toNat := by
  refine Finset.sum_nbij' (fun k : ℕ => (k : ℤ)) (fun k : ℤ => k.toNat) ?_ ?_ ?_ ?_ ?_
  · intro k hk; simp only [Finset.mem_coe, Finset.mem_Icc] at hk ⊢; omega
  · intro k hk; simp only [Finset.mem_coe, Finset.mem_Icc] at hk ⊢; omega
  · intro k _; simp
  · intro k hk; simp only [Finset.mem_coe, Finset.mem_Icc] at hk; omega
  · intro k _; simp

/-- `Σ_{k=21}^{20+n} 1/(k(k − 1)) = 1/20 − 1/(20 + n)`. -/
lemma tele21 (n : ℕ) :
    ∑ k ∈ Finset.Icc 21 (20 + n), 1 / ((k : ℝ) * ((k : ℝ) - 1)) = 1 / 20 - 1 / (20 + (n : ℝ)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 20 + (n + 1) = (20 + n) + 1 by ring, Finset.sum_Icc_succ_top (by omega), ih]
    push_cast
    have h1 : (0 : ℝ) < 20 + n := by positivity
    have h2 : (0 : ℝ) < 20 + n + 1 := by positivity
    rw [show (20 : ℝ) + n + 1 - 1 = 20 + n by ring]
    field_simp
    ring

lemma tele21_le (N : ℕ) : ∑ k ∈ Finset.Icc 21 N, 1 / ((k : ℝ) * ((k : ℝ) - 1)) ≤ 1 / 20 := by
  rcases le_or_gt N 20 with hN | hN
  · have : Finset.Icc 21 N = ∅ := by ext m; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
    rw [this, Finset.sum_empty]; norm_num
  · obtain ⟨n, rfl⟩ : ∃ n, N = 20 + n := ⟨N - 20, by omega⟩
    rw [tele21]
    have : (0 : ℝ) ≤ 1 / (20 + (n : ℝ)) := by positivity
    linarith

/-- `(a + b)² ≤ (21/20) a² + 21 b²`. -/
lemma sq_split (a b : ℝ) : (a + b) ^ 2 ≤ 21 / 20 * a ^ 2 + 21 * b ^ 2 := by
  nlinarith [sq_nonneg (a - 20 * b)]

/-- Column 0 near `1/(2k)`, `k ≥ 1`: `|Bq 0 k − 1/(2k)| ≤ 1/(10k²)`. -/
lemma col0_near {k : ℕ} (hk : 1 ≤ k) : |Bq 0 k - 1 / (2 * (k : ℝ))| ≤ 1 / (10 * (k : ℝ) ^ 2) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have h := bAn hk
  have e : Bq 0 k - 1 / (2 * (k : ℝ)) = 2 * (bW k - 1 / 4) / k := by
    rw [bq0 hk]; field_simp; ring
  rw [e]
  generalize bW k - 1 / 4 = d at h ⊢
  generalize (k : ℝ) = K at hk0 h ⊢
  rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hk0,
    div_le_div_iff₀ hk0 (by positivity)]
  have h2 : |d| * K ≤ 1 / 20 := by
    calc |d| * K ≤ 1 / 20 / K * K := mul_le_mul_of_nonneg_right h hk0.le
      _ = 1 / 20 := by field_simp
  nlinarith

/-- Column 1 near `1/(2k)`, `k ≥ 21`: `|Bq 1 k − 1/(2k)| ≤ (3/5)/(k² − 1)`. -/
lemma col1_near {k : ℕ} (hk : 21 ≤ k) : |Bq 1 k - 1 / (2 * (k : ℝ))| ≤ 3 / 5 / ((k : ℝ) ^ 2 - 1) := by
  have hK : (21 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have hk2 : (0 : ℝ) < (k : ℝ) ^ 2 - 1 := by nlinarith
  have e1 : Bq 1 k = 2 * ((1 : ℕ) * bW (1 : ℕ) - (k : ℝ) * bW k) / (((1 : ℕ) : ℝ) ^ 2 - (k : ℝ) ^ 2) :=
    Bq_off le_rfl (by omega) (by omega)
  have hb1' : bW (1 : ℕ) = Bq 0 1 / 2 := by
    have := bq0 (k := 1) le_rfl; simp at this ⊢; linarith
  have hb1 := abs_le.mp Bq01
  have hA := bAn (show 1 ≤ k by omega)
  have hk2' : (k : ℝ) ^ 2 - 1 ≠ 0 := hk2.ne'
  have e2 : Bq 1 k - 1 / (2 * (k : ℝ)) =
      (2 * k * (bW k - 1 / 4) - 2 * bW (1 : ℕ) + 1 / (2 * k)) / ((k : ℝ) ^ 2 - 1) := by
    rw [e1]; push_cast
    rw [show (1 : ℝ) ^ 2 - (k : ℝ) ^ 2 = -((k : ℝ) ^ 2 - 1) by ring]
    field_simp; ring
  rw [e2, hb1']
  generalize Bq 0 1 = B01 at hb1 ⊢
  generalize bW k - 1 / 4 = d at hA ⊢
  generalize (k : ℝ) = K at hK hk0 hk2 hk2' hA ⊢
  rw [abs_div, abs_of_pos hk2]
  apply div_le_div_of_nonneg_right _ hk2.le
  have hke : |2 * K * d| ≤ 1 / 10 := by
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * K)]
    calc 2 * K * |d| ≤ 2 * K * (1 / 20 / K) := mul_le_mul_of_nonneg_left hA (by positivity)
      _ = 1 / 10 := by field_simp; norm_num
  have hinv : 1 / (2 * K) ≤ 1 / 42 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hinv0 : 0 ≤ 1 / (2 * K) := by positivity
  rw [abs_le] at hke ⊢
  constructor <;> nlinarith [hb1.1, hb1.2]

/-- The real core of `tail_col`. -/
lemma tail_core {K A B u s : ℝ} (hK : 21 ≤ K) (hA : |A - 1 / (2 * K)| ≤ 1 / (10 * K ^ 2))
    (hB : |B - 1 / (2 * K)| ≤ 3 / 5 / (K ^ 2 - 1)) :
    (A * u + B * s) ^ 2 ≤ (21 / 20 * (u + s) ^ 2 / 4 + 42 * (u ^ 2 / 44100 + 9 / 25 / 440 * s ^ 2)) * (1 / (K * (K - 1))) := by
  have hk0 : (0 : ℝ) < K := by linarith
  have hk1 : (0 : ℝ) < K - 1 := by linarith
  have hP0 : 0 < K * (K - 1) := mul_pos hk0 hk1
  set α := A - 1 / (2 * K) with hαd
  set β := B - 1 / (2 * K) with hβd
  have hc : A * u + B * s = (u + s) / (2 * K) + (α * u + β * s) := by simp only [α, β]; ring
  rw [hc]
  have h1 := sq_split ((u + s) / (2 * K)) (α * u + β * s)
  have h2 : (α * u + β * s) ^ 2 ≤ 2 * (α ^ 2 * u ^ 2) + 2 * (β ^ 2 * s ^ 2) := by
    nlinarith [sq_nonneg (α * u - β * s)]
  have hα2 : α ^ 2 ≤ 1 / 44100 * (1 / (K * (K - 1))) := by
    have h := sq_le_sq' (abs_le.mp hA).1 (abs_le.mp hA).2
    refine h.trans ?_
    rw [div_pow, one_pow, one_div_mul_one_div, one_div_le_one_div (by positivity) (by positivity)]
    have hk2 : (441 : ℝ) ≤ K ^ 2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hk2 (sq_nonneg K)]
  have hβ2 : β ^ 2 ≤ 9 / 25 / 440 * (1 / (K * (K - 1))) := by
    have hk2 : (440 : ℝ) ≤ K ^ 2 - 1 := by nlinarith
    have h := sq_le_sq' (abs_le.mp hB).1 (abs_le.mp hB).2
    refine h.trans ?_
    have hkk : K * (K - 1) ≤ K ^ 2 - 1 := by nlinarith
    have hsq : 440 * (K * (K - 1)) ≤ (K ^ 2 - 1) ^ 2 := by
      nlinarith [mul_le_mul_of_nonneg_right hk2 (by linarith : (0 : ℝ) ≤ K ^ 2 - 1)]
    rw [div_pow, show (3 / 5 : ℝ) ^ 2 = 9 / 25 by norm_num, div_le_iff₀ (by positivity)]
    have e : 9 / 25 / 440 * (1 / (K * (K - 1))) * (K ^ 2 - 1) ^ 2 =
        9 / 25 * ((K ^ 2 - 1) ^ 2 / (440 * (K * (K - 1)))) := by field_simp
    rw [e]
    have : 1 ≤ (K ^ 2 - 1) ^ 2 / (440 * (K * (K - 1))) := by
      rw [le_div_iff₀ (by positivity)]; linarith
    linarith
  have hq : ((u + s) / (2 * K)) ^ 2 ≤ (u + s) ^ 2 / 4 * (1 / (K * (K - 1))) := by
    rw [div_pow, mul_one_div, div_div]
    apply div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
    nlinarith
  have hu := mul_le_mul_of_nonneg_right hα2 (sq_nonneg u)
  have hs := mul_le_mul_of_nonneg_right hβ2 (sq_nonneg s)
  have e : (21 / 20 * (u + s) ^ 2 / 4 + 42 * (u ^ 2 / 44100 + 9 / 25 / 440 * s ^ 2)) * (1 / (K * (K - 1))) =
      21 / 20 * ((u + s) ^ 2 / 4 * (1 / (K * (K - 1)))) + 21 * (2 * (1 / 44100 * (1 / (K * (K - 1))) * u ^ 2) +
        2 * (9 / 25 / 440 * (1 / (K * (K - 1))) * s ^ 2)) := by ring
  rw [e]
  linarith

/-- The tail columns `k > 20`: `c_k² ≤ C(u, s)/(k(k − 1))`. -/
lemma tail_col {k : ℕ} (hk : 21 ≤ k) (u s : ℝ) :
    (Bq 0 k * u + Bq 1 k * s) ^ 2 ≤
      (21 / 20 * (u + s) ^ 2 / 4 + 42 * (u ^ 2 / 44100 + 9 / 25 / 440 * s ^ 2)) * (1 / ((k : ℝ) * ((k : ℝ) - 1))) :=
  tail_core (by exact_mod_cast hk) (col0_near (by omega)) (col1_near hk)

/-- `cq` as a real, with its box. -/
lemma Bq_box' {i k : ℕ} (hi : i ≤ 20) (hk : k ≤ 20) : |Bq i k - ((cq i k : ℚ) : ℝ)| ≤ (rq : ℝ) := by
  have := Bq_box hi hk
  simpa [rq] using this

/-- The head columns `k ≤ 20`. -/
lemma head_col {k : ℕ} (hk : k ≤ 20) (u s : ℝ) :
    (Bq 0 k * u + Bq 1 k * s) ^ 2 ≤
      21 / 20 * (((cq 0 k : ℚ) : ℝ) * u + ((cq 1 k : ℚ) : ℝ) * s) ^ 2 + 42 * (rq : ℝ) ^ 2 * (u ^ 2 + s ^ 2) := by
  have h0 := abs_le.mp (Bq_box' (i := 0) (by norm_num) hk)
  have h1 := abs_le.mp (Bq_box' (i := 1) (by norm_num) hk)
  set e0 := Bq 0 k - ((cq 0 k : ℚ) : ℝ)
  set e1 := Bq 1 k - ((cq 1 k : ℚ) : ℝ)
  have hc : Bq 0 k * u + Bq 1 k * s = (((cq 0 k : ℚ) : ℝ) * u + ((cq 1 k : ℚ) : ℝ) * s) + (e0 * u + e1 * s) := by
    simp only [e0, e1]; ring
  rw [hc]
  have h := sq_split (((cq 0 k : ℚ) : ℝ) * u + ((cq 1 k : ℚ) : ℝ) * s) (e0 * u + e1 * s)
  have hr0 : (0 : ℝ) ≤ rq := by simp [rq]
  have he : (e0 * u + e1 * s) ^ 2 ≤ 2 * (rq : ℝ) ^ 2 * (u ^ 2 + s ^ 2) := by
    have a0 : e0 ^ 2 ≤ (rq : ℝ) ^ 2 := sq_le_sq' h0.1 h0.2
    have a1 : e1 ^ 2 ≤ (rq : ℝ) ^ 2 := sq_le_sq' h1.1 h1.2
    nlinarith [sq_nonneg (e0 * u - e1 * s), mul_le_mul_of_nonneg_right a0 (sq_nonneg u),
      mul_le_mul_of_nonneg_right a1 (sq_nonneg s)]
  nlinarith

/-! ## 7. The 2×2 check -/

/-- `Σ_{k=2}^{20} cq(0,k)²`, `Σ cq(0,k) cq(1,k)`, `Σ cq(1,k)²`. -/
def A2 : ℚ := ∑ k ∈ Finset.Icc 2 20, cq 0 k ^ 2
def AB : ℚ := ∑ k ∈ Finset.Icc 2 20, cq 0 k * cq 1 k
def B2 : ℚ := ∑ k ∈ Finset.Icc 2 20, cq 1 k ^ 2

/-- The `u²`, `s²`, `us` coefficients (lower, lower, centre) of the reduced 2×2 form, `m = −1/50`, `δ = 41/50`. -/
def Pq : ℚ := cq 0 0 - rq + 2 / 50 - (21 / 20 * A2 + 19 * 42 * rq ^ 2 + 21 / 20 / 80 + 21 / 10 / 44100) / (41 / 50)
def Rq : ℚ := cq 1 1 - rq + 1 / 50 - (21 / 20 * B2 + 19 * 42 * rq ^ 2 + 21 / 20 / 80 + 21 / 10 * 9 / 11000) / (41 / 50)
def Qq : ℚ := cq 0 1 - (21 / 20 * AB + 21 / 20 / 80) / (41 / 50)

/-- **The 2×2 rational check** (kernel `decide`). -/
theorem two_spec : 0 < Pq - rq ∧ Qq ^ 2 ≤ (Pq - rq) * (Rq - rq) := by
  decide +kernel

/-! ## 8. The form is at least `−(1/50)` times the norm -/

/-- Connes's x = 2 form in `u = ξ₀/2` and `v_k = ξ_k` (`k ≥ 1`). -/
def Fq (N : ℕ) (u : ℝ) (v : ℕ → ℝ) : ℝ :=
  Bq 0 0 * u ^ 2 + 2 * u * ∑ k ∈ Finset.Icc 1 N, Bq 0 k * v k +
    ∑ j ∈ Finset.Icc 1 N, ∑ k ∈ Finset.Icc 1 N, Bq j k * v j * v k

/-- **The form bound**: every `N ≥ 1`, `−(1/50)(2u² + Σ_{k=1}^N v_k²) ≤ F(u, v)`. -/
theorem form_ge {N : ℕ} (hN : 1 ≤ N) (u : ℝ) (v : ℕ → ℝ) :
    mW2 * (2 * u ^ 2 + ∑ k ∈ Finset.Icc 1 N, v k ^ 2) ≤ Fq N u v := by
  unfold mW2 Fq
  set s := v 1
  set Q := Finset.Icc 2 N
  have hI : Finset.Icc 1 N = insert 1 Q := by
    ext m; simp only [Q, Finset.mem_insert, Finset.mem_Icc]; omega
  have h1Q : (1 : ℕ) ∉ Q := by simp [Q]
  set c : ℕ → ℝ := fun k => Bq 0 k * u + Bq 1 k * s with hcdef
  -- expand the form over {1} ∪ Q
  have hF1 : ∑ k ∈ Finset.Icc 1 N, Bq 0 k * v k = Bq 0 1 * s + ∑ k ∈ Q, Bq 0 k * v k := by
    rw [hI, Finset.sum_insert h1Q]
  have hF2 : ∑ j ∈ Finset.Icc 1 N, ∑ k ∈ Finset.Icc 1 N, Bq j k * v j * v k =
      Bq 1 1 * s ^ 2 + 2 * s * ∑ k ∈ Q, Bq 1 k * v k + ∑ j ∈ Q, ∑ k ∈ Q, Bq j k * v j * v k := by
    rw [hI, Finset.sum_insert h1Q, Finset.sum_insert h1Q]
    simp_rw [Finset.sum_insert h1Q]
    rw [Finset.sum_add_distrib]
    have hsym : ∑ x ∈ Q, Bq x 1 * v x * s = s * ∑ k ∈ Q, Bq 1 k * v k := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => ?_; rw [Bq_symm]; ring
    have hrow : ∑ k ∈ Q, Bq 1 k * s * v k = s * ∑ k ∈ Q, Bq 1 k * v k := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => ?_; ring
    rw [hsym, hrow]; ring
  have hN1 : ∑ k ∈ Finset.Icc 1 N, v k ^ 2 = s ^ 2 + ∑ k ∈ Q, v k ^ 2 := by
    rw [hI, Finset.sum_insert h1Q]
  rw [hF1, hF2, hN1]
  -- (1) the row test on Q
  have hrowT : 4 / 5 * ∑ k ∈ Q, v k ^ 2 ≤ ∑ j ∈ Q, ∑ k ∈ Q, Bq j k * v j * v k := by
    have h := quadE N (fun k => v k.toNat)
    have e1 : ∑ k ∈ Q, v k ^ 2 = ∑ j ∈ Finset.Icc (2 : ℤ) N, v j.toNat ^ 2 := sum_nat_int N _
    have e2 : ∑ j ∈ Q, ∑ k ∈ Q, Bq j k * v j * v k =
        ∑ j ∈ Finset.Icc (2 : ℤ) N, ∑ k ∈ Finset.Icc (2 : ℤ) N, ME j k * v j.toNat * v k.toNat := by
      rw [sum_nat_int N]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [sum_nat_int N]
      rfl
    rw [e1, e2]; exact h
  -- (2) cross terms
  have hcross : ∀ k, 2 * c k * v k ≥ -(50 / 41) * c k ^ 2 - 41 / 50 * v k ^ 2 := by
    intro k; nlinarith [sq_nonneg (41 / 50 * v k + c k)]
  have hX : 2 * u * ∑ k ∈ Q, Bq 0 k * v k + 2 * s * ∑ k ∈ Q, Bq 1 k * v k = ∑ k ∈ Q, 2 * c k * v k := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_; simp only [hcdef]; ring
  have hXs : ∑ k ∈ Q, 2 * c k * v k ≥ -(50 / 41) * ∑ k ∈ Q, c k ^ 2 - 41 / 50 * ∑ k ∈ Q, v k ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum fun k _ => hcross k
  -- (3) Σ c_k²
  set Hd := Finset.Icc 2 20
  set Tl := Finset.Icc 21 N
  have hc0 : ∀ k, 0 ≤ c k ^ 2 := fun k => sq_nonneg _
  have hQsub : Q ⊆ Hd ∪ Tl := by
    intro m hm; simp only [Q, Hd, Tl, Finset.mem_union, Finset.mem_Icc] at hm ⊢; omega
  have hdisj : Disjoint Hd Tl := by
    rw [Finset.disjoint_left]; intro m h1 h2; simp only [Hd, Tl, Finset.mem_Icc] at h1 h2; omega
  have hcsplit : ∑ k ∈ Q, c k ^ 2 ≤ ∑ k ∈ Hd, c k ^ 2 + ∑ k ∈ Tl, c k ^ 2 := by
    rw [← Finset.sum_union hdisj]
    exact Finset.sum_le_sum_of_subset_of_nonneg hQsub fun k _ _ => hc0 k
  have hhead : ∑ k ∈ Hd, c k ^ 2 ≤ 21 / 20 * ((A2 : ℝ) * u ^ 2 + 2 * (AB : ℝ) * u * s + (B2 : ℝ) * s ^ 2) +
      19 * 42 * (rq : ℝ) ^ 2 * (u ^ 2 + s ^ 2) := by
    have hcard : (Hd.card : ℝ) = 19 := by simp [Hd]
    calc ∑ k ∈ Hd, c k ^ 2 ≤ ∑ k ∈ Hd, (21 / 20 * (((cq 0 k : ℚ) : ℝ) * u + ((cq 1 k : ℚ) : ℝ) * s) ^ 2 +
            42 * (rq : ℝ) ^ 2 * (u ^ 2 + s ^ 2)) :=
          Finset.sum_le_sum fun k hk => head_col (Finset.mem_Icc.mp hk).2 u s
      _ = 21 / 20 * ((A2 : ℝ) * u ^ 2 + 2 * (AB : ℝ) * u * s + (B2 : ℝ) * s ^ 2) +
            19 * 42 * (rq : ℝ) ^ 2 * (u ^ 2 + s ^ 2) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hcard]
          simp only [A2, AB, B2]
          push_cast
          rw [← Finset.mul_sum]
          have : ∑ k ∈ Hd, (((cq 0 k : ℚ) : ℝ) * u + ((cq 1 k : ℚ) : ℝ) * s) ^ 2 =
              (∑ k ∈ Hd, ((cq 0 k : ℚ) : ℝ) ^ 2) * u ^ 2 + 2 * (∑ k ∈ Hd, ((cq 0 k : ℚ) : ℝ) * ((cq 1 k : ℚ) : ℝ)) * u * s +
                (∑ k ∈ Hd, ((cq 1 k : ℚ) : ℝ) ^ 2) * s ^ 2 := by
            rw [Finset.sum_mul, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul,
              ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun k _ => ?_; ring
          rw [this]; simp only [Hd]; ring
  have htail : ∑ k ∈ Tl, c k ^ 2 ≤
      (21 / 20 * (u + s) ^ 2 / 4 + 42 * (u ^ 2 / 44100 + 9 / 25 / 440 * s ^ 2)) * (1 / 20) := by
    calc ∑ k ∈ Tl, c k ^ 2 ≤ ∑ k ∈ Tl, (21 / 20 * (u + s) ^ 2 / 4 + 42 * (u ^ 2 / 44100 + 9 / 25 / 440 * s ^ 2)) *
            (1 / ((k : ℝ) * ((k : ℝ) - 1))) :=
          Finset.sum_le_sum fun k hk => tail_col (Finset.mem_Icc.mp hk).1 u s
      _ = (21 / 20 * (u + s) ^ 2 / 4 + 42 * (u ^ 2 / 44100 + 9 / 25 / 440 * s ^ 2)) *
            ∑ k ∈ Tl, (1 / ((k : ℝ) * ((k : ℝ) - 1))) := by rw [Finset.mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left (tele21_le N) (by positivity)
  -- (4) the 2×2 form
  obtain ⟨hP, hdet⟩ := two_spec
  have hP' : (0 : ℝ) < (Pq : ℝ) - rq := by exact_mod_cast hP
  have hdet' : (Qq : ℝ) ^ 2 ≤ ((Pq : ℝ) - rq) * ((Rq : ℝ) - rq) := by exact_mod_cast hdet
  have b00 := abs_le.mp (Bq_box' (i := 0) (k := 0) (by norm_num) (by norm_num))
  have b01 := abs_le.mp (Bq_box' (i := 0) (k := 1) (by norm_num) (by norm_num))
  have b11 := abs_le.mp (Bq_box' (i := 1) (k := 1) (by norm_num) (by norm_num))
  have hPe : (Pq : ℝ) = (cq 0 0 : ℝ) - rq + 2 / 50 -
      (21 / 20 * (A2 : ℝ) + 19 * 42 * (rq : ℝ) ^ 2 + 21 / 20 / 80 + 21 / 10 / 44100) / (41 / 50) := by
    simp only [Pq]; push_cast; ring
  have hRe : (Rq : ℝ) = (cq 1 1 : ℝ) - rq + 1 / 50 -
      (21 / 20 * (B2 : ℝ) + 19 * 42 * (rq : ℝ) ^ 2 + 21 / 20 / 80 + 21 / 10 * 9 / 11000) / (41 / 50) := by
    simp only [Rq]; push_cast; ring
  have hQe : (Qq : ℝ) = (cq 0 1 : ℝ) - (21 / 20 * (AB : ℝ) + 21 / 20 / 80) / (41 / 50) := by
    simp only [Qq]; push_cast; ring
  -- the reduced form: `(Pq − rq) u² + 2 Qq u s + (Rq − rq) s² ≥ 0`
  have hpsd : 0 ≤ ((Pq : ℝ) - rq) * u ^ 2 + 2 * (Qq : ℝ) * u * s + ((Rq : ℝ) - rq) * s ^ 2 := by
    have h := add_nonneg (sq_nonneg (((Pq : ℝ) - rq) * u + (Qq : ℝ) * s))
      (mul_nonneg (sub_nonneg.mpr hdet') (sq_nonneg s))
    have e : (((Pq : ℝ) - rq) * u + (Qq : ℝ) * s) ^ 2 + (((Pq : ℝ) - rq) * ((Rq : ℝ) - rq) - (Qq : ℝ) ^ 2) * s ^ 2 =
        ((Pq : ℝ) - rq) * (((Pq : ℝ) - rq) * u ^ 2 + 2 * (Qq : ℝ) * u * s + ((Rq : ℝ) - rq) * s ^ 2) := by ring
    rw [e] at h
    exact le_of_mul_le_mul_left (by rw [mul_zero]; exact h) hP'
  rw [hPe, hRe, hQe] at hpsd
  have hr0 : (0 : ℝ) ≤ rq := by simp [rq]
  have hus : 0 ≤ 2 * (Bq 0 1 - (cq 0 1 : ℝ)) * u * s + (rq : ℝ) * (u ^ 2 + s ^ 2) := by
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ rq + (Bq 0 1 - (cq 0 1 : ℝ)) by linarith) (sq_nonneg (u + s)),
      mul_nonneg (show (0 : ℝ) ≤ rq - (Bq 0 1 - (cq 0 1 : ℝ)) by linarith) (sq_nonneg (u - s))]
  have hu0 := mul_nonneg (show (0 : ℝ) ≤ Bq 0 0 - ((cq 0 0 : ℝ) - rq) by linarith) (sq_nonneg u)
  have hs1 := mul_nonneg (show (0 : ℝ) ≤ Bq 1 1 - ((cq 1 1 : ℝ) - rq) by linarith) (sq_nonneg s)
  have key : 0 ≤ Bq 0 0 * u ^ 2 + 2 * Bq 0 1 * u * s + Bq 1 1 * s ^ 2 + 2 / 50 * u ^ 2 + 1 / 50 * s ^ 2 -
      50 / 41 * ((21 / 20 * ((A2 : ℝ) * u ^ 2 + 2 * (AB : ℝ) * u * s + (B2 : ℝ) * s ^ 2) +
        19 * 42 * (rq : ℝ) ^ 2 * (u ^ 2 + s ^ 2)) +
        (21 / 20 * (u + s) ^ 2 / 4 + 42 * (u ^ 2 / 44100 + 9 / 25 / 440 * s ^ 2)) * (1 / 20)) := by
    linarith
  linarith

/-! ## 9. The ground eigenvalue -/

/-- **`μ ≥ −1/50`**: every `N ≥ 1`, an even `ξ ≠ 0` (on `{−N..N}`) solving Connes's x = 2 eigen-equation
`WeilEig N ξ μ` has `−1/50 ≤ μ`. -/
theorem weilEig_ge {N : ℕ} (hN : 1 ≤ N) {ξ : ℤ → ℝ} {μ : ℝ} (hev : ∀ i : ℤ, ξ (-i) = ξ i)
    (hW : WeilEig N ξ μ) (hne : ∃ i ∈ idx N, ξ i ≠ 0) : mW2 ≤ μ := by
  set v : ℕ → ℝ := fun k => ξ k with hv
  set u : ℝ := ξ 0 / 2
  set nrm := 2 * u ^ 2 + ∑ k ∈ Finset.Icc 1 N, v k ^ 2
  -- the form equals `μ` times the norm
  have hrow0 := hW 0 (Nat.zero_le _)
  have hrows : ∑ n ∈ Finset.Icc 1 N, ξ n * (Bq n 0 / 2 * ξ 0 + ∑ m ∈ Finset.Icc 1 N, Bq n m * ξ m) =
      ∑ n ∈ Finset.Icc 1 N, ξ n * (μ * ξ n) :=
    Finset.sum_congr rfl fun n hn => by rw [hW n (Finset.mem_Icc.mp hn).2]
  have hF : Fq N u v = μ * nrm := by
    unfold Fq
    simp only [Nat.cast_zero] at hrow0
    have e1 : ∑ n ∈ Finset.Icc 1 N, ξ n * (Bq n 0 / 2 * ξ 0 + ∑ m ∈ Finset.Icc 1 N, Bq n m * ξ m) =
        u * ∑ k ∈ Finset.Icc 1 N, Bq 0 k * v k + ∑ j ∈ Finset.Icc 1 N, ∑ k ∈ Finset.Icc 1 N, Bq j k * v j * v k := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [mul_add, Finset.mul_sum, Bq_symm n 0]
      congr 1
      · simp only [u, v]; ring
      · refine Finset.sum_congr rfl fun m _ => ?_; simp only [v]; ring
    have e2 : ∑ n ∈ Finset.Icc 1 N, ξ n * (μ * ξ n) = μ * ∑ k ∈ Finset.Icc 1 N, v k ^ 2 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun n _ => ?_; simp only [v]; ring
    rw [e1, e2] at hrows
    have e0 : u * (Bq 0 0 / 2 * ξ 0 + ∑ m ∈ Finset.Icc 1 N, Bq 0 m * ξ m) = u * (μ * ξ 0) := by rw [hrow0]
    have e3 : u * ∑ m ∈ Finset.Icc 1 N, Bq 0 m * ξ m = u * ∑ k ∈ Finset.Icc 1 N, Bq 0 k * v k := rfl
    simp only [nrm]
    have hu : ξ 0 = 2 * u := by simp only [u]; ring
    rw [mul_add, e3, hu] at e0
    nlinarith [e0, hrows]
  have hnrm : 0 < nrm := by
    obtain ⟨i, hi, hxi⟩ := hne
    have hi' := Finset.mem_Icc.mp hi
    rcases eq_or_ne i 0 with rfl | hi0
    · have : 0 < u ^ 2 := by
        have : u ≠ 0 := by simp only [u]; intro h; apply hxi; linarith
        positivity
      have : 0 ≤ ∑ k ∈ Finset.Icc 1 N, v k ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      simp only [nrm]; linarith
    · have hk : i.natAbs ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have hvk : v i.natAbs ≠ 0 := by
        simp only [v]
        rcases Int.natAbs_eq i with h | h
        · rw [← h]; exact hxi
        · rw [show ((i.natAbs : ℕ) : ℤ) = -i by omega, hev]; exact hxi
      have h1 : 0 < v i.natAbs ^ 2 := by positivity
      have h2 : v i.natAbs ^ 2 ≤ ∑ k ∈ Finset.Icc 1 N, v k ^ 2 :=
        Finset.single_le_sum (fun k _ => sq_nonneg (v k)) hk
      have : 0 ≤ 2 * u ^ 2 := by positivity
      simp only [nrm]; linarith
  have h := form_ge hN u v
  rw [hF] at h
  exact le_of_mul_le_mul_right h hnrm

/-! ## 10. The x = 2 chain, with `μ` bracketed -/

/-- **Connes's x = 2 ground state with `−1/50 ≤ μ < 1/50`, every `N ≥ 1`**: `WindowShape.I_neg_ground_weil_shapes`
with the bracket on the ground eigenvalue exported (lower bound: this file; upper bound:
`OddRowTest.ground_lt_fiftieth`). -/
theorem I_neg_ground_weil_m {N : ℕ} (hN : 1 ≤ N) :
    ∃ (ξ : ℤ → ℝ) (μ : ℝ), (∀ i : ℤ, ξ (-i) = ξ i) ∧ WeilCvS.WeilEig N ξ μ ∧ (∃ i ∈ idx N, ξ i ≠ 0) ∧ 0 ≤ ξ 0 ∧
      mW2 ≤ μ ∧ μ < 1 / 50 ∧
      ∀ {t α : ℝ}, 0 < t →
        WindowShape.R1Shape N WeilCvS.aW WeilCvS.bW α μ → WindowShape.R2Shape N WeilCvS.aW WeilCvS.bW α μ ξ →
        Real.sin (t * (Real.log 2 / 2)) ≠ 0 →
        ∫ y in (-(Real.log 2 / 2))..(Real.log 2 / 2),
          SineForm.cosPoly (Real.log 2) N (endA ξ) y * Real.cos (t * y) = 0 →
        Isum (Real.log 2) t N ξ < 0 := by
  obtain ⟨ξ, μ, hev, hW, hne, h0, hmin, hI⟩ := WindowShape.I_neg_ground_weil_R12 hN
  exact ⟨ξ, μ, hev, hW, hne, h0, weilEig_ge hN hev hW hne, ground_lt_fiftieth hN hmin,
    fun ht R1 R2 hlat hF => hI ht (oddPD_x2 hN hmin) R1 R2 hlat hF⟩

end ConnesCvS.GroundLower
