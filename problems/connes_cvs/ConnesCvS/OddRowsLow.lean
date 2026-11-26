import ConnesCvS.OddRowTest

/-!
# Lean rung H3-2: the row inequalities of `RowsX2` for rows `j ≤ 20`

`OddRowTest.RowsX2` is the family of weighted row inequalities

    Σ_{k ∈ {1..N}, k ≠ j} |O_jk| w_k ≤ (O_jj − 1/50) w_j

for the odd block `O = oddM aW bW` of Connes's x = 2 form, weights `wX2`, every row `j` of every truncation `N`. This
file proves every row `j ≤ 20`, for every `N`, with no hypothesis, and so reduces `RowsX2` to the rows `j > 20`
(named Prop `RowsHi`).

* **Entries `j, k ≤ 20`.** `Bq 0 m = 2 b_m / m` and `O_jj = Bq j j − Bq 0 j` (`bent_cvs`); off the diagonal
  `O_jk = jk (Bq 0 j − Bq 0 k)/((j − k)(j + k))` (`WindowSign.oddM_eq`). Each `Bq i j`, `i, j ≤ 20`, is enclosed to
  `2^-21` about the rational centre `cq i j` read off the N = 20 certificate matrix (`ClosedX2.hbox_x2`).
* **Tail `k > 20`.** `0 ≤ b_k/k ≤ (1/4 + 1/420)/21 ≤ 2 b_j/j` (`LemmaAX2.lemmaA_x2`; the last inequality is in the
  rational check), so `|b_j/j − b_k/k| ≤ b_j/j` and `|O_jk| w_k ≤ (8 j/9)(b_j/j) / ((k − j)(k + j))`. The sum over
  `21 ≤ k ≤ N` telescopes, with no `tsum`: `Σ_{k=21}^{20+n} 1/((k−j)(k+j)) + T_j(n)/(2j) = T_j(0)/(2j)`, where
  `T_j(n) = Σ_{i<2j} 1/(21 − j + n + i)`.
* **The rational check** `rowsLow_spec` (kernel `decide`, no `native_decide`): for each `j = 1..20`, the sum of the
  `k ≤ 20` upper bounds plus the tail bound is at most the lower bound of `(O_jj − 1/50) w_j`.

| Lean name | statement |
|---|---|
| `Bq_box` | `|Bq i j − cq i j| ≤ 2^-21`, every `i, j ≤ 20` |
| `oddM_diag`, `oddM_off` | the odd block in `Bq` entries |
| `tail_tele` | the telescoping identity above |
| `rowsLow_spec` | the rational check, `decide +kernel` |
| **`row_low`** | every `N`, every row `j ∈ {1..N}` with `j ≤ 20`: the `RowsX2` row inequality |
| `RowsHi` | named Prop: the `RowsX2` row inequalities for rows `j > 20` |
| **`rowsX2_of_hi`** | `RowsHi ⟹ RowsX2` |
| **`I_neg_ground_weil_hi`** | Connes's x = 2 ground state, every `N ≥ 1`: `I(t) < 0` given `RowsHi`, W2, W3 |

Float gate (not a certificate): project folder connes-h3-2026-11-19/PLAN_H3.md; with this file's tail bound the
smallest row margin `O_jj − 1/50 − load_j/w_j` is `0.026` at `j = 1` (`price_h32.py` in that folder).
No `sorry`, no new axiom.
-/

open Real Finset

noncomputable section

namespace ConnesCvS.OddRowsLow

open WindowSign WeilCvS WeilGround EveryNX2 OddRowTest

/-! ## 1. Rational data -/

/-- The radius of every `Bq` entry: `2^-21`. -/
def rq : ℚ := 1 / 2097152

/-- The rational centre of `Bq i j` (`i, j ≤ 20`): `(-1)^(i+j) M0_ij / 2^41`. -/
def cq (i j : ℕ) : ℚ := (-1) ^ (i + j) * (PsdCert.ent WeilX2N20.M0 i j : ℚ) / 2199023255552

/-- The centre of `Bq 0 j = 2 b_j / j`. -/
def cx (j : ℤ) : ℚ := cq 0 j.toNat

/-- The centre of `Bq j j = a_j + b_j / j`. -/
def cy (j : ℤ) : ℚ := cq j.toNat j.toNat

/-- The weights `wX2` over `ℚ`. -/
def wQ (k : ℤ) : ℚ := if k = 1 then 1 else if k = 2 then 13 / 50 else 4 / (9 * k)

/-- Upper bound of `|O_jk| w_k`, `j ≠ k ≤ 20`. -/
def Uq (j k : ℤ) : ℚ := j * k * (|cx j - cx k| + 2 * rq) / (|(j : ℚ) - k| * (j + k)) * wQ k

/-- `T_j(0) = Σ_{i < 2j} 1/(21 − j + i)`. -/
def TQ (j : ℤ) : ℚ := ∑ i ∈ range (2 * j).toNat, 1 / ((21 : ℚ) - j + i)

/-- **The rational row check** for `j = 1..20` (kernel `decide`, no `native_decide`): `b_k/k ≤ 2 b_j/j` for every
`k > 20`, and the sum of the `k ≤ 20` upper bounds plus the tail bound is at most the lower bound of
`(O_jj − 1/50) w_j`. -/
theorem rowsLow_spec : ∀ j ∈ Finset.Icc (1 : ℤ) 20,
    (106 / 420 / 21 : ℚ) ≤ cx j - rq ∧
    (∑ k ∈ (Finset.Icc (1 : ℤ) 20).erase j, Uq j k) + 2 / 9 * (cx j + rq) * TQ j ≤
      (cy j - cx j - 2 * rq - 1 / 50) * wQ j := by
  decide +kernel

/-! ## 2. The `Bq` box -/

theorem Bq_box {i j : ℕ} (hi : i ≤ 20) (hj : j ≤ 20) : |Bq i j - (cq i j : ℝ)| ≤ 1 / 2097152 := by
  have h := box ⟨i, by omega⟩ ⟨j, by omega⟩
  have hq := Bq_eq_Bre ⟨i, by omega⟩ ⟨j, by omega⟩
  simp only at h hq
  rw [hq]
  have hσ : |((-1 : ℝ) ^ (i + j))| = 1 := by simp
  have hc : ((cq i j : ℚ) : ℝ) = (-1) ^ (i + j) * (PsdCert.ent WeilX2N20.M0 i j : ℝ) / 2199023255552 := by
    simp only [cq]; push_cast; rfl
  rw [hc]
  push_cast at h
  generalize ClosingX2.Bre (Real.log 2) _ _ = B at h ⊢
  generalize ((PsdCert.ent WeilX2N20.M0 i j : ℤ) : ℝ) = e at h ⊢
  have : (-1 : ℝ) ^ (i + j) * B / 2 - (-1) ^ (i + j) * e / 2199023255552 =
      (-1) ^ (i + j) * (B - e / 1099511627776) / 2 := by ring
  rw [this, abs_div, abs_mul, hσ, one_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have : (1048576 : ℝ) / 1099511627776 / 2 = 1 / 2097152 := by norm_num
  linarith

lemma toNat_le {j : ℤ} (h1 : 1 ≤ j) (h2 : j ≤ 20) : j.toNat ≤ 20 := by omega

lemma x_box {j : ℤ} (h1 : 1 ≤ j) (h2 : j ≤ 20) : |Bq 0 j.toNat - (cx j : ℝ)| ≤ (rq : ℝ) := by
  have := Bq_box (i := 0) (by norm_num) (toNat_le h1 h2)
  simpa [cx, rq] using this

lemma y_box {j : ℤ} (h1 : 1 ≤ j) (h2 : j ≤ 20) : |Bq j.toNat j.toNat - (cy j : ℝ)| ≤ (rq : ℝ) := by
  have := Bq_box (toNat_le h1 h2) (toNat_le h1 h2)
  simpa [cy, rq] using this

/-! ## 3. The odd block in `Bq` entries -/

lemma bW_zero : bW 0 = 0 := by simpa using bW_nat 0 |>.trans bPos_zero

lemma Bq_cvs (n m : ℕ) : Bq n m = cvsMatrix aW bW n m + cvsMatrix aW bW n (-(m : ℤ)) := by
  unfold Bq; rw [bent_cvs]

/-- `b_j / j = Bq 0 j / 2`, `j ≥ 1`. -/
lemma bdiv_eq {j : ℤ} (hj : 1 ≤ j) : bW j / j = Bq 0 j.toNat / 2 := by
  rw [Bq_cvs]
  have hjn : ((j.toNat : ℕ) : ℤ) = j := by omega
  rw [hjn]
  have h0 : (0 : ℤ) ≠ j := by omega
  have h0' : (0 : ℤ) ≠ -j := by omega
  have hjr : (j : ℝ) ≠ 0 := by exact_mod_cast (show j ≠ 0 by omega)
  simp only [cvsMatrix, Nat.cast_zero, if_neg h0, if_neg h0', bW_zero, bW_odd]
  push_cast
  simp only [zero_sub, neg_neg, neg_div_neg_eq]
  ring

/-- `O_jj = Bq j j − Bq 0 j`. -/
lemma oddM_diag {j : ℤ} (hj : 1 ≤ j) : oddM aW bW j j = Bq j.toNat j.toNat - Bq 0 j.toNat := by
  have hb := bdiv_eq hj
  rw [Bq_cvs]
  have hjn : ((j.toNat : ℕ) : ℤ) = j := by omega
  rw [hjn]
  unfold oddM
  have hne : j ≠ -j := by omega
  have hjr : (j : ℝ) ≠ 0 := by exact_mod_cast (show j ≠ 0 by omega)
  have : cvsMatrix aW bW j (-j) = bW j / j := by
    simp only [cvsMatrix, if_neg hne, bW_odd]
    push_cast
    rw [sub_neg_eq_add, sub_neg_eq_add, ← two_mul, ← two_mul, mul_div_mul_left _ _ two_ne_zero]
  linarith

/-- `O_jk = jk (Bq 0 j − Bq 0 k)/((j − k)(j + k))`, `j ≠ k`. -/
lemma oddM_off {j k : ℤ} (hj : 1 ≤ j) (hk : 1 ≤ k) (hjk : j ≠ k) :
    oddM aW bW j k = j * k * (Bq 0 j.toNat - Bq 0 k.toNat) / (((j : ℝ) - k) * ((j : ℝ) + k)) := by
  rw [oddM_eq hj hk hjk (bW_odd k), bdiv_eq hj, bdiv_eq hk]
  ring

/-! ## 4. Rows `j ≤ 20`: entries `k ≤ 20` -/

lemma wQ_cast (k : ℤ) : ((wQ k : ℚ) : ℝ) = wX2 k := by
  unfold wQ wX2
  split_ifs <;> push_cast <;> ring

lemma term_le {j k : ℤ} (hj : j ∈ Finset.Icc (1 : ℤ) 20) (hk : k ∈ (Finset.Icc (1 : ℤ) 20).erase j) :
    |oddM aW bW j k| * wX2 k ≤ (Uq j k : ℝ) := by
  have hkj : k ≠ j := Finset.ne_of_mem_erase hk
  have hk' := Finset.mem_of_mem_erase hk
  rw [Finset.mem_Icc] at hj hk'
  rw [oddM_off hj.1 hk'.1 (Ne.symm hkj)]
  have hx := x_box hj.1 hj.2
  have hxk := x_box hk'.1 hk'.2
  have hjr : (0 : ℝ) < j := by exact_mod_cast (show (0 : ℤ) < j by omega)
  have hkr : (0 : ℝ) < k := by exact_mod_cast (show (0 : ℤ) < k by omega)
  have hd : (0 : ℝ) < |(j : ℝ) - k| := abs_pos.mpr (sub_ne_zero.mpr (by exact_mod_cast (Ne.symm hkj)))
  have hw : 0 ≤ wX2 k := (wX2_pos hk'.1).le
  unfold Uq
  push_cast
  rw [wQ_cast]
  apply mul_le_mul_of_nonneg_right _ hw
  rw [abs_div, abs_mul, abs_mul, abs_mul, abs_of_pos hjr, abs_of_pos hkr, abs_of_pos (by linarith : (0 : ℝ) < j + k)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have : |Bq 0 j.toNat - Bq 0 k.toNat| ≤ |(cx j : ℝ) - cx k| + |Bq 0 j.toNat - cx j| + |Bq 0 k.toNat - cx k| := by
    have e : Bq 0 j.toNat - Bq 0 k.toNat = ((cx j : ℝ) - cx k) + (Bq 0 j.toNat - cx j) - (Bq 0 k.toNat - cx k) := by
      ring
    rw [e]
    exact (abs_sub _ _).trans (by linarith [abs_add_le ((cx j : ℝ) - cx k) (Bq 0 j.toNat - cx j)])
  linarith

/-! ## 5. Rows `j ≤ 20`: the tail `k > 20` -/

/-- `T_j(n) = Σ_{i<2j} 1/(21 − j + n + i)`. -/
def Tj (j : ℕ) (n : ℕ) : ℝ := ∑ i ∈ range (2 * j), 1 / ((21 : ℝ) - j + n + i)

lemma Tj_nonneg {j : ℕ} (hj : j ≤ 20) (n : ℕ) : 0 ≤ Tj j n := by
  unfold Tj
  refine Finset.sum_nonneg fun i _ => ?_
  have : (j : ℝ) ≤ 20 := by exact_mod_cast hj
  have : (0 : ℝ) ≤ n := n.cast_nonneg
  have : (0 : ℝ) ≤ i := i.cast_nonneg
  apply div_nonneg zero_le_one; linarith

lemma Icc_succ (n : ℕ) : Finset.Icc (21 : ℤ) (20 + (n + 1 : ℕ)) = insert (21 + n : ℤ) (Finset.Icc (21 : ℤ) (20 + n)) := by
  ext m; simp only [Finset.mem_insert, Finset.mem_Icc]; push_cast; omega

/-- The telescoping identity: `Σ_{k=21}^{20+n} 1/((k−j)(k+j)) + T_j(n)/(2j) = T_j(0)/(2j)`. -/
theorem tail_tele {j : ℕ} (hj1 : 1 ≤ j) (hj : j ≤ 20) (n : ℕ) :
    ∑ k ∈ Finset.Icc (21 : ℤ) (20 + n), 1 / (((k : ℝ) - j) * ((k : ℝ) + j)) + Tj j n / (2 * j) =
      Tj j 0 / (2 * j) := by
  induction n with
  | zero =>
    have : Finset.Icc (21 : ℤ) (20 + ((0 : ℕ) : ℤ)) = ∅ := by
      ext m; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; push_cast; omega
    rw [this, Finset.sum_empty, zero_add]
  | succ n ih =>
    rw [Icc_succ, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
    obtain ⟨m, hm⟩ : ∃ m, 2 * j = m + 1 := ⟨2 * j - 1, by omega⟩
    have hjr : (j : ℝ) ≤ 20 := by exact_mod_cast hj
    have hj1r : (1 : ℝ) ≤ j := by exact_mod_cast hj1
    have hnr : (0 : ℝ) ≤ n := n.cast_nonneg
    set a : ℝ := 21 - j + n with ha
    have hapos : 0 < a := by linarith
    have hm' : ((m : ℕ) : ℝ) = 2 * j - 1 := by
      have : ((m + 1 : ℕ) : ℝ) = ((2 * j : ℕ) : ℝ) := by rw [hm]
      push_cast at this; linarith
    have hTn : Tj j n = ∑ i ∈ range m, 1 / (a + 1 + i) + 1 / a := by
      unfold Tj; rw [hm, Finset.sum_range_succ']
      congr 1
      · refine Finset.sum_congr rfl fun i _ => ?_
        push_cast; rw [ha]; ring
      · push_cast; rw [ha]; ring
    have hTn1 : Tj j (n + 1) = ∑ i ∈ range m, 1 / (a + 1 + i) + 1 / (a + 2 * j) := by
      unfold Tj; rw [hm, Finset.sum_range_succ]
      congr 1
      · refine Finset.sum_congr rfl fun i _ => ?_
        push_cast; rw [ha]; ring
      · rw [hm']; push_cast; rw [ha]; ring
    have hk : ((21 + n : ℤ) : ℝ) = a + j := by push_cast; ring
    rw [hk, hTn1]
    rw [hTn] at ih
    have h1 : a + j - j = a := by ring
    have h2 : a + j + j = a + 2 * j := by ring
    rw [h1, h2]
    have hj0 : (0 : ℝ) < j := by linarith
    have hb : 0 < a + 2 * j := by linarith
    rw [← ih]
    field_simp
    ring

theorem tail_le {j : ℕ} (hj1 : 1 ≤ j) (hj : j ≤ 20) (N : ℕ) :
    ∑ k ∈ Finset.Icc (21 : ℤ) N, 1 / (((k : ℝ) - j) * ((k : ℝ) + j)) ≤ Tj j 0 / (2 * j) := by
  have hj0 : (0 : ℝ) < j := by exact_mod_cast hj1
  rcases le_or_gt N 20 with hN | hN
  · have : Finset.Icc (21 : ℤ) N = ∅ := by
      ext m; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
    rw [this, Finset.sum_empty]
    exact div_nonneg (Tj_nonneg hj 0) (by positivity)
  · obtain ⟨n, rfl⟩ : ∃ n, N = 20 + n := ⟨N - 20, by omega⟩
    have := tail_tele hj1 hj n
    push_cast at this ⊢
    have := div_nonneg (Tj_nonneg hj n) (by positivity : (0 : ℝ) ≤ 2 * j)
    linarith

lemma TQ_cast {j : ℕ} : ((TQ j : ℚ) : ℝ) = Tj j 0 := by
  unfold TQ Tj
  have : (2 * (j : ℤ)).toNat = 2 * j := by omega
  rw [this]
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

/-- `|O_jk| w_k ≤ (8 j / 9)(b_j/j)/((k − j)(k + j))` for `j ≤ 20 < k`, given `b_k/k ≤ 2 b_j/j`. -/
lemma tail_term {j k : ℤ} (hj : 1 ≤ j) (hk : 21 ≤ k) (hjk : j ≤ 20)
    (hbig : (106 / 420 / 21 : ℝ) ≤ 2 * (bW j / j)) :
    |oddM aW bW j k| * wX2 k ≤ 8 * j / 9 * (bW j / j) * (1 / (((k : ℝ) - j) * ((k : ℝ) + j))) := by
  have hkj : j ≠ k := by omega
  rw [oddM_eq hj (by omega) hkj (bW_odd k)]
  have hjr : (0 : ℝ) < j := by exact_mod_cast (show (0 : ℤ) < j by omega)
  have hkr : (21 : ℝ) ≤ k := by exact_mod_cast hk
  have hjk' : (j : ℝ) ≤ 20 := by exact_mod_cast hjk
  have hA := LemmaAX2.lemmaA_x2.2.2 k (by omega)
  rw [abs_le] at hA
  have hk1 : (1 : ℝ) / 20 / k ≤ 1 / 420 := by
    rw [div_div, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hbk0 : 0 ≤ bW k / k := div_nonneg (by linarith) (by linarith)
  have hbk1 : bW k / k ≤ 106 / 420 / 21 := by
    rw [div_le_iff₀ (by linarith)]
    have : bW k ≤ 106 / 420 := by linarith
    have : (106 / 420 / 21 : ℝ) * 21 ≤ 106 / 420 / 21 * k := by
      apply mul_le_mul_of_nonneg_left hkr (by norm_num)
    nlinarith
  set β := bW j / j
  have hd : |β - bW k / k| ≤ β := by rw [abs_le]; constructor <;> linarith
  have hw : wX2 k = 4 / (9 * k) := by
    unfold wX2; rw [if_neg (by omega), if_neg (by omega)]
  rw [hw]
  have hneg : ((j : ℝ) - k) * ((j : ℝ) + k) = -(((k : ℝ) - j) * ((k : ℝ) + j)) := by ring
  have hpos : 0 < ((k : ℝ) - j) * ((k : ℝ) + j) := by nlinarith
  rw [hneg, div_neg, abs_neg, abs_div, abs_of_pos hpos, abs_mul, abs_mul, abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hjr, abs_of_pos (by linarith : (0 : ℝ) < k)]
  have hβ : 0 ≤ β := le_trans (abs_nonneg _) hd
  have e : 2 * j * k * |β - bW k / k| / (((k : ℝ) - j) * ((k : ℝ) + j)) * (4 / (9 * k)) =
      8 * j / 9 * |β - bW k / k| * (1 / (((k : ℝ) - j) * ((k : ℝ) + j))) := by
    field_simp
    ring
  rw [e]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact mul_le_mul_of_nonneg_left hd (by positivity)

/-! ## 6. Rows `j ≤ 20` -/

/-- **Every row `j ≤ 20` of `RowsX2`, every `N`, no hypothesis.** -/
theorem row_low {N : ℕ} {j : ℤ} (hj : j ∈ pos N) (hj20 : j ≤ 20) :
    ∑ k ∈ (pos N).erase j, |oddM aW bW j k| * wX2 k ≤ (oddM aW bW j j - 1 / 50) * wX2 j := by
  have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
  have hjI : j ∈ Finset.Icc (1 : ℤ) 20 := Finset.mem_Icc.mpr ⟨hj1, hj20⟩
  obtain ⟨hbigQ, hrowQ⟩ := rowsLow_spec j hjI
  set f : ℤ → ℝ := fun k => |oddM aW bW j k| * wX2 k with hf
  have hf0 : ∀ k, 1 ≤ k → 0 ≤ f k := fun k hk => mul_nonneg (abs_nonneg _) (wX2_pos hk).le
  set A := (Finset.Icc (1 : ℤ) 20).erase j
  set B := Finset.Icc (21 : ℤ) N
  -- split the row into k ≤ 20 and k > 20
  have hsub : (pos N).erase j ⊆ A ∪ B := by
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
  have hsplit : ∑ k ∈ (pos N).erase j, f k ≤ ∑ k ∈ A, f k + ∑ k ∈ B, f k := by
    rw [← Finset.sum_union hdisj]
    refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun k hk _ => hf0 k ?_
    rcases Finset.mem_union.mp hk with h | h
    · exact (Finset.mem_Icc.mp (Finset.mem_of_mem_erase h)).1
    · have := (Finset.mem_Icc.mp h).1; omega
  -- k ≤ 20
  have hA : ∑ k ∈ A, f k ≤ ((∑ k ∈ A, Uq j k : ℚ) : ℝ) := by
    push_cast
    exact Finset.sum_le_sum fun k hk => term_le hjI hk
  -- k > 20
  have hx := abs_le.mp (x_box hj1 hj20)
  have hbd := bdiv_eq hj1
  have hbig : (106 / 420 / 21 : ℝ) ≤ 2 * (bW j / j) := by
    rw [hbd]
    have : ((106 / 420 / 21 : ℚ) : ℝ) ≤ ((cx j - rq : ℚ) : ℝ) := by exact_mod_cast hbigQ
    push_cast at this
    linarith
  obtain ⟨jn, rfl⟩ : ∃ jn : ℕ, j = jn := ⟨j.toNat, by omega⟩
  have hjn1 : 1 ≤ jn := by omega
  have hjn20 : jn ≤ 20 := by omega
  have hjr : (0 : ℝ) < jn := by exact_mod_cast hjn1
  have hB : ∑ k ∈ B, f k ≤ 2 / 9 * Bq 0 (jn : ℤ).toNat * Tj jn 0 := by
    calc ∑ k ∈ B, f k ≤ ∑ k ∈ B, 8 * (jn : ℤ) / 9 * (bW jn / (jn : ℤ)) * (1 / (((k : ℝ) - jn) * ((k : ℝ) + jn))) := by
          refine Finset.sum_le_sum fun k hk => ?_
          have := (Finset.mem_Icc.mp hk).1
          simpa using tail_term hj1 this hj20 hbig
      _ = 8 * (jn : ℝ) / 9 * (bW jn / (jn : ℤ)) *
            ∑ k ∈ B, 1 / (((k : ℝ) - jn) * ((k : ℝ) + jn)) := by
          rw [Finset.mul_sum]; push_cast; rfl
      _ ≤ 8 * (jn : ℝ) / 9 * (bW jn / (jn : ℤ)) * (Tj jn 0 / (2 * jn)) := by
          apply mul_le_mul_of_nonneg_left (tail_le hjn1 hjn20 N)
          have : 0 ≤ bW jn / (jn : ℤ) := by
            have : (0 : ℝ) < 106 / 420 / 21 := by norm_num
            linarith
          positivity
      _ = 2 / 9 * Bq 0 (jn : ℤ).toNat * Tj jn 0 := by
          rw [hbd]; field_simp; ring
  have hTn := Tj_nonneg hjn20 0
  have hB' : ∑ k ∈ B, f k ≤ ((2 / 9 * (cx jn + rq) * TQ jn : ℚ) : ℝ) := by
    push_cast
    rw [TQ_cast]
    refine hB.trans ?_
    apply mul_le_mul_of_nonneg_right _ hTn
    linarith [hx.2]
  -- the right-hand side
  have hy := abs_le.mp (y_box hj1 hj20)
  have hR : (((cy jn - cx jn - 2 * rq - 1 / 50) * wQ jn : ℚ) : ℝ) ≤ (oddM aW bW jn jn - 1 / 50) * wX2 jn := by
    push_cast
    rw [wQ_cast, oddM_diag hj1]
    apply mul_le_mul_of_nonneg_right _ (wX2_pos hj1).le
    linarith [hx.1, hx.2, hy.1, hy.2]
  have hQ : ((((∑ k ∈ A, Uq jn k) + 2 / 9 * (cx jn + rq) * TQ jn : ℚ)) : ℝ) ≤
      (((cy jn - cx jn - 2 * rq - 1 / 50) * wQ jn : ℚ) : ℝ) := by exact_mod_cast hrowQ
  push_cast at hQ hA hB' hR
  linarith

/-! ## 7. `RowsX2` reduced to the rows `j > 20` -/

/-- **The named Prop left by this rung**: the `RowsX2` row inequalities for the rows `j > 20`. -/
def RowsHi : Prop :=
  ∀ N : ℕ, ∀ j ∈ pos N, 20 < j →
    ∑ k ∈ (pos N).erase j, |oddM aW bW j k| * wX2 k ≤ (oddM aW bW j j - 1 / 50) * wX2 j

/-- **`RowsHi ⟹ RowsX2`.** -/
theorem rowsX2_of_hi (h : RowsHi) : RowsX2 := by
  intro N j hj
  rcases le_or_gt j 20 with h20 | h20
  · exact row_low hj h20
  · exact h N j hj h20

/-- **The x = 2 chain with H3 replaced by `RowsHi`** (rows `j > 20` only): for every `N ≥ 1` Connes's x = 2 form
truncated at `N` has an even ground state `ξ ≠ 0` (`ξ_0 ≥ 0`), and it has `I(t) < 0` at every zero `t > 0` of `F_N`
off the lattice, given `RowsHi`, W2 and W3 (named Props). -/
theorem I_neg_ground_weil_hi {N : ℕ} (hN : 1 ≤ N) :
    ∃ (ξ : ℤ → ℝ) (μ : ℝ), (∀ i : ℤ, ξ (-i) = ξ i) ∧ WeilEig N ξ μ ∧ (∃ i ∈ idx N, ξ i ≠ 0) ∧ 0 ≤ ξ 0 ∧
      ∀ {t : ℝ}, 0 < t → RowsHi → WindowW2 N ξ → WindowW3 N ξ →
        Real.sin (t * (Real.log 2 / 2)) ≠ 0 →
        ∫ y in (-(Real.log 2 / 2))..(Real.log 2 / 2),
          SineForm.cosPoly (Real.log 2) N (endA ξ) y * Real.cos (t * y) = 0 →
        Isum (Real.log 2) t N ξ < 0 := by
  obtain ⟨ξ, μ, hev, hW, hne, h0, hI⟩ := I_neg_ground_weil_rows hN
  exact ⟨ξ, μ, hev, hW, hne, h0, fun ht hR W2 W3 hlat hF => hI ht (rowsX2_of_hi hR) W2 W3 hlat hF⟩

end ConnesCvS.OddRowsLow
