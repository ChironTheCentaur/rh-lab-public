import ConnesCvS.OddRowsLow
import ConnesCvS.DiagLower

/-!
# Lean rung H3-4: the rows `j > 20` of `RowsX2`, and H3 for Connes's x = 2 form at every `N`

`OddRowsLow.RowsHi` is the family of weighted row inequalities

    Σ_{k ∈ {1..N}, k ≠ j} |O_jk| w_k ≤ (O_jj − 1/50) w_j,     j > 20,

for the odd block `O = oddM aW bW` of Connes's x = 2 form and the weights `wX2` (`1`, `13/50`, `4/(9k)`). This file
proves it with no hypothesis, closing H3: `oddPD_x2` (the odd block minus the even ground eigenvalue is positive
definite, every `N ≥ 1`), and the x = 2 chain now rests on W2 and W3 alone (`I_neg_ground_weil_W23`).

Write `β_k = b_k / k`. For a row `j ≥ 21`:

* **Diagonal.** `O_jj = a_j − β_j ≥ log j + 0.3665 − 0.7/j − (1/4 + 1/(20 j))/j` (`DiagLower.diag_lower_num`,
  `LemmaAX2.lemmaA_x2`).
* **k = 1, 2.** `0 ≤ β_j ≤ β_k`, so `|O_jk| ≤ 2 j b_k / (j² − k²)`; `b_1 = Bq 0 1 / 2`, `b_2 = Bq 0 2` enclosed to
  `2^-21` (`OddRowTest.Bq01`, `Bq02` below).
* **k ≥ 3, k ≠ j.** `|β_j − β_k| ≤ |k − j|/(4jk) + (1/20)(1/j² + 1/k²)` (`lemmaA_x2` twice), hence
  `|O_jk| w_k ≤ (2/9)/(k(j + k)) + (2/(45 j))(1/k² + 2/(k |j − k|))` (`term_hi`).
* **Sums, finite, no `tsum`.** `Σ_{k=1}^{N} 1/(k(j + k)) ≤ H_j / j` (telescoping, `p1_le`); `Σ_{k=3}^{N} 1/k² ≤ 1/2`
  (`p2_le`); `Σ_{k ≠ j} 1/(k |j − k|) ≤ 3 H_j / j` (`p3_low`, `p3_up`); `H_j ≤ 1 + log j` (mathlib
  `harmonic_le_one_add_log`).
* **The final inequality** is linear in `L = log j` with slope `4/9` on the right and `2/9 + 12/945` on the left;
  it holds once `L ≥ 1.91`, and `log j ≥ log 8 > 2.07`.

| Lean name | statement |
|---|---|
| `Hz_le` | `Σ_{k=1}^{n} 1/k ≤ 1 + log n` |
| `p1_le` | `Σ_{k=1}^{N} 1/(k(j + k)) ≤ H_j / j` |
| `p2_le` | `Σ_{k=3}^{N} 1/k² ≤ 1/2` |
| `p3_low`, `p3_up` | `Σ_{k=1}^{j-1} 1/(k(j − k)) ≤ 2 H_j / j`, `Σ_{k=j+1}^{N} 1/(k(k − j)) ≤ H_j / j` |
| `term_hi` | the per-entry bound for `k ≥ 3` |
| **`row_hi`** | every row `j > 20` of every `N`: the `RowsX2` row inequality |
| **`rowsHi`** | `RowsHi`, no hypothesis |
| **`rowsX2`** | `RowsX2`, no hypothesis |
| **`oddPD_x2`** | H3 = `OddPD N aW bW μ` for the even ground eigenvalue `μ`, every `N ≥ 1` |
| **`I_neg_ground_weil_W23`** | Connes's x = 2 ground state, every `N ≥ 1`: `I(t) < 0` given only W2, W3 |

Float gate (not a certificate): project folder connes-h3-2026-11-19/gate/price_h34.py; the bound chain's margin is
`0.239/j` at `j = 21` and grows like `0.21 log j / j`.
No `sorry`, no new axiom.
-/

open Real Finset

noncomputable section

namespace ConnesCvS.OddRowsHi

open WindowSign WeilCvS WeilGround EveryNX2 OddRowTest OddRowsLow

/-! ## 1. Harmonic sums over integer intervals -/

/-- `H_n = Σ_{k=1}^{n} 1/k`, over the integer interval `[1, n]`. -/
def Hz (n : ℕ) : ℝ := ∑ k ∈ Finset.Icc (1 : ℤ) n, 1 / (k : ℝ)

lemma Icc_one_succ (n : ℕ) :
    Finset.Icc (1 : ℤ) ((n + 1 : ℕ) : ℤ) = insert ((n : ℤ) + 1) (Finset.Icc (1 : ℤ) n) := by
  ext m; simp only [Finset.mem_insert, Finset.mem_Icc]; push_cast; omega

lemma Hz_eq (n : ℕ) : Hz n = (harmonic n : ℝ) := by
  induction n with
  | zero =>
    have : Finset.Icc (1 : ℤ) ((0 : ℕ) : ℤ) = ∅ := by
      ext m; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; push_cast; omega
    simp [Hz]
  | succ n ih =>
    unfold Hz at ih ⊢
    rw [Icc_one_succ, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), ih, harmonic_succ]
    push_cast; ring

lemma Hz_le (n : ℕ) : Hz n ≤ 1 + Real.log n := by
  rw [Hz_eq]; exact harmonic_le_one_add_log n

lemma Hz_nonneg (n : ℕ) : 0 ≤ Hz n := by
  unfold Hz
  refine Finset.sum_nonneg fun k hk => ?_
  have : (1 : ℝ) ≤ k := by exact_mod_cast (Finset.mem_Icc.mp hk).1
  exact div_nonneg zero_le_one (by linarith)

/-- `R_j(N) = Σ_{i<j} 1/(N + 1 + i)`. -/
def Rj (j N : ℕ) : ℝ := ∑ i ∈ range j, 1 / ((N : ℝ) + 1 + i)

lemma Rj_nonneg (j N : ℕ) : 0 ≤ Rj j N := by
  unfold Rj
  exact Finset.sum_nonneg fun i _ => div_nonneg zero_le_one (by positivity)

lemma Rj_zero (j : ℕ) : Rj j 0 = Hz j := by
  rw [Hz_eq]; unfold Rj harmonic
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [one_div]; ring_nf

/-- The telescoping identity `Σ_{k=1}^{N} 1/(k(j + k)) + R_j(N)/j = R_j(0)/j`. -/
theorem tele1 {j : ℕ} (hj : 1 ≤ j) (N : ℕ) :
    ∑ k ∈ Finset.Icc (1 : ℤ) N, 1 / ((k : ℝ) * ((j : ℝ) + k)) + Rj j N / j = Rj j 0 / j := by
  induction N with
  | zero =>
    have : Finset.Icc (1 : ℤ) ((0 : ℕ) : ℤ) = ∅ := by
      ext m; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; push_cast; omega
    rw [this, Finset.sum_empty, zero_add]
  | succ N ih =>
    rw [Icc_one_succ, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
    obtain ⟨m, hm⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
    have hj0 : (0 : ℝ) < j := by exact_mod_cast hj
    have hNr : (0 : ℝ) ≤ N := N.cast_nonneg
    have hNr' : (0 : ℝ) < (N : ℝ) + 1 := by linarith
    have hRN : Rj j N = 1 / ((N : ℝ) + 1) + ∑ i ∈ range m, 1 / ((N : ℝ) + 2 + i) := by
      unfold Rj; rw [hm, Finset.sum_range_succ', add_comm]
      congr 1
      · push_cast; try ring_nf
      · refine Finset.sum_congr rfl fun i _ => ?_
        push_cast; try ring_nf
    have hRN1 : Rj j (N + 1) = ∑ i ∈ range m, 1 / ((N : ℝ) + 2 + i) + 1 / ((N : ℝ) + 1 + j) := by
      unfold Rj; rw [hm, Finset.sum_range_succ]
      congr 1
      · refine Finset.sum_congr rfl fun i _ => ?_
        push_cast; try ring_nf
      · push_cast; try ring_nf
    have hk : (((N : ℤ) + 1 : ℤ) : ℝ) = (N : ℝ) + 1 := by push_cast; ring
    rw [hk, hRN1]
    rw [hRN] at ih
    have hb : 0 < (j : ℝ) + ((N : ℝ) + 1) := by linarith
    have hb' : 0 < (N : ℝ) + 1 + j := by linarith
    rw [← ih]
    field_simp
    ring

/-- `Σ_{k=1}^{N} 1/(k(j + k)) ≤ H_j / j`. -/
theorem p1_le {j : ℕ} (hj : 1 ≤ j) (N : ℕ) :
    ∑ k ∈ Finset.Icc (1 : ℤ) N, 1 / ((k : ℝ) * ((j : ℝ) + k)) ≤ Hz j / j := by
  have h := tele1 hj N
  rw [Rj_zero] at h
  have hj0 : (0 : ℝ) < j := by exact_mod_cast hj
  have := div_nonneg (Rj_nonneg j N) hj0.le
  linarith

lemma Icc_three_succ (n : ℕ) :
    Finset.Icc (3 : ℤ) ((2 + (n + 1) : ℕ) : ℤ) = insert ((3 : ℤ) + n) (Finset.Icc (3 : ℤ) ((2 + n : ℕ) : ℤ)) := by
  ext m; simp only [Finset.mem_insert, Finset.mem_Icc]; push_cast; omega

lemma p2_aux (n : ℕ) :
    ∑ k ∈ Finset.Icc (3 : ℤ) ((2 + n : ℕ) : ℤ), 1 / (k : ℝ) ^ 2 + 1 / ((2 : ℝ) + n) ≤ 1 / 2 := by
  induction n with
  | zero =>
    have : Finset.Icc (3 : ℤ) ((2 + 0 : ℕ) : ℤ) = ∅ := by
      ext m; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; push_cast; omega
    rw [this, Finset.sum_empty]; norm_num
  | succ n ih =>
    rw [Icc_three_succ, Finset.sum_insert (by simp only [Finset.mem_Icc]; push_cast; omega)]
    have hn : (0 : ℝ) ≤ n := n.cast_nonneg
    have key : 1 / (((3 : ℤ) + n : ℤ) : ℝ) ^ 2 + 1 / ((2 : ℝ) + (n + 1 : ℕ)) ≤ 1 / ((2 : ℝ) + n) := by
      push_cast
      rw [div_add_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    linarith

/-- `Σ_{k=3}^{N} 1/k² ≤ 1/2`. -/
theorem p2_le (N : ℕ) : ∑ k ∈ Finset.Icc (3 : ℤ) N, 1 / (k : ℝ) ^ 2 ≤ 1 / 2 := by
  rcases le_or_gt N 2 with hN | hN
  · have : Finset.Icc (3 : ℤ) N = ∅ := by
      ext m; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
    rw [this, Finset.sum_empty]; norm_num
  · obtain ⟨n, rfl⟩ : ∃ n, N = 2 + n := ⟨N - 2, by omega⟩
    have := p2_aux n
    have : (0 : ℝ) ≤ 1 / ((2 : ℝ) + n) := by positivity
    linarith

/-- `Σ_{k=1}^{j-1} 1/(k(j − k)) ≤ 2 H_j / j`. -/
theorem p3_low {j : ℕ} (hj : 1 ≤ j) :
    ∑ k ∈ Finset.Icc (1 : ℤ) ((j : ℤ) - 1), 1 / ((k : ℝ) * ((j : ℝ) - k)) ≤ 2 * Hz j / j := by
  have hj0 : (0 : ℝ) < j := by exact_mod_cast hj
  set s := Finset.Icc (1 : ℤ) ((j : ℤ) - 1)
  have hsplit : ∀ k ∈ s, 1 / ((k : ℝ) * ((j : ℝ) - k)) = (1 / j) * (1 / (k : ℝ)) + (1 / j) * (1 / ((j : ℝ) - k)) := by
    intro k hk
    have hk' := Finset.mem_Icc.mp hk
    have h1 : (0 : ℝ) < k := by exact_mod_cast (show (0 : ℤ) < k by omega)
    have h2 : (0 : ℝ) < (j : ℝ) - k := by
      have : (k : ℝ) < (j : ℤ) := by exact_mod_cast (show k < (j : ℤ) by omega)
      push_cast at this; linarith
    field_simp
    ring
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hrefl : ∑ k ∈ s, 1 / ((j : ℝ) - k) = ∑ k ∈ s, 1 / (k : ℝ) := by
    refine Finset.sum_nbij' (fun k => (j : ℤ) - k) (fun k => (j : ℤ) - k) ?_ ?_ ?_ ?_ ?_
    · intro k hk; simp only [s, Finset.mem_coe, Finset.mem_Icc] at hk ⊢; omega
    · intro k hk; simp only [s, Finset.mem_coe, Finset.mem_Icc] at hk ⊢; omega
    · intro k _; simp
    · intro k _; simp
    · intro k _; push_cast; ring_nf
  rw [hrefl]
  have hsub : ∑ k ∈ s, 1 / (k : ℝ) ≤ Hz j := by
    unfold Hz
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
    · intro k hk; simp only [s, Finset.mem_Icc] at hk ⊢; omega
    · intro k hk _
      have : (1 : ℝ) ≤ k := by exact_mod_cast (Finset.mem_Icc.mp hk).1
      exact div_nonneg zero_le_one (by linarith)
  set T := ∑ k ∈ s, 1 / (k : ℝ)
  have e : 1 / (j : ℝ) * T + 1 / (j : ℝ) * T = 2 * T / j := by ring
  rw [e]
  exact div_le_div_of_nonneg_right (by linarith) hj0.le

/-- `Σ_{k=j+1}^{N} 1/(k(k − j)) ≤ H_j / j`, `N ≥ j`. -/
theorem p3_up {j N : ℕ} (hj : 1 ≤ j) (hjN : j ≤ N) :
    ∑ k ∈ Finset.Icc ((j : ℤ) + 1) N, 1 / ((k : ℝ) * ((k : ℝ) - j)) ≤ Hz j / j := by
  have hshift : ∑ k ∈ Finset.Icc ((j : ℤ) + 1) N, 1 / ((k : ℝ) * ((k : ℝ) - j)) =
      ∑ m ∈ Finset.Icc (1 : ℤ) ((N - j : ℕ) : ℤ), 1 / ((m : ℝ) * ((j : ℝ) + m)) := by
    refine Finset.sum_nbij' (fun k => k - j) (fun m => m + j) ?_ ?_ ?_ ?_ ?_
    · intro k hk; simp only [Finset.mem_coe, Finset.mem_Icc] at hk ⊢; push_cast [hjN]; omega
    · intro m hm; simp only [Finset.mem_coe, Finset.mem_Icc] at hm ⊢; push_cast [hjN] at hm; omega
    · intro k _; simp
    · intro m _; simp
    · intro k _; push_cast; ring_nf
  rw [hshift]
  exact p1_le hj _

/-! ## 2. The entries of a row `j > 20` -/

/-- `O_jj = a_j − b_j / j`. -/
lemma oddM_diag_ab {j : ℤ} (hj : 1 ≤ j) : oddM aW bW j j = aW j - bW j / j := by
  unfold oddM
  have hne : j ≠ -j := by omega
  have h1 : cvsMatrix aW bW j j = aW j := by simp [cvsMatrix]
  have h2 : cvsMatrix aW bW j (-j) = bW j / j := by
    simp only [cvsMatrix, if_neg hne, bW_odd]
    push_cast
    rw [sub_neg_eq_add, sub_neg_eq_add, ← two_mul, ← two_mul, mul_div_mul_left _ _ two_ne_zero]
  rw [h1, h2]

/-- `Bq 0 2 = b_2`, enclosed to `2^-21`. -/
lemma Bq02 : |Bq 0 2 - 528019367016 / 2199023255552| ≤ 1 / 2097152 := by
  have h := box 0 2
  have e : PsdCert.ent WeilX2N20.M0 ((0 : Fin 21) : ℕ) ((2 : Fin 21) : ℕ) = 528019367016 := by decide
  rw [e] at h
  have hq := Bq_eq_Bre 0 2
  norm_num at hq
  rw [hq]; push_cast at h ⊢
  rw [abs_le] at h ⊢; constructor <;> linarith [h.1, h.2]

/-- `|b_n − 1/4| ≤ (1/20)/n`. -/
lemma bA {n : ℤ} (hn : 1 ≤ n) : |bW n - 1 / 4| ≤ 1 / 20 / n := LemmaAX2.lemmaA_x2.2.2 n hn

/-- `0 ≤ β_j ≤ (1/4 + 1/420)/21` for `j ≥ 21`. -/
lemma beta_small {j : ℤ} (hj : 21 ≤ j) : 0 ≤ bW j / j ∧ bW j / j ≤ (1 / 4 + 1 / 420) / 21 := by
  have hA := abs_le.mp (bA (show 1 ≤ j by omega))
  have hjr : (21 : ℝ) ≤ j := by exact_mod_cast hj
  have h1 : (1 : ℝ) / 20 / j ≤ 1 / 420 := by
    rw [div_div, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hb0 : 0 ≤ bW j := by linarith
  have hb1 : bW j ≤ 1 / 4 + 1 / 420 := by linarith
  refine ⟨div_nonneg hb0 (by linarith), ?_⟩
  rw [div_le_div_iff₀ (by linarith) (by norm_num)]
  nlinarith

/-- `|β_j − β_k| ≤ |k − j|/(4jk) + (1/20)(1/j² + 1/k²)`. -/
lemma beta_diff {j k : ℤ} (hj : 1 ≤ j) (hk : 1 ≤ k) :
    |bW j / j - bW k / k| ≤ |(k : ℝ) - j| / (4 * j * k) + 1 / 20 * (1 / (j : ℝ) ^ 2 + 1 / (k : ℝ) ^ 2) := by
  have hjr : (0 : ℝ) < j := by exact_mod_cast (show (0 : ℤ) < j by omega)
  have hkr : (0 : ℝ) < k := by exact_mod_cast (show (0 : ℤ) < k by omega)
  have e : bW j / j - bW k / k = ((k : ℝ) - j) / (4 * j * k) + (bW j - 1 / 4) / j - (bW k - 1 / 4) / k := by
    field_simp; ring
  rw [e]
  have hj' : |(bW j - 1 / 4) / j| ≤ 1 / 20 * (1 / (j : ℝ) ^ 2) := by
    rw [abs_div, abs_of_pos hjr, div_le_iff₀ hjr]
    have := bA hj
    calc |bW j - 1 / 4| ≤ 1 / 20 / j := this
      _ = 1 / 20 * (1 / (j : ℝ) ^ 2) * j := by field_simp
  have hk' : |(bW k - 1 / 4) / k| ≤ 1 / 20 * (1 / (k : ℝ) ^ 2) := by
    rw [abs_div, abs_of_pos hkr, div_le_iff₀ hkr]
    have := bA hk
    calc |bW k - 1 / 4| ≤ 1 / 20 / k := this
      _ = 1 / 20 * (1 / (k : ℝ) ^ 2) * k := by field_simp
  have h0 : |((k : ℝ) - j) / (4 * j * k)| = |(k : ℝ) - j| / (4 * j * k) := by
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 4 * j * k)]
  calc |((k : ℝ) - j) / (4 * j * k) + (bW j - 1 / 4) / j - (bW k - 1 / 4) / k|
      ≤ |((k : ℝ) - j) / (4 * j * k)| + |(bW j - 1 / 4) / j| + |(bW k - 1 / 4) / k| := by
        refine (abs_sub _ _).trans ?_
        linarith [abs_add_le (((k : ℝ) - j) / (4 * j * k)) ((bW j - 1 / 4) / j)]
    _ ≤ _ := by rw [h0]; linarith

/-- The real-number core of `term_hi`. -/
lemma core {j k t : ℝ} (hj : 0 < j) (hk : 0 < k) (hjk : j ≠ k) (ht0 : 0 ≤ t)
    (ht : t ≤ |k - j| / (4 * j * k) + 1 / 20 * (1 / j ^ 2 + 1 / k ^ 2)) :
    2 * j * k * t / (|j - k| * (j + k)) * (4 / (9 * k)) ≤
      2 / 9 * (1 / (k * (j + k))) + 2 / (45 * j) * (1 / k ^ 2 + 2 * (1 / (k * |j - k|))) := by
  set d := |j - k| with hd
  have hd0 : 0 < d := abs_pos.mpr (sub_ne_zero.mpr hjk)
  have hkj : |k - j| = d := abs_sub_comm k j
  rw [hkj] at ht
  have hjk' : j - k ≤ d := le_abs_self _
  have e1 : 2 * j * k * t / (d * (j + k)) * (4 / (9 * k)) = 8 * j * t / (9 * d * (j + k)) := by
    field_simp; ring
  rw [e1]
  have s1 : 8 * j * t / (9 * d * (j + k)) ≤
      8 * j * (d / (4 * j * k) + 1 / 20 * (1 / j ^ 2 + 1 / k ^ 2)) / (9 * d * (j + k)) := by
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact mul_le_mul_of_nonneg_left ht (by positivity)
  have e2 : 8 * j * (d / (4 * j * k) + 1 / 20 * (1 / j ^ 2 + 1 / k ^ 2)) / (9 * d * (j + k)) =
      2 / 9 * (1 / (k * (j + k))) + 2 * (j ^ 2 + k ^ 2) / (45 * j * k ^ 2 * d * (j + k)) := by
    field_simp; ring
  have hjk2 : j ^ 2 + k ^ 2 ≤ (d + 2 * k) * (j + k) := by
    nlinarith [mul_le_mul_of_nonneg_right hjk' (by linarith : (0 : ℝ) ≤ j + k), mul_pos hj hk]
  have s2 : 2 * (j ^ 2 + k ^ 2) / (45 * j * k ^ 2 * d * (j + k)) ≤
      2 * ((d + 2 * k) * (j + k)) / (45 * j * k ^ 2 * d * (j + k)) := by
    apply div_le_div_of_nonneg_right _ (by positivity)
    linarith
  have e3 : 2 * ((d + 2 * k) * (j + k)) / (45 * j * k ^ 2 * d * (j + k)) =
      2 / (45 * j) * (1 / k ^ 2 + 2 * (1 / (k * d))) := by
    field_simp; try ring
  linarith

/-- **The per-entry bound for `k ≥ 3`**: `|O_jk| w_k ≤ (2/9)/(k(j + k)) + (2/(45 j))(1/k² + 2/(k |j − k|))`. -/
theorem term_hi {j k : ℤ} (hj : 1 ≤ j) (hk : 3 ≤ k) (hjk : j ≠ k) :
    |oddM aW bW j k| * wX2 k ≤
      2 / 9 * (1 / ((k : ℝ) * ((j : ℝ) + k))) +
        2 / (45 * (j : ℝ)) * (1 / (k : ℝ) ^ 2 + 2 * (1 / ((k : ℝ) * |(j : ℝ) - k|))) := by
  rw [oddM_eq hj (by omega) hjk (bW_odd k)]
  have hjr : (0 : ℝ) < j := by exact_mod_cast (show (0 : ℤ) < j by omega)
  have hkr : (0 : ℝ) < k := by exact_mod_cast (show (0 : ℤ) < k by omega)
  have hjkr : (j : ℝ) ≠ k := by exact_mod_cast hjk
  have hw : wX2 k = 4 / (9 * k) := by
    unfold wX2; rw [if_neg (by omega), if_neg (by omega)]
  rw [hw, abs_div, abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hjr,
    abs_of_pos hkr, abs_mul, abs_of_pos (by linarith : (0 : ℝ) < j + k)]
  exact core hjr hkr hjkr (abs_nonneg _) (beta_diff hj (by omega))

/-- `k = 1, 2`: `|O_jk| ≤ 2 j b_k / (j² − k²)` when `0 ≤ β_j ≤ β_k`. -/
lemma term_small {j k : ℤ} (hj : 21 ≤ j) (hk1 : 1 ≤ k) (hk2 : k ≤ 2)
    (hβ : (1 / 4 + 1 / 420) / 21 ≤ bW k / k) :
    |oddM aW bW j k| ≤ 2 * j * k * (bW k / k) / ((j : ℝ) ^ 2 - (k : ℝ) ^ 2) := by
  have hjk : j ≠ k := by omega
  rw [oddM_eq (by omega) hk1 hjk (bW_odd k)]
  have hjr : (21 : ℝ) ≤ j := by exact_mod_cast hj
  have hkr : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have hk2r : (k : ℝ) ≤ 2 := by exact_mod_cast hk2
  obtain ⟨h0, h1⟩ := beta_small hj
  have hd : |bW j / j - bW k / k| ≤ bW k / k := by rw [abs_le]; constructor <;> linarith
  have hden : ((j : ℝ) - k) * ((j : ℝ) + k) = (j : ℝ) ^ 2 - (k : ℝ) ^ 2 := by ring
  have hpos : 0 < (j : ℝ) ^ 2 - (k : ℝ) ^ 2 := by nlinarith
  rw [hden, abs_div, abs_of_pos hpos, abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
    abs_of_pos (by linarith : (0 : ℝ) < j), abs_of_pos (by linarith : (0 : ℝ) < k)]
  apply div_le_div_of_nonneg_right _ hpos.le
  exact mul_le_mul_of_nonneg_left hd (by positivity)

/-! ## 3. Rows `j > 20` -/

lemma log_ge_two {x : ℝ} (hx : 21 ≤ x) : 2 ≤ Real.log x := by
  have h8 : Real.log 8 = 3 * Real.log 2 := by
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; norm_num
  have := Real.log_two_gt_d9
  have := Real.log_le_log (by norm_num : (0 : ℝ) < 8) (by linarith : (8 : ℝ) ≤ x)
  linarith

/-- **Every row `j > 20` of `RowsX2`, every `N`, no hypothesis.** -/
theorem row_hi {N : ℕ} {j : ℤ} (hj : j ∈ pos N) (hj20 : 20 < j) :
    ∑ k ∈ (pos N).erase j, |oddM aW bW j k| * wX2 k ≤ (oddM aW bW j j - 1 / 50) * wX2 j := by
  have hjN : j ≤ N := (Finset.mem_Icc.mp hj).2
  obtain ⟨jn, rfl⟩ : ∃ jn : ℕ, j = jn := ⟨j.toNat, by omega⟩
  have hjn21 : 21 ≤ jn := by omega
  have hjnN : jn ≤ N := by omega
  have hJ : (21 : ℝ) ≤ (jn : ℝ) := by exact_mod_cast hjn21
  set J : ℝ := (jn : ℝ) with hJdef
  have hJc : (((jn : ℤ)) : ℝ) = J := by push_cast; rfl
  have hJ0 : (0 : ℝ) < J := by linarith
  set f : ℤ → ℝ := fun k => |oddM aW bW jn k| * wX2 k with hf
  -- the row splits as k = 1, k = 2 and S = {3..N} \ {j}
  set S := (Finset.Icc (3 : ℤ) N).erase (jn : ℤ)
  have hdec : (pos N).erase (jn : ℤ) = insert 1 (insert 2 S) := by
    ext m; simp only [S, pos, Finset.mem_erase, Finset.mem_insert, Finset.mem_Icc]; omega
  have h2S : (2 : ℤ) ∉ S := by simp [S]
  have h1S : (1 : ℤ) ∉ insert 2 S := by simp [S]
  rw [hdec, Finset.sum_insert h1S, Finset.sum_insert h2S]
  -- k = 1
  have hb1 := abs_le.mp Bq01
  have hβ1 : bW 1 / ((1 : ℤ) : ℝ) = Bq 0 1 / 2 := by simpa using bdiv_eq (j := 1) le_rfl
  have hβ2 : bW 2 / ((2 : ℤ) : ℝ) = Bq 0 2 / 2 := by simpa using bdiv_eq (j := 2) (by norm_num)
  have hb2 := abs_le.mp Bq02
  have hf1 : f 1 ≤ 4630 / 10000 / J := by
    have h := term_small (j := jn) (k := 1) (by omega) le_rfl (by norm_num) (by rw [hβ1]; linarith [hb1.1])
    have hw : wX2 1 = 1 := by simp [wX2]
    simp only [hf, hw, mul_one]
    refine h.trans ?_
    rw [hβ1, hJc]
    push_cast
    rw [div_le_div_iff₀ (by nlinarith) hJ0]
    nlinarith [hb1.2]
  have hf2 : f 2 ≤ 1261 / 10000 / J := by
    have h := term_small (j := jn) (k := 2) (by omega) (by norm_num) le_rfl (by rw [hβ2]; linarith [hb2.1])
    have hw : wX2 2 = 13 / 50 := by simp [wX2]
    simp only [hf, hw]
    refine (mul_le_mul_of_nonneg_right h (by norm_num)).trans ?_
    rw [hβ2, hJc]
    push_cast
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by nlinarith) hJ0]
    nlinarith [hb2.2]
  -- k ∈ S
  set p1 : ℤ → ℝ := fun k => 1 / ((k : ℝ) * (J + k))
  set p2 : ℤ → ℝ := fun k => 1 / (k : ℝ) ^ 2
  set p3 : ℤ → ℝ := fun k => 1 / ((k : ℝ) * |J - k|)
  have hp1 : ∀ k, 1 ≤ k → 0 ≤ p1 k := fun k hk => by
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    exact div_nonneg zero_le_one (by nlinarith)
  have hp3 : ∀ k, 1 ≤ k → 0 ≤ p3 k := fun k hk => by
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    exact div_nonneg zero_le_one (mul_nonneg (by linarith) (abs_nonneg _))
  have hfS : ∑ k ∈ S, f k ≤ 2 / 9 * ∑ k ∈ S, p1 k + 2 / (45 * J) * (∑ k ∈ S, p2 k + 2 * ∑ k ∈ S, p3 k) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun k hk => ?_
    have hk' := Finset.mem_erase.mp hk
    have hk3 := (Finset.mem_Icc.mp hk'.2).1
    have := term_hi (j := jn) (k := k) (by omega) hk3 (Ne.symm hk'.1)
    simp only [hf, p1, p2, p3]
    rw [hJc] at this
    linarith
  -- Σ_S p1
  have hS1 : ∑ k ∈ S, p1 k ≤ Hz jn / J - 1 / (J + 1) - 1 / (2 * (J + 2)) := by
    have hsub : ∑ k ∈ S, p1 k ≤ ∑ k ∈ Finset.Icc (3 : ℤ) N, p1 k :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
        (fun k hk _ => hp1 k (by have := (Finset.mem_Icc.mp hk).1; omega))
    have hI : Finset.Icc (1 : ℤ) N = insert 1 (insert 2 (Finset.Icc (3 : ℤ) N)) := by
      ext m; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
    have hall := p1_le (by omega : 1 ≤ jn) N
    rw [hI, Finset.sum_insert (by simp), Finset.sum_insert (by simp)] at hall
    simp only [p1] at hsub ⊢
    push_cast at hall
    have e1 : 1 / ((1 : ℝ) * (J + 1)) = 1 / (J + 1) := by ring
    have e2 : 1 / ((2 : ℝ) * (J + 2)) = 1 / (2 * (J + 2)) := rfl
    rw [e1] at hall
    linarith
  -- Σ_S p2
  have hS2 : ∑ k ∈ S, p2 k ≤ 1 / 2 :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) (fun k _ _ => by positivity)).trans (p2_le N)
  -- Σ_S p3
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
  have hdiag : Real.log J + 3665 / 10000 - (7 / 10 + (1 / 4 + 1 / 420)) / 21 ≤ oddM aW bW jn jn := by
    rw [oddM_diag_ab (by omega)]
    have ha := DiagLower.diag_lower_num (by omega : 1 ≤ jn)
    obtain ⟨_, hbj⟩ := beta_small (j := jn) (by omega)
    rw [hJc] at hbj ⊢
    have : 7 / 10 / J ≤ 7 / 10 / 21 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hJ
    have e : (7 / 10 + (1 / 4 + 1 / 420)) / 21 = 7 / 10 / 21 + (1 / 4 + 1 / 420) / 21 := by ring
    linarith
  have hw : wX2 (jn : ℤ) = 4 / (9 * J) := by
    unfold wX2; rw [if_neg (by omega), if_neg (by omega), hJc]
  rw [hw]
  -- the final inequality, everything over J
  have hH := Hz_le jn
  have hH0 := Hz_nonneg jn
  have hL := log_ge_two hJ
  set H := Hz jn
  set L := Real.log J
  have r1 : 1 / (J + 1) ≥ 21 / 22 / J := by
    rw [ge_iff_le, div_le_div_iff₀ hJ0 (by linarith)]; linarith
  have r2 : 1 / (2 * (J + 2)) ≥ 21 / 46 / J := by
    rw [ge_iff_le, div_le_div_iff₀ hJ0 (by linarith)]; linarith
  have r3 : 2 / (45 * J) * (∑ k ∈ S, p2 k + 2 * ∑ k ∈ S, p3 k) ≤ 2 / 45 * (1 / 2 + 6 * H / 21) / J := by
    have hS3' : 2 * ∑ k ∈ S, p3 k ≤ 6 * H / 21 := by
      have : 3 * H / J ≤ 3 * H / 21 := div_le_div_of_nonneg_left (by positivity) (by norm_num) hJ
      linarith
    have hsum : ∑ k ∈ S, p2 k + 2 * ∑ k ∈ S, p3 k ≤ 1 / 2 + 6 * H / 21 := by linarith
    have e : 2 / (45 * J) * (1 / 2 + 6 * H / 21) = 2 / 45 * (1 / 2 + 6 * H / 21) / J := by
      field_simp
    rw [← e]
    exact mul_le_mul_of_nonneg_left hsum (by positivity)
  have r4 : 2 / 9 * ∑ k ∈ S, p1 k ≤ 2 / 9 * (H - 21 / 22 - 21 / 46) / J := by
    have : ∑ k ∈ S, p1 k ≤ (H - 21 / 22 - 21 / 46) / J := by
      have e : (H - 21 / 22 - 21 / 46) / J = H / J - 21 / 22 / J - 21 / 46 / J := by ring
      rw [e]; linarith
    have e : 2 / 9 * (H - 21 / 22 - 21 / 46) / J = 2 / 9 * ((H - 21 / 22 - 21 / 46) / J) := by ring
    rw [e]; exact mul_le_mul_of_nonneg_left this (by norm_num)
  have rR : 4 / 9 * (L + 3665 / 10000 - (7 / 10 + (1 / 4 + 1 / 420)) / 21 - 1 / 50) / J ≤
      (oddM aW bW jn jn - 1 / 50) * (4 / (9 * J)) := by
    have e : (oddM aW bW jn jn - 1 / 50) * (4 / (9 * J)) = 4 / 9 * (oddM aW bW jn jn - 1 / 50) / J := by
      field_simp
    rw [e]
    apply div_le_div_of_nonneg_right _ hJ0.le
    linarith
  have hnum : 4630 / 10000 + 1261 / 10000 + 2 / 9 * (H - 21 / 22 - 21 / 46) + 2 / 45 * (1 / 2 + 6 * H / 21) ≤
      4 / 9 * (L + 3665 / 10000 - (7 / 10 + (1 / 4 + 1 / 420)) / 21 - 1 / 50) := by
    linarith
  have hsumJ : 4630 / 10000 / J + 1261 / 10000 / J + 2 / 9 * (H - 21 / 22 - 21 / 46) / J +
      2 / 45 * (1 / 2 + 6 * H / 21) / J ≤ 4 / 9 * (L + 3665 / 10000 - (7 / 10 + (1 / 4 + 1 / 420)) / 21 - 1 / 50) / J := by
    rw [← add_div, ← add_div, ← add_div]
    exact div_le_div_of_nonneg_right hnum hJ0.le
  linarith

/-! ## 4. H3 closed -/

/-- **`RowsHi`, no hypothesis.** -/
theorem rowsHi : RowsHi := fun _ _ hj h20 => row_hi hj h20

/-- **`RowsX2`, no hypothesis.** -/
theorem rowsX2 : RowsX2 := rowsX2_of_hi rowsHi

/-- **H3 for Connes's x = 2 form, every `N ≥ 1`**: the odd block minus the even ground eigenvalue is positive
definite. -/
theorem oddPD_x2 {N : ℕ} (hN : 1 ≤ N) {μ : ℝ} (hμ : ∀ j, μ ≤ (SW_herm N).eigenvalues j) : OddPD N aW bW μ :=
  oddPD_x2_of_rows rowsX2 hN hμ

/-- **The x = 2 chain given only W2 and W3**: for every `N ≥ 1` Connes's x = 2 form truncated at `N` has an even ground
state `ξ ≠ 0` (`ξ_0 ≥ 0`), and it has `I(t) < 0` at every zero `t > 0` of `F_N` off the lattice, given the named Props
W2 and W3. -/
theorem I_neg_ground_weil_W23 {N : ℕ} (hN : 1 ≤ N) :
    ∃ (ξ : ℤ → ℝ) (μ : ℝ), (∀ i : ℤ, ξ (-i) = ξ i) ∧ WeilEig N ξ μ ∧ (∃ i ∈ idx N, ξ i ≠ 0) ∧ 0 ≤ ξ 0 ∧
      ∀ {t : ℝ}, 0 < t → WindowW2 N ξ → WindowW3 N ξ →
        Real.sin (t * (Real.log 2 / 2)) ≠ 0 →
        ∫ y in (-(Real.log 2 / 2))..(Real.log 2 / 2),
          SineForm.cosPoly (Real.log 2) N (endA ξ) y * Real.cos (t * y) = 0 →
        Isum (Real.log 2) t N ξ < 0 := by
  obtain ⟨ξ, μ, hev, hW, hne, h0, hI⟩ := I_neg_ground_weil_hi hN
  exact ⟨ξ, μ, hev, hW, hne, h0, fun ht W2 W3 hlat hF => hI ht rowsHi W2 W3 hlat hF⟩

end ConnesCvS.OddRowsHi
