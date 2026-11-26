import ConnesCvS.LemmaAX2
import ConnesCvS.ClosedX2

/-!
# Lean rung H3-1: H3 reduced to one family of row inequalities

H3 of the x = 2 chain is `WindowSign.OddPD N aW bW μ`: the odd block `O_N` of `cvsMatrix aW bW` minus the ground
eigenvalue `μ` of Connes's truncated form is positive definite on `{1, …, N}`. This file reduces it, for every `N`
at once, to a weighted row test with fixed weights and a fixed threshold `c = 1/50`.

* **Row test (Collatz / Schur test).** `b` odd, `w > 0` on `{1, …, N}` and, for every row `j`,
  `Σ_{k ≠ j} |O_jk| w_k ≤ (O_jj − c) w_j` give `xᵀ O x ≥ c |x|²` (`|x_j x_k| ≤ (w_k/w_j x_j² + w_j/w_k x_k²)/2` and
  `O` symmetric), hence `OddPD N a b μ` for every `μ < c`.
* **Rayleigh bound.** For a real symmetric matrix, `μ ≤` every eigenvalue gives `μ |x|² ≤ xᵀ A x`
  (`A − μ` is positive semidefinite, from mathlib's spectral theorem).
* **The ground eigenvalue is below `1/50` for every `N ≥ 1`.** Test vector `η = (21 √2, −16, 0, …)` of `SW N`:
  `η·SWη = 441 Bq(0,0) − 672 Bq(0,1) + 256 Bq(1,1)` and `|η|² = 1138`; the three entries are in the N = 20 entry box
  (`ClosedX2.hbox_x2`, radius `2^-20`), which gives `μ ≤ 0.00755 < 1/50`.

Weights: `wX2 1 = 1`, `wX2 2 = 13/50`, `wX2 k = 4/(9k)` for `k ≥ 3`.

| Lean name | statement |
|---|---|
| **`oddPD_of_rows`** | the row test: rows with threshold `c > μ` give `OddPD N a b μ` (any `a`, odd `b`, any `N`) |
| `rayleigh_le` | `μ ≤` all eigenvalues of a real symmetric `A` ⟹ `μ (x ⬝ x) ≤ x ⬝ (A x)` |
| **`ground_lt_fiftieth`** | every `N ≥ 1`: `μ ≤` all eigenvalues of `SW N` ⟹ `μ < 1/50` |
| `RowsX2` | named Prop: the row inequalities for `(aW, bW)`, weights `wX2`, `c = 1/50`, every row `j` of every `N` |
| **`oddPD_x2_of_rows`** | `RowsX2` ⟹ H3 (`OddPD N aW bW μ`) for the ground eigenvalue `μ` of every `N ≥ 1` |
| **`I_neg_ground_weil_rows`** | Connes's x = 2 ground state, every `N ≥ 1`: `I(t) < 0` given `RowsX2`, W2, W3 |

Float gate for `RowsX2` (not a certificate): project folder connes-h3-2026-11-19/PLAN_H3.md, row margin `0.0351` at
`j = 1` over all rows `j ≤ 20000` (rows above 20 with only the bounds Lean will have). No `sorry`, no new axiom.
-/

open Real Finset Matrix

noncomputable section

namespace ConnesCvS.OddRowTest

open WindowSign WeilCvS WeilGround EveryNX2 EntryClosed Unitary

/-! ## 1. The weighted row test -/

lemma cvs_symm (a b : ℤ → ℝ) (j k : ℤ) : cvsMatrix a b j k = cvsMatrix a b k j := by
  unfold cvsMatrix
  by_cases h : j = k
  · subst h; rfl
  · rw [if_neg h, if_neg (Ne.symm h)]
    have hd : (j : ℝ) - k ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast h)
    have hd' : (k : ℝ) - j ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (Ne.symm h))
    field_simp
    ring

/-- The odd block is symmetric on positive indices when `b` is odd. -/
lemma oddM_symm {a b : ℤ → ℝ} (hb : ∀ i, b (-i) = -b i) {j k : ℤ} (hj : 1 ≤ j) (hk : 1 ≤ k) :
    oddM a b j k = oddM a b k j := by
  unfold oddM
  rw [cvs_symm a b j k]
  congr 1
  unfold cvsMatrix
  have h1 : j ≠ -k := by omega
  have h2 : k ≠ -j := by omega
  rw [if_neg h1, if_neg h2, hb, hb]
  have hs : (j : ℝ) + k ≠ 0 := by
    have : (0 : ℝ) < (j : ℝ) + k := by
      have : (0 : ℤ) < j + k := by omega
      exact_mod_cast this
    exact this.ne'
  push_cast
  rw [show (j : ℝ) - -(k : ℝ) = j + k by ring, show (k : ℝ) - -(j : ℝ) = j + k by ring]
  ring

/-- `|u v| ≤ (r u² + v²/r)/2` for `r > 0`. -/
lemma abs_mul_le_weighted {u v r : ℝ} (hr : 0 < r) : |u * v| ≤ (r * u ^ 2 + v ^ 2 / r) / 2 := by
  have e : (r * u ^ 2 + v ^ 2 / r) / 2 = ((r * u) ^ 2 + v ^ 2) / (2 * r) := by field_simp
  have h1 : 2 * r * (u * v) ≤ (r * u) ^ 2 + v ^ 2 := by nlinarith [sq_nonneg (r * u - v)]
  have h2 : -(2 * r * (u * v)) ≤ (r * u) ^ 2 + v ^ 2 := by nlinarith [sq_nonneg (r * u + v)]
  have h2r : 0 < 2 * r := by positivity
  rw [abs_le, e]
  constructor
  · have : -(u * v) ≤ ((r * u) ^ 2 + v ^ 2) / (2 * r) := by
      rw [le_div_iff₀ h2r]; linarith
    linarith
  · rw [le_div_iff₀ h2r]; linarith

/-- **The row test.** If `b` is odd, `w > 0` on `{1, …, N}` and every row satisfies
`Σ_{k ≠ j} |O_jk| w_k ≤ (O_jj − c) w_j`, then `xᵀ O x ≥ c |x|²`. -/
theorem quad_ge_of_rows {N : ℕ} {a b w : ℤ → ℝ} {c : ℝ} (hb : ∀ i, b (-i) = -b i)
    (hw : ∀ j ∈ pos N, 0 < w j)
    (hrow : ∀ j ∈ pos N, ∑ k ∈ (pos N).erase j, |oddM a b j k| * w k ≤ (oddM a b j j - c) * w j)
    (x : ℤ → ℝ) :
    c * ∑ j ∈ pos N, x j ^ 2 ≤ ∑ j ∈ pos N, ∑ k ∈ pos N, oddM a b j k * x j * x k := by
  set S := pos N
  -- off-diagonal weight terms
  set T : ℤ → ℤ → ℝ := fun j k => if k = j then 0 else |oddM a b j k| * (w k / w j * x j ^ 2 + w j / w k * x k ^ 2) / 2
    with hT
  have hpair : ∀ j ∈ S, ∀ k ∈ S, (if k = j then oddM a b j j * x j ^ 2 else 0) - T j k ≤ oddM a b j k * x j * x k := by
    intro j hj k hk
    by_cases hkj : k = j
    · subst hkj; simp only [hT, if_pos rfl, sub_zero, if_true]; exact le_of_eq (by ring)
    · simp only [hT, if_neg hkj, zero_sub]
      have hr : 0 < w k / w j := div_pos (hw k hk) (hw j hj)
      have h1 := abs_mul_le_weighted (u := x j) (v := x k) hr
      have e : x k ^ 2 / (w k / w j) = w j / w k * x k ^ 2 := by
        have := (hw k hk).ne'; have := (hw j hj).ne'; field_simp
      rw [e] at h1
      have h2 : -(|oddM a b j k| * |x j * x k|) ≤ oddM a b j k * x j * x k := by
        rw [mul_assoc]
        have := neg_abs_le (oddM a b j k * (x j * x k))
        rw [abs_mul] at this; linarith
      have h3 : |oddM a b j k| * |x j * x k| ≤
          |oddM a b j k| * ((w k / w j * x j ^ 2 + w j / w k * x k ^ 2) / 2) :=
        mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
      have : |oddM a b j k| * (w k / w j * x j ^ 2 + w j / w k * x k ^ 2) / 2 =
          |oddM a b j k| * ((w k / w j * x j ^ 2 + w j / w k * x k ^ 2) / 2) := by ring
      linarith
  -- the double sum of T is the double sum of its first half, by symmetry
  have hTsym : ∑ j ∈ S, ∑ k ∈ S, T j k =
      ∑ j ∈ S, ∑ k ∈ S, (if k = j then 0 else |oddM a b j k| * (w k / w j) * x j ^ 2) := by
    have hsplit : ∀ j k, T j k = (if k = j then 0 else |oddM a b j k| * (w k / w j) * x j ^ 2) / 2 +
        (if k = j then 0 else |oddM a b j k| * (w j / w k) * x k ^ 2) / 2 := by
      intro j k; simp only [hT]; split_ifs <;> ring
    simp_rw [hsplit, Finset.sum_add_distrib]
    have hswap : ∑ j ∈ S, ∑ k ∈ S, (if k = j then 0 else |oddM a b j k| * (w j / w k) * x k ^ 2) / 2 =
        ∑ j ∈ S, ∑ k ∈ S, (if k = j then 0 else |oddM a b j k| * (w k / w j) * x j ^ 2) / 2 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j hj => Finset.sum_congr rfl fun k hk => ?_
      by_cases hkj : k = j
      · subst hkj; simp
      · rw [if_neg (Ne.symm hkj), if_neg hkj]
        have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
        have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
        rw [oddM_symm hb hk1 hj1]
    rw [hswap, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  -- each row of the first half is at most (O_jj − c) x_j²
  have hrowT : ∀ j ∈ S, ∑ k ∈ S, (if k = j then 0 else |oddM a b j k| * (w k / w j) * x j ^ 2) ≤
      (oddM a b j j - c) * x j ^ 2 := by
    intro j hj
    have e : ∑ k ∈ S, (if k = j then 0 else |oddM a b j k| * (w k / w j) * x j ^ 2) =
        (∑ k ∈ S.erase j, |oddM a b j k| * w k) * (x j ^ 2 / w j) := by
      rw [← Finset.sum_erase_add S _ hj, if_pos rfl, add_zero, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [if_neg (Finset.ne_of_mem_erase hk)]
      ring
    rw [e]
    have hq : 0 ≤ x j ^ 2 / w j := div_nonneg (sq_nonneg _) (hw j hj).le
    have := mul_le_mul_of_nonneg_right (hrow j hj) hq
    have e2 : (oddM a b j j - c) * w j * (x j ^ 2 / w j) = (oddM a b j j - c) * x j ^ 2 := by
      have := (hw j hj).ne'; field_simp
    linarith
  -- assemble
  have hdiag : ∑ j ∈ S, ∑ k ∈ S, (if k = j then oddM a b j j * x j ^ 2 else 0) = ∑ j ∈ S, oddM a b j j * x j ^ 2 := by
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.sum_ite_eq' S j]; rw [if_pos hj]
  have hlow : ∑ j ∈ S, ∑ k ∈ S, ((if k = j then oddM a b j j * x j ^ 2 else 0) - T j k) ≤
      ∑ j ∈ S, ∑ k ∈ S, oddM a b j k * x j * x k :=
    Finset.sum_le_sum fun j hj => Finset.sum_le_sum fun k hk => hpair j hj k hk
  simp_rw [Finset.sum_sub_distrib] at hlow
  rw [hdiag, hTsym] at hlow
  have hsum : ∑ j ∈ S, ∑ k ∈ S, (if k = j then 0 else |oddM a b j k| * (w k / w j) * x j ^ 2) ≤
      ∑ j ∈ S, (oddM a b j j - c) * x j ^ 2 := Finset.sum_le_sum hrowT
  have e3 : ∑ j ∈ S, (oddM a b j j - c) * x j ^ 2 = ∑ j ∈ S, oddM a b j j * x j ^ 2 - c * ∑ j ∈ S, x j ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  linarith

/-- **Row test ⟹ H3.** Rows with threshold `c > μ` give `OddPD N a b μ`. -/
theorem oddPD_of_rows {N : ℕ} {a b w : ℤ → ℝ} {μ c : ℝ} (hb : ∀ i, b (-i) = -b i) (hμ : μ < c)
    (hw : ∀ j ∈ pos N, 0 < w j)
    (hrow : ∀ j ∈ pos N, ∑ k ∈ (pos N).erase j, |oddM a b j k| * w k ≤ (oddM a b j j - c) * w j) :
    OddPD N a b μ := by
  intro x ⟨j, hj, hx⟩
  have hpos : 0 < ∑ j ∈ pos N, x j ^ 2 :=
    lt_of_lt_of_le (by positivity : 0 < x j ^ 2)
      (Finset.single_le_sum (fun i _ => sq_nonneg (x i)) hj)
  have := quad_ge_of_rows hb hw hrow x
  nlinarith

/-! ## 2. The Rayleigh bound -/

/-- `μ ≤` every eigenvalue of a real symmetric matrix gives `μ (x ⬝ x) ≤ x ⬝ (A x)`. -/
theorem rayleigh_le {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℝ} (hA : A.IsHermitian) {μ : ℝ}
    (hμ : ∀ i, μ ≤ hA.eigenvalues i) (x : n → ℝ) : μ * (x ⬝ᵥ x) ≤ x ⬝ᵥ (A *ᵥ x) := by
  have hpsd : (A - μ • (1 : Matrix n n ℝ)).PosSemidef := by
    have e : A - μ • (1 : Matrix n n ℝ) = conjStarAlgAut ℝ _ hA.eigenvectorUnitary
        (diagonal (fun i => hA.eigenvalues i - μ)) := by
      conv_lhs => rw [hA.spectral_theorem]
      have h1 : μ • (1 : Matrix n n ℝ) = conjStarAlgAut ℝ _ hA.eigenvectorUnitary (μ • (1 : Matrix n n ℝ)) := by
        rw [map_smul, map_one]
      rw [h1, ← map_sub]
      congr 1
      ext i j
      simp [diagonal, Matrix.one_apply]
      split_ifs <;> simp
    rw [e, conjStarAlgAut_apply]
    rw [(Unitary.isUnit_coe).posSemidef_star_right_conjugate_iff, posSemidef_diagonal_iff]
    intro i; simpa using hμ i
  have h := hpsd.dotProduct_mulVec_nonneg x
  simp only [star_trivial, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul,
    smul_eq_mul] at h
  linarith

/-! ## 3. The ground eigenvalue of Connes's x = 2 form is below `1/50` -/

/-- `Bq = σ Bre / 2` on the N = 20 box indices. -/
lemma Bq_eq_Bre (i j : Fin 21) :
    Bq i j = (-1) ^ ((i : ℕ) + j) * ClosingX2.Bre (Real.log 2) i j / 2 := by
  simp only [Bq, ClosingX2.Bre, Matrix.of_apply]
  ring

lemma box (i j : Fin 21) : |ClosingX2.Bre (Real.log 2) i j - PsdCert.ent WeilX2N20.M0 i j / (1099511627776 : ℕ)| ≤
    (1048576 : ℕ) / (1099511627776 : ℕ) := EntryBox.hbox_x2 i j

lemma Bq00 : |Bq 0 0 - 806525457430 / 2199023255552| ≤ 1 / 2097152 := by
  have h := box 0 0
  have e : PsdCert.ent WeilX2N20.M0 ((0 : Fin 21) : ℕ) ((0 : Fin 21) : ℕ) = 806525457430 := by decide
  rw [e] at h
  have hq := Bq_eq_Bre 0 0
  simp only [Fin.val_zero, add_zero, pow_zero, one_mul] at hq
  rw [hq]; push_cast at h ⊢
  rw [abs_le] at h ⊢; constructor <;> linarith [h.1, h.2]

lemma Bq01 : |Bq 0 1 - 1015788923274 / 2199023255552| ≤ 1 / 2097152 := by
  have h := box 0 1
  have e : PsdCert.ent WeilX2N20.M0 ((0 : Fin 21) : ℕ) ((1 : Fin 21) : ℕ) = -1015788923274 := by decide
  rw [e] at h
  have hq := Bq_eq_Bre 0 1
  simp only [Fin.val_zero, Fin.val_one, zero_add, pow_one] at hq
  rw [hq]; push_cast at h ⊢
  rw [abs_le] at h ⊢; constructor <;> linarith [h.1, h.2]

lemma Bq11 : |Bq 1 1 - 1350815151061 / 2199023255552| ≤ 1 / 2097152 := by
  have h := box 1 1
  have e : PsdCert.ent WeilX2N20.M0 ((1 : Fin 21) : ℕ) ((1 : Fin 21) : ℕ) = 1350815151061 := by decide
  rw [e] at h
  have hq := Bq_eq_Bre 1 1
  simp only [Fin.val_one] at hq
  norm_num at hq
  rw [hq]; push_cast at h ⊢
  rw [abs_le] at h ⊢; constructor <;> linarith [h.1, h.2]

/-- The test vector `η = (21 √2, −16, 0, …)`. -/
def etaT (N : ℕ) (i : Fin (N + 1)) : ℝ :=
  if (i : ℕ) = 0 then 21 * Real.sqrt 2 else if (i : ℕ) = 1 then -16 else 0

/-- **The ground eigenvalue of Connes's x = 2 form is below `1/50` at every truncation `N ≥ 1`.** -/
theorem ground_lt_fiftieth {N : ℕ} (hN : 1 ≤ N) {μ : ℝ} (hμ : ∀ j, μ ≤ (SW_herm N).eigenvalues j) :
    μ < 1 / 50 := by
  have hR := rayleigh_le (SW_herm N) hμ (etaT N)
  set i0 : Fin (N + 1) := 0
  set i1 : Fin (N + 1) := ⟨1, by omega⟩
  have h01 : i0 ≠ i1 := by
    intro h; have := congrArg Fin.val h; simp [i0, i1] at this
  have hzero : ∀ x : Fin (N + 1), x ≠ i0 ∧ x ≠ i1 → etaT N x = 0 := by
    intro x ⟨h0, h1⟩
    have a0 : (x : ℕ) ≠ 0 := fun h => h0 (Fin.ext (by simp [i0, h]))
    have a1 : (x : ℕ) ≠ 1 := fun h => h1 (Fin.ext (by simp [i1, h]))
    simp [etaT, a0, a1]
  have e0 : etaT N i0 = 21 * Real.sqrt 2 := by simp [etaT, i0]
  have e1 : etaT N i1 = -16 := by simp [etaT, i1]
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs : 0 < Real.sqrt 2 := by positivity
  -- |η|² = 1138
  have hnorm : etaT N ⬝ᵥ etaT N = 1138 := by
    rw [dotProduct, Fintype.sum_eq_add i0 i1 h01 (fun x hx => by rw [hzero x hx, mul_zero])]
    rw [e0, e1]; nlinarith [hs2]
  -- η·SWη = 441 Bq00 − 672 Bq01 + 256 Bq11
  have hw0 : wS 0 = 1 / Real.sqrt 2 := by simp [wS]
  have hw1 : wS 1 = 1 := by simp [wS]
  have hrow : ∀ i : Fin (N + 1), (SW N *ᵥ etaT N) i =
      SW N i i0 * (21 * Real.sqrt 2) + SW N i i1 * (-16) := by
    intro i
    rw [mulVec, dotProduct, Fintype.sum_eq_add i0 i1 h01 (fun x hx => by rw [hzero x hx, mul_zero]), e0, e1]
  have hquad : etaT N ⬝ᵥ (SW N *ᵥ etaT N) = 441 * Bq 0 0 - 672 * Bq 0 1 + 256 * Bq 1 1 := by
    rw [dotProduct, Fintype.sum_eq_add i0 i1 h01 (fun x hx => by rw [hzero x hx, zero_mul]), e0, e1,
      hrow, hrow]
    simp only [SW, i0, i1, Fin.val_zero, hw0, hw1]
    have hB : Bq 1 0 = Bq 0 1 := Bq_symm 1 0
    rw [hB]
    field_simp
    nlinarith [hs2]
  rw [hnorm, hquad] at hR
  have b00 := abs_le.mp Bq00
  have b01 := abs_le.mp Bq01
  have b11 := abs_le.mp Bq11
  nlinarith [b00.1, b00.2, b01.1, b01.2, b11.1, b11.2]

/-! ## 4. H3 reduced to the row inequalities -/

/-- The weights: `1`, `13/50`, then `4/(9k)`. -/
def wX2 (k : ℤ) : ℝ := if k = 1 then 1 else if k = 2 then 13 / 50 else 4 / (9 * k)

lemma wX2_pos {k : ℤ} (hk : 1 ≤ k) : 0 < wX2 k := by
  unfold wX2
  split_ifs
  · norm_num
  · norm_num
  · have : (0 : ℝ) < k := by exact_mod_cast (show (0 : ℤ) < k by omega)
    positivity

/-- **The named Prop left by this rung**: the row inequalities of the odd block of Connes's x = 2 form, weights
`wX2`, threshold `1/50`, at every row `j` of every truncation `N`. -/
def RowsX2 : Prop :=
  ∀ N : ℕ, ∀ j ∈ pos N, ∑ k ∈ (pos N).erase j, |oddM aW bW j k| * wX2 k ≤ (oddM aW bW j j - 1 / 50) * wX2 j

/-- **`RowsX2` ⟹ H3** for the ground eigenvalue of Connes's x = 2 form, every `N ≥ 1`. -/
theorem oddPD_x2_of_rows (hR : RowsX2) {N : ℕ} (hN : 1 ≤ N) {μ : ℝ}
    (hμ : ∀ j, μ ≤ (SW_herm N).eigenvalues j) : OddPD N aW bW μ :=
  oddPD_of_rows bW_odd (ground_lt_fiftieth hN hμ)
    (fun j hj => wX2_pos (Finset.mem_Icc.mp hj).1) (hR N)

/-- **The x = 2 chain with H3 replaced by `RowsX2`**: for every `N ≥ 1` Connes's x = 2 form truncated at `N` has an
even ground state `ξ ≠ 0` (`ξ_0 ≥ 0`), and it has `I(t) < 0` at every zero `t > 0` of `F_N` off the lattice, given
`RowsX2`, W2 and W3 (named Props). -/
theorem I_neg_ground_weil_rows {N : ℕ} (hN : 1 ≤ N) :
    ∃ (ξ : ℤ → ℝ) (μ : ℝ), (∀ i : ℤ, ξ (-i) = ξ i) ∧ WeilEig N ξ μ ∧ (∃ i ∈ idx N, ξ i ≠ 0) ∧ 0 ≤ ξ 0 ∧
      ∀ {t : ℝ}, 0 < t → RowsX2 → WindowW2 N ξ → WindowW3 N ξ →
        Real.sin (t * (Real.log 2 / 2)) ≠ 0 →
        ∫ y in (-(Real.log 2 / 2))..(Real.log 2 / 2),
          SineForm.cosPoly (Real.log 2) N (endA ξ) y * Real.cos (t * y) = 0 →
        Isum (Real.log 2) t N ξ < 0 := by
  obtain ⟨ξ, μ, hev, hW, hne, h0, hmin, hI⟩ := LemmaAX2.I_neg_ground_weil_noA hN
  exact ⟨ξ, μ, hev, hW, hne, h0, fun ht hR W2 W3 hlat hF =>
    hI ht (oddPD_x2_of_rows hR hN hmin) W2 W3 hlat hF⟩

end ConnesCvS.OddRowTest
