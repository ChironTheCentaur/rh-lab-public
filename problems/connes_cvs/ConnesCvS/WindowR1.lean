import ConnesCvS.WindowShape
import ConnesCvS.OddRowsHi

/-!
# Lean rung W-3, part 1: R1 (shape of `ã`) for `n ≤ 20` exactly, every `N`, and R1 reduced to its tail

Written proof: AUTOCORR_K2F.md section 2.

`R1Shape N aW bW α μ` (rung W-1, `WindowShape`) asks: `ã_1 − μ > 0`, `ã` nondecreasing and concave on `1..N`, with
`ã_n = a_n − (b_n − 1/4)/n + 2α/n²` (`atil`). On the diagonal of the odd block `O_nn = a_n − b_n/n = Bq n n − Bq 0 n`
(`OddRowsLow.oddM_diag`), so

    ã_n = Bq n n − Bq 0 n + 1/(4n) + 2α/n²      (`atil_eq`).

* **`n ≤ 20`.** Each `Bq i j` (`i, j ≤ 20`) is enclosed to `2^-21` about the rational centre `cq i j`
  (`OddRowsLow.Bq_box`). The rational check `small_spec` (kernel `decide`) shows, with `yq n = cq n n − cq 0 n + 1/(4n)`:
  first differences `≥ 4·2^-21` for `j = 1..19`, second differences `≤ −8·2^-21` for `j = 1..18`, and
  `yq 1 > 1/50 + 1/5 + 2·2^-21`. Smallest margins (float, from the same centres): first difference `0.0513` at `j = 19`,
  second difference `−0.00277` at `j = 18`, against an enclosure error of `8·2^-21 ≈ 3.8e-6`.
* **`α`.** `2α/n²` is nondecreasing and concave for `α ≤ 0` (`alpha_part`); `α ≥ −1/10` keeps `ã_1 > 1/50`.
* **`μ`.** The ground eigenvalue is below `1/50` at every `N ≥ 1` (`OddRowTest.ground_lt_fiftieth`).
* **Tail `n > 20`.** Named Prop `R1Tail` (`α = 0`): first differences `≥ 0` for `j ≥ 20`, second differences `≤ 0` for
  `j ≥ 19`. Written + Arb proof: AUTOCORR_K2F.md section 2 (`N_T = 40` on main; the K1 = 20 gate `gate_r1_nt.out` passes at
  `N_T = 20`, thin). Lean discharge: W-3 part 2.

| Lean name | statement |
|---|---|
| `atil_eq` | `ã_n = Bq n n − Bq 0 n + 1/(4n) + 2α/n²` (`n ≥ 1`) |
| `small_spec` | the rational check, `decide +kernel` |
| `atil0_D_small`, `atil0_D2_small` | `α = 0`: `D ã_j > 0` for `j ≤ 19`, `D² ã_j < 0` for `j ≤ 18` |
| `atil1_gt` | `ã_1 > 1/50 + 1/5` at `α = 0` |
| `alpha_part` | `α ≤ 0`: `2α/n²` nondecreasing and concave on `n ≥ 1` |
| `R1Tail` | named Prop: the tail `j ≥ 20` (first differences), `j ≥ 19` (second differences) at `α = 0` |
| **`r1Shape_of_tail`** | `R1Tail`, `−1/10 ≤ α ≤ 0`, `μ < 1/50` ⟹ `R1Shape N aW bW α μ`, every `N` |
| **`r1Shape_le20`** | no hypothesis on the tail: `R1Shape N aW bW α μ` for every `N ≤ 20` |
| **`I_neg_ground_weil_R2`** | Connes's x = 2 ground state, every `N ≥ 1`: `I(t) < 0` given `R1Tail` and R2 (H3 and the head of R1 gone) |
| **`I_neg_ground_weil_R2_le20`** | the same for `N ≤ 20` given R2 only |

No `sorry`, no new axiom.
-/

open Real Finset

noncomputable section

namespace ConnesCvS.WindowR1

open WindowSign WeilCvS WeilGround EveryNX2 OddRowTest OddRowsLow WindowShape

/-! ## 1. `ã` in `Bq` entries -/

theorem atil_eq (α : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    atil aW bW α n = Bq n n - Bq 0 n + 1 / (4 * n) + 2 * α / (n : ℝ) ^ 2 := by
  have h1 := OddRowsLow.oddM_diag (j := (n : ℤ)) (by exact_mod_cast hn)
  have h2 := WindowShape.oddM_diag (a := aW) (b := bW) (j := (n : ℤ)) (by exact_mod_cast hn) (bW_odd _)
  rw [h2] at h1
  simp only [Int.toNat_natCast] at h1
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  unfold atil
  push_cast at h1 ⊢
  have e : aW (n : ℤ) - (bW (n : ℤ) - 1 / 4) / n = (aW (n : ℤ) - bW (n : ℤ) / n) + 1 / (4 * n) := by
    field_simp; ring
  rw [e, h1]

/-! ## 2. The rational check -/

/-- The centre of `ã_n` at `α = 0`: `cq n n − cq 0 n + 1/(4n)`. -/
def yq (n : ℕ) : ℚ := cq n n - cq 0 n + 1 / (4 * n)

/-- **The rational check** (kernel `decide`, no `native_decide`). -/
theorem small_spec :
    (∀ j ∈ Finset.Icc (1 : ℕ) 19, 4 * rq < yq (j + 1) - yq j) ∧
    (∀ j ∈ Finset.Icc (1 : ℕ) 18, yq j - 2 * yq (j + 1) + yq (j + 2) + 8 * rq < 0) ∧
    1 / 50 + 1 / 5 + 2 * rq < yq 1 := by
  decide +kernel

lemma atil0_box {n : ℕ} (hn : 1 ≤ n) (hn20 : n ≤ 20) : |atil aW bW 0 n - (yq n : ℝ)| ≤ 2 * (rq : ℝ) := by
  rw [atil_eq 0 hn]
  have hy := Bq_box hn20 hn20
  have hx := Bq_box (i := 0) (by norm_num) hn20
  have hr : (rq : ℝ) = 1 / 2097152 := by simp [rq]
  have e : (yq n : ℝ) = (cq n n : ℝ) - (cq 0 n : ℝ) + 1 / (4 * n) := by simp [yq]
  rw [e, hr]
  simp only [mul_zero, zero_div, add_zero]
  rw [abs_le] at hx hy ⊢
  constructor <;> nlinarith [hx.1, hx.2, hy.1, hy.2]

lemma box_lo {n : ℕ} (hn : 1 ≤ n) (hn20 : n ≤ 20) : (yq n : ℝ) - 2 * rq ≤ atil aW bW 0 n :=
  by have := (abs_le.1 (atil0_box hn hn20)).1; linarith

lemma box_hi {n : ℕ} (hn : 1 ≤ n) (hn20 : n ≤ 20) : atil aW bW 0 n ≤ (yq n : ℝ) + 2 * rq :=
  by have := (abs_le.1 (atil0_box hn hn20)).2; linarith

theorem atil0_D_small {j : ℕ} (hj : 1 ≤ j) (hj19 : j ≤ 19) : atil aW bW 0 j < atil aW bW 0 (j + 1) := by
  have h := small_spec.1 j (Finset.mem_Icc.2 ⟨hj, hj19⟩)
  have h' : (4 * rq : ℝ) < (yq (j + 1) : ℝ) - yq j := by exact_mod_cast h
  have hr : (0 : ℝ) < rq := by simp [rq]
  have := box_lo (n := j + 1) (by omega) (by omega)
  have := box_hi hj (by omega)
  linarith

theorem atil0_D2_small {j : ℕ} (hj : 1 ≤ j) (hj18 : j ≤ 18) :
    atil aW bW 0 j - 2 * atil aW bW 0 (j + 1) + atil aW bW 0 (j + 2) < 0 := by
  have h := small_spec.2.1 j (Finset.mem_Icc.2 ⟨hj, hj18⟩)
  have h' : (yq j : ℝ) - 2 * yq (j + 1) + yq (j + 2) + 8 * rq < 0 := by exact_mod_cast h
  have hr : (0 : ℝ) < rq := by simp [rq]
  have := box_hi hj (by omega)
  have := box_lo (n := j + 1) (by omega) (by omega)
  have := box_hi (n := j + 2) (by omega) (by omega)
  linarith

theorem atil1_gt : 1 / 50 + 1 / 5 < atil aW bW 0 1 := by
  have h := small_spec.2.2
  have h' : (((1 / 50 + 1 / 5 + 2 * rq : ℚ)) : ℝ) < ((yq 1 : ℚ) : ℝ) := by exact_mod_cast h
  push_cast at h'
  have := box_lo (n := 1) le_rfl (by norm_num)
  linarith

/-! ## 3. The `α` part -/

lemma atil_alpha (α : ℝ) (n : ℕ) : atil aW bW α n = atil aW bW 0 n + 2 * α / (n : ℝ) ^ 2 := by
  unfold atil; ring

/-- `2α/n²` is nondecreasing and concave on `n ≥ 1` for `α ≤ 0`. -/
theorem alpha_part {α : ℝ} (hα : α ≤ 0) {j : ℕ} (hj : 1 ≤ j) :
    2 * α / (j : ℝ) ^ 2 ≤ 2 * α / ((j + 1 : ℕ) : ℝ) ^ 2 ∧
    2 * α / (j : ℝ) ^ 2 - 2 * (2 * α / ((j + 1 : ℕ) : ℝ) ^ 2) + 2 * α / ((j + 2 : ℕ) : ℝ) ^ 2 ≤ 0 := by
  have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj
  push_cast
  set x : ℝ := (j : ℝ) with hxdef
  have hx : 0 < x := by linarith
  -- 1/x² is decreasing and convex
  have d1 : 1 / (x + 1) ^ 2 ≤ 1 / x ^ 2 := by
    apply one_div_le_one_div_of_le (by positivity); nlinarith
  have d2 : 0 ≤ 1 / x ^ 2 - 2 * (1 / (x + 1) ^ 2) + 1 / (x + 2) ^ 2 := by
    have e : 1 / x ^ 2 - 2 * (1 / (x + 1) ^ 2) + 1 / (x + 2) ^ 2 =
        (6 * x ^ 2 + 12 * x + 4) / (x ^ 2 * (x + 1) ^ 2 * (x + 2) ^ 2) := by
      field_simp; ring
    rw [e]; positivity
  have e1 : ∀ y : ℝ, 2 * α / y = 2 * α * (1 / y) := fun y => by ring
  rw [e1, e1, e1]
  constructor
  · nlinarith
  · have : 2 * α * (1 / x ^ 2) - 2 * (2 * α * (1 / (x + 1) ^ 2)) + 2 * α * (1 / (x + 2) ^ 2) =
        2 * α * (1 / x ^ 2 - 2 * (1 / (x + 1) ^ 2) + 1 / (x + 2) ^ 2) := by ring
    rw [this]; nlinarith

/-! ## 4. R1 from its tail -/

/-- **R1 tail (named Prop)**, at `α = 0`: `ã` nondecreasing from `j = 20` on and concave from `j = 19` on
(AUTOCORR_K2F.md section 2, written + Arb; Lean discharge: W-3 part 2). -/
def R1Tail : Prop :=
  (∀ j : ℕ, 20 ≤ j → atil aW bW 0 j ≤ atil aW bW 0 (j + 1)) ∧
  (∀ j : ℕ, 19 ≤ j → atil aW bW 0 j - 2 * atil aW bW 0 (j + 1) + atil aW bW 0 (j + 2) ≤ 0)

/-- R1 at `α = 0` on all of `1..N` from the exact head and the tail, as a statement about every `j` in range. -/
lemma shape0 {N : ℕ} (hT : N ≤ 20 ∨ R1Tail) :
    (∀ j, 1 ≤ j → j + 1 ≤ N → atil aW bW 0 j ≤ atil aW bW 0 (j + 1)) ∧
    (∀ j, 1 ≤ j → j + 2 ≤ N → atil aW bW 0 j - 2 * atil aW bW 0 (j + 1) + atil aW bW 0 (j + 2) ≤ 0) := by
  constructor
  · intro j hj hjN
    by_cases h : j ≤ 19
    · exact (atil0_D_small hj h).le
    · rcases hT with hT | hT
      · omega
      · exact hT.1 j (by omega)
  · intro j hj hjN
    by_cases h : j ≤ 18
    · exact (atil0_D2_small hj h).le
    · rcases hT with hT | hT
      · omega
      · exact hT.2 j (by omega)

theorem r1Shape_of {N : ℕ} (hT : N ≤ 20 ∨ R1Tail) {α μ : ℝ} (hα0 : -1 / 10 ≤ α) (hα1 : α ≤ 0)
    (hμ : μ < 1 / 50) : R1Shape N aW bW α μ := by
  obtain ⟨s1, s2⟩ := shape0 hT
  refine ⟨?_, ?_, ?_⟩
  · rw [atil_alpha α 1]
    have := atil1_gt
    norm_num
    linarith
  · intro j hj hjN
    have := (alpha_part hα1 hj).1
    have := s1 j hj hjN
    rw [atil_alpha α j, atil_alpha α (j + 1)]
    linarith
  · intro j hj hjN
    have := (alpha_part hα1 hj).2
    have := s2 j hj hjN
    rw [atil_alpha α j, atil_alpha α (j + 1), atil_alpha α (j + 2)]
    linarith

/-- **R1 from its tail**, every `N`, `−1/10 ≤ α ≤ 0`, `μ < 1/50`. -/
theorem r1Shape_of_tail (hT : R1Tail) {N : ℕ} {α μ : ℝ} (hα0 : -1 / 10 ≤ α) (hα1 : α ≤ 0) (hμ : μ < 1 / 50) :
    R1Shape N aW bW α μ :=
  r1Shape_of (Or.inr hT) hα0 hα1 hμ

/-- **R1 for every `N ≤ 20`, no hypothesis.** -/
theorem r1Shape_le20 {N : ℕ} (hN : N ≤ 20) {α μ : ℝ} (hα0 : -1 / 10 ≤ α) (hα1 : α ≤ 0) (hμ : μ < 1 / 50) :
    R1Shape N aW bW α μ :=
  r1Shape_of (Or.inl hN) hα0 hα1 hμ

/-! ## 5. The x = 2 chain with H3 and the head of R1 gone -/

/-- **Connes's x = 2 ground state, every `N ≥ 1`:** `I(t) < 0` at every zero `t > 0` of `F_N` off the lattice, given the
named Props `R1Tail` and R2 (any `−1/10 ≤ α ≤ 0`). H3 is `OddRowsHi.oddPD_x2`; R1 is `r1Shape_of_tail`. -/
theorem I_neg_ground_weil_R2 {N : ℕ} (hN : 1 ≤ N) :
    ∃ (ξ : ℤ → ℝ) (μ : ℝ), (∀ i : ℤ, ξ (-i) = ξ i) ∧ WeilCvS.WeilEig N ξ μ ∧ (∃ i ∈ idx N, ξ i ≠ 0) ∧ 0 ≤ ξ 0 ∧
      (∀ j, μ ≤ (SW_herm N).eigenvalues j) ∧
      ∀ {t α : ℝ}, 0 < t → -1 / 10 ≤ α → α ≤ 0 → (N ≤ 20 ∨ R1Tail) → R2Shape N aW bW α μ ξ →
        Real.sin (t * (Real.log 2 / 2)) ≠ 0 →
        ∫ y in (-(Real.log 2 / 2))..(Real.log 2 / 2),
          SineForm.cosPoly (Real.log 2) N (endA ξ) y * Real.cos (t * y) = 0 →
        Isum (Real.log 2) t N ξ < 0 := by
  obtain ⟨ξ, μ, hev, hW, hne, h0, hmin, hI⟩ := WindowShape.I_neg_ground_weil_R12 hN
  refine ⟨ξ, μ, hev, hW, hne, h0, hmin, fun {t α} ht hα0 hα1 hT R2 hlat hF => ?_⟩
  exact hI ht (OddRowsHi.oddPD_x2 hN hmin) (r1Shape_of hT hα0 hα1 (ground_lt_fiftieth hN hmin)) R2 hlat hF

/-- **`N ≤ 20`:** the x = 2 chain given R2 only. -/
theorem I_neg_ground_weil_R2_le20 {N : ℕ} (hN : 1 ≤ N) (hN20 : N ≤ 20) :
    ∃ (ξ : ℤ → ℝ) (μ : ℝ), (∀ i : ℤ, ξ (-i) = ξ i) ∧ WeilCvS.WeilEig N ξ μ ∧ (∃ i ∈ idx N, ξ i ≠ 0) ∧ 0 ≤ ξ 0 ∧
      (∀ j, μ ≤ (SW_herm N).eigenvalues j) ∧
      ∀ {t α : ℝ}, 0 < t → -1 / 10 ≤ α → α ≤ 0 → R2Shape N aW bW α μ ξ →
        Real.sin (t * (Real.log 2 / 2)) ≠ 0 →
        ∫ y in (-(Real.log 2 / 2))..(Real.log 2 / 2),
          SineForm.cosPoly (Real.log 2) N (endA ξ) y * Real.cos (t * y) = 0 →
        Isum (Real.log 2) t N ξ < 0 := by
  obtain ⟨ξ, μ, hev, hW, hne, h0, hmin, hI⟩ := I_neg_ground_weil_R2 hN
  exact ⟨ξ, μ, hev, hW, hne, h0, hmin, fun ht hα0 hα1 R2 => hI ht hα0 hα1 (Or.inl hN20) R2⟩

end ConnesCvS.WindowR1
