import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-!
# The hook length formula

The number of standard Young tableaux of shape `μ` is `|μ|! / ∏ h(x)`, the product over the cells
`x` of `μ` of their hook lengths (Frame, Robinson and Thrall 1954). A standard Young tableau is
a bijection from the cells to `{0, …, |μ| − 1}` increasing along rows and down columns; the hook
of a cell is the cell itself with the cells to its right and below it.

Mathlib has Young diagrams (`Mathlib.Combinatorics.Young.YoungDiagram`) and semistandard Young
tableaux, but not the hook length formula or a count of standard tableaux.

* `GraphClassics.HookLength.IsSYT`, `SYT`, `numSYT`: standard Young tableaux and their number.
* `GraphClassics.HookLength.hook_length_formula`: `numSYT μ * ∏_{x ∈ μ} h(x) = |μ|!`.
* `GraphClassics.HookLength.numSYT_eq_sum`: the branching rule, `numSYT μ = ∑_c numSYT (μ − c)`
  over the corners `c`.
* `GraphClassics.HookLength.sum_G`: the Greene–Nijenhuis–Wilf identity
  `∑_c ∏_{i < α} (1 + 1/(h(i, β) − 1)) ∏_{j < β} (1 + 1/(h(α, j) − 1)) = |μ|` over the corners
  `c = (α, β)`.
* `GraphClassics.HookLength.three_two_example`: shape `(3, 2)` has `5` standard tableaux.
* `GraphClassics.HookLength.three_two_control`: `5 < 5!`, so the row and column conditions are
  not vacuous.

## Proof

Greene, Nijenhuis and Wilf (1979), with the hook walk replaced by its closed form. The largest
entry of a tableau sits in a corner, which gives the branching rule. Removing the corner
`c = (α, β)` shortens by one exactly the hooks in row `α` and column `β`, so
`∏_μ h = G(c) · ∏_{μ − c} h` with `G(c)` the product above. By induction it remains to show
`∑_c G(c) = |μ|`. Expanding `G(c)` as a sum over the cells `x = (a, b)` weakly above and left of
`c` gives terms `P(x, c)` (`sum_P_cells`), and `∑_c P(x, c) = 1` for every cell `x`
(`sum_P_corners`), by induction on the distance from `x` to the rim using
`(h(a, b) − 1) P((a, b), c) = ∑_{b'} P((a, b'), c) + ∑_{a'} P((a', b), c)` (`P_rec`), which rests
on the hook identity `h(a, b) + 1 = h(a, β) + h(α, b)` (`hook_add_one`).
-/

open Finset YoungDiagram

namespace GraphClassics.HookLength

/-! ### Telescoping -/

/-- `X q α a = q a · ∏_{a < i < α} (1 + q i)` for `a < α`, and `1` for `a ≥ α`. -/
def X (q : ℕ → ℚ) (α a : ℕ) : ℚ := if a < α then q a * ∏ i ∈ Ico (a + 1) α, (1 + q i) else 1

theorem sum_X (q : ℕ → ℚ) (α : ℕ) :
    ∀ k a, a + k = α → ∑ a' ∈ Ico a (α + 1), X q α a' = ∏ i ∈ Ico a α, (1 + q i)
  | 0, a, h => by
    subst h
    simp [X]
  | k + 1, a, h => by
    rw [sum_eq_sum_Ico_succ_bot (by omega), sum_X q α k (a + 1) (by omega),
      prod_eq_prod_Ico_succ_bot (by omega : a < α)]
    simp only [X, show a < α by omega, ↓reduceIte]
    ring

/-! ### Hooks and corners -/

variable (μ : YoungDiagram)

/-- The hook length of the cell `x`: the cells to its right in its row, below it in its column,
and itself. -/
def hook (x : ℕ × ℕ) : ℕ := (μ.rowLen x.1 - x.2) + (μ.colLen x.2 - x.1) - 1

/-- A corner: a cell with no cell below it and none to its right. -/
def IsCorner (c : ℕ × ℕ) : Prop := c ∈ μ ∧ (c.1 + 1, c.2) ∉ μ ∧ (c.1, c.2 + 1) ∉ μ

instance : DecidablePred (IsCorner μ) := fun c => by unfold IsCorner; infer_instance

/-- The corners of `μ`. -/
def corners : Finset (ℕ × ℕ) := μ.cells.filter (IsCorner μ)

variable {μ}

theorem mem_corners {c : ℕ × ℕ} : c ∈ corners μ ↔ IsCorner μ c := by
  simp only [corners, mem_filter, mem_cells]
  exact ⟨fun h => h.2, fun h => ⟨h.1, h⟩⟩

theorem rowLen_of_corner {c : ℕ × ℕ} (hc : IsCorner μ c) : μ.rowLen c.1 = c.2 + 1 := by
  have h1 := mem_iff_lt_rowLen.mp hc.1
  have h2 : ¬ c.2 + 1 < μ.rowLen c.1 := fun h => hc.2.2 (mem_iff_lt_rowLen.mpr h)
  omega

theorem colLen_of_corner {c : ℕ × ℕ} (hc : IsCorner μ c) : μ.colLen c.2 = c.1 + 1 := by
  have h1 := mem_iff_lt_colLen.mp hc.1
  have h2 : ¬ c.1 + 1 < μ.colLen c.2 := fun h => hc.2.1 (mem_iff_lt_colLen.mpr h)
  omega

theorem hook_corner {c : ℕ × ℕ} (hc : IsCorner μ c) : hook μ c = 1 := by
  simp only [hook, rowLen_of_corner hc, colLen_of_corner hc]
  omega

/-- Facts about the cells weakly above and to the left of a corner. -/
theorem le_corner_facts {c : ℕ × ℕ} (hc : IsCorner μ c) {a b : ℕ} (ha : a ≤ c.1) (hb : b ≤ c.2) :
    c.2 + 1 ≤ μ.rowLen a ∧ c.1 + 1 ≤ μ.colLen b := by
  have h1 := μ.rowLen_anti a c.1 ha
  have h2 := μ.colLen_anti b c.2 hb
  rw [rowLen_of_corner hc] at h1
  rw [colLen_of_corner hc] at h2
  exact ⟨h1, h2⟩

/-- **The hook identity** `h(a, b) + 1 = h(a, β) + h(α, b)` for a corner `(α, β)` and
`a ≤ α`, `b ≤ β`. -/
theorem hook_add_one {c : ℕ × ℕ} (hc : IsCorner μ c) {a b : ℕ} (ha : a ≤ c.1) (hb : b ≤ c.2) :
    hook μ (a, b) + 1 = hook μ (a, c.2) + hook μ (c.1, b) := by
  obtain ⟨h1, h2⟩ := le_corner_facts hc ha hb
  have h3 := rowLen_of_corner hc
  have h4 := colLen_of_corner hc
  simp only [hook]
  omega

theorem two_le_hook_row {c : ℕ × ℕ} (hc : IsCorner μ c) {a : ℕ} (ha : a < c.1) :
    2 ≤ hook μ (a, c.2) := by
  obtain ⟨h1, -⟩ := le_corner_facts hc ha.le le_rfl
  have h4 := colLen_of_corner hc
  simp only [hook]
  omega

theorem two_le_hook_col {c : ℕ × ℕ} (hc : IsCorner μ c) {b : ℕ} (hb : b < c.2) :
    2 ≤ hook μ (c.1, b) := by
  obtain ⟨-, h2⟩ := le_corner_facts hc le_rfl hb.le
  have h3 := rowLen_of_corner hc
  simp only [hook]
  omega

/-! ### The hook walk weights (Greene–Nijenhuis–Wilf) -/

variable (μ)

/-- `1 / (h(i, β) − 1)` along the column of the corner `c = (α, β)`. -/
def qr (c : ℕ × ℕ) (i : ℕ) : ℚ := ((hook μ (i, c.2) : ℚ) - 1)⁻¹

/-- `1 / (h(α, j) − 1)` along the row of the corner `c = (α, β)`. -/
def qc (c : ℕ × ℕ) (j : ℕ) : ℚ := ((hook μ (c.1, j) : ℚ) - 1)⁻¹

/-- The probability that the hook walk started at `x` ends at the corner `c`, in closed form. -/
def P (x c : ℕ × ℕ) : ℚ :=
  if x.1 ≤ c.1 ∧ x.2 ≤ c.2 then X (qr μ c) c.1 x.1 * X (qc μ c) c.2 x.2 else 0

variable {μ}

/-- `∑_{a < a' ≤ α} X(a') = X(a) (h(a, β) − 1)`. -/
theorem sum_X_row {c : ℕ × ℕ} (hc : IsCorner μ c) {a : ℕ} (ha : a ≤ c.1) :
    ∑ a' ∈ Ico (a + 1) (c.1 + 1), X (qr μ c) c.1 a' =
      X (qr μ c) c.1 a * ((hook μ (a, c.2) : ℚ) - 1) := by
  rcases ha.lt_or_eq with ha | rfl
  · rw [sum_X _ _ (c.1 - (a + 1)) (a + 1) (by omega)]
    have h2 := two_le_hook_row hc ha
    have hne : ((hook μ (a, c.2) : ℚ) - 1) ≠ 0 := by
      have : (2 : ℚ) ≤ hook μ (a, c.2) := by exact_mod_cast h2
      linarith
    simp only [X, ha, ↓reduceIte, qr]
    field_simp
  · simp [hook_corner hc]

/-- `∑_{b < b' ≤ β} X(b') = X(b) (h(α, b) − 1)`. -/
theorem sum_X_col {c : ℕ × ℕ} (hc : IsCorner μ c) {b : ℕ} (hb : b ≤ c.2) :
    ∑ b' ∈ Ico (b + 1) (c.2 + 1), X (qc μ c) c.2 b' =
      X (qc μ c) c.2 b * ((hook μ (c.1, b) : ℚ) - 1) := by
  rcases hb.lt_or_eq with hb | rfl
  · rw [sum_X _ _ (c.2 - (b + 1)) (b + 1) (by omega)]
    have h2 := two_le_hook_col hc hb
    have hne : ((hook μ (c.1, b) : ℚ) - 1) ≠ 0 := by
      have : (2 : ℚ) ≤ hook μ (c.1, b) := by exact_mod_cast h2
      linarith
    simp only [X, hb, ↓reduceIte, qc]
    field_simp
  · simp [hook_corner hc]

/-- **The hook walk recursion.** From `x`, the walk moves to one of the `h(x) − 1` other cells of
the hook of `x`, uniformly. -/
theorem P_rec {c : ℕ × ℕ} (hc : IsCorner μ c) (a b : ℕ) :
    ((hook μ (a, b) : ℚ) - 1) * P μ (a, b) c =
      ∑ b' ∈ Ioo b (μ.rowLen a), P μ (a, b') c + ∑ a' ∈ Ioo a (μ.colLen b), P μ (a', b) c := by
  by_cases hg : a ≤ c.1 ∧ b ≤ c.2
  · obtain ⟨ha, hb⟩ := hg
    obtain ⟨h1, h2⟩ := le_corner_facts hc ha hb
    have hrow : ∑ b' ∈ Ioo b (μ.rowLen a), P μ (a, b') c =
        X (qr μ c) c.1 a * (X (qc μ c) c.2 b * ((hook μ (c.1, b) : ℚ) - 1)) := by
      rw [← sum_X_col hc hb, mul_sum]
      rw [← sum_filter_add_sum_filter_not (Ioo b (μ.rowLen a)) (· ≤ c.2)]
      rw [sum_eq_zero (s := filter (fun b' => ¬ b' ≤ c.2) _) (fun b' hb' => by
        simp only [mem_filter] at hb'
        simp [P, hb'.2]), add_zero]
      have hset : (Ioo b (μ.rowLen a)).filter (· ≤ c.2) = Ico (b + 1) (c.2 + 1) := by
        ext b'
        simp only [mem_filter, mem_Ioo, mem_Ico]
        omega
      rw [hset]
      refine sum_congr rfl fun b' hb' => ?_
      rw [mem_Ico] at hb'
      simp [P, ha, show b' ≤ c.2 by omega]
    have hcol : ∑ a' ∈ Ioo a (μ.colLen b), P μ (a', b) c =
        X (qc μ c) c.2 b * (X (qr μ c) c.1 a * ((hook μ (a, c.2) : ℚ) - 1)) := by
      rw [← sum_X_row hc ha, mul_sum]
      rw [← sum_filter_add_sum_filter_not (Ioo a (μ.colLen b)) (· ≤ c.1)]
      rw [sum_eq_zero (s := filter (fun a' => ¬ a' ≤ c.1) _) (fun a' ha' => by
        simp only [mem_filter] at ha'
        simp [P, ha'.2]), add_zero]
      have hset : (Ioo a (μ.colLen b)).filter (· ≤ c.1) = Ico (a + 1) (c.1 + 1) := by
        ext a'
        simp only [mem_filter, mem_Ioo, mem_Ico]
        omega
      rw [hset]
      refine sum_congr rfl fun a' ha' => ?_
      rw [mem_Ico] at ha'
      simp [P, hb, show a' ≤ c.1 by omega, mul_comm]
    rw [hrow, hcol]
    have hid : (hook μ (a, b) : ℚ) + 1 = hook μ (a, c.2) + hook μ (c.1, b) := by
      exact_mod_cast hook_add_one hc ha hb
    simp only [P, ha, hb, and_self, ↓reduceIte]
    linear_combination (X (qr μ c) c.1 a * X (qc μ c) c.2 b) * hid
  · have hz : P μ (a, b) c = 0 := by simp [P, hg]
    rw [hz, mul_zero]
    symm
    refine add_eq_zero_iff_of_nonneg ?_ ?_ |>.mpr ⟨?_, ?_⟩
    all_goals first
      | exact le_of_eq (sum_eq_zero fun y hy => by
          simp only [mem_Ioo] at hy
          simp only [P]
          split_ifs <;> first | omega | rfl).symm
      | exact sum_eq_zero fun y hy => by
          simp only [mem_Ioo] at hy
          simp only [P]
          split_ifs <;> first | omega | rfl

/-- From every cell the hook walk ends at some corner: `∑_c P(x, c) = 1`. -/
theorem sum_P_corners : ∀ n, ∀ x ∈ μ, μ.colLen 0 + μ.rowLen 0 - (x.1 + x.2) = n →
    ∑ c ∈ corners μ, P μ x c = 1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  rintro ⟨a, b⟩ hx rfl
  have hR := mem_iff_lt_rowLen.mp hx
  have hC := mem_iff_lt_colLen.mp hx
  have hR0 := μ.rowLen_anti 0 a (Nat.zero_le _)
  have hC0 := μ.colLen_anti 0 b (Nat.zero_le _)
  by_cases hcx : IsCorner μ (a, b)
  · rw [sum_eq_single_of_mem (a, b) (mem_corners.mpr hcx)]
    · simp [P, X]
    · intro c hc hne
      have hcc := mem_corners.mp hc
      simp only [P]
      split_ifs with hg
      · exfalso
        obtain ⟨h1, h2⟩ := hg
        rcases h1.lt_or_eq with h1 | h1
        · exact hcx.2.1 (μ.up_left_mem (by simpa using h1) h2 hcc.1)
        · rcases h2.lt_or_eq with h2 | h2
          · exact hcx.2.2 (μ.up_left_mem (by simp [h1]) (by simpa using h2) hcc.1)
          · exact hne (Prod.ext h1.symm h2.symm)
      · rfl
  · have hh : 2 ≤ hook μ (a, b) := by
      simp only [IsCorner, not_and_or, not_not] at hcx
      rcases hcx with h | h | h
      · exact absurd hx h
      · have := mem_iff_lt_colLen.mp h; simp only [hook]; omega
      · have := mem_iff_lt_rowLen.mp h; simp only [hook]; omega
    have hne : ((hook μ (a, b) : ℚ) - 1) ≠ 0 := by
      have : (2 : ℚ) ≤ hook μ (a, b) := by exact_mod_cast hh
      linarith
    have key : ((hook μ (a, b) : ℚ) - 1) * ∑ c ∈ corners μ, P μ (a, b) c =
        ((hook μ (a, b) : ℚ) - 1) * 1 := by
      rw [mul_sum, sum_congr rfl fun c hc => P_rec (mem_corners.mp hc) a b, sum_add_distrib,
        sum_comm, sum_comm (s := corners μ)]
      rw [sum_congr rfl fun b' hb' => ih _ (by
          simp only [mem_Ioo] at hb'
          simp only; omega) (a, b') (mem_iff_lt_rowLen.mpr (mem_Ioo.mp hb').2) rfl,
        sum_congr rfl fun a' ha' => ih _ (by
          simp only [mem_Ioo] at ha'
          simp only; omega) (a', b) (mem_iff_lt_colLen.mpr (mem_Ioo.mp ha').2) rfl]
      simp only [sum_const, Nat.card_Ioo, nsmul_eq_mul, mul_one]
      have e0 : (μ.rowLen a - b - 1) + (μ.colLen b - a - 1) + 1 = hook μ (a, b) := by
        simp only [hook]
        omega
      rw [← e0]
      push_cast
      ring
    exact mul_left_cancel₀ hne key

variable (μ) in
/-- `G(c) = ∏_{i < α} h(i, β)/(h(i, β) − 1) · ∏_{j < β} h(α, j)/(h(α, j) − 1)` for `c = (α, β)`,
written with `1 + 1/(h − 1)`. -/
def G (c : ℕ × ℕ) : ℚ := (∏ i ∈ range c.1, (1 + qr μ c i)) * ∏ j ∈ range c.2, (1 + qc μ c j)

/-- Summing the walk weights over the starting cell: `∑_x P(x, c) = G(c)`. -/
theorem sum_P_cells {c : ℕ × ℕ} (hc : IsCorner μ c) : ∑ x ∈ μ.cells, P μ x c = G μ c := by
  have hset : μ.cells.filter (fun x => x.1 ≤ c.1 ∧ x.2 ≤ c.2) =
      range (c.1 + 1) ×ˢ range (c.2 + 1) := by
    ext ⟨a, b⟩
    simp only [mem_filter, mem_cells, mem_product, mem_range]
    constructor
    · rintro ⟨-, h1, h2⟩; omega
    · rintro ⟨h1, h2⟩
      exact ⟨μ.up_left_mem (by omega) (by omega) hc.1, by omega, by omega⟩
  simp only [P]
  rw [← sum_filter, hset, sum_product, ← sum_mul_sum, G, range_eq_Ico, range_eq_Ico,
    range_eq_Ico, range_eq_Ico, sum_X _ _ c.1 0 (by omega), sum_X _ _ c.2 0 (by omega)]

/-- **The Greene–Nijenhuis–Wilf identity.** `∑_{corners c} G(c) = |μ|`. -/
theorem sum_G : ∑ c ∈ corners μ, G μ c = μ.card := by
  rw [← sum_congr rfl fun c hc => sum_P_cells (mem_corners.mp hc), sum_comm,
    sum_congr rfl fun x hx => sum_P_corners _ x hx rfl]
  simp [YoungDiagram.card]

/-! ### Removing a corner -/

variable (μ) in
/-- The Young diagram `μ` with the corner `c` removed. -/
def eraseCorner (c : ℕ × ℕ) (hc : IsCorner μ c) : YoungDiagram where
  cells := μ.cells.erase c
  isLowerSet := by
    intro x y hyx hx
    rw [mem_coe, mem_erase] at hx ⊢
    refine ⟨fun hyc => ?_, μ.isLowerSet hyx hx.2⟩
    subst hyc
    obtain ⟨h1, h2⟩ := Prod.mk_le_mk.mp hyx
    rcases h1.lt_or_eq with h1 | h1
    · exact hc.2.1 (μ.up_left_mem (by simpa using h1) h2 hx.2)
    · rcases h2.lt_or_eq with h2 | h2
      · exact hc.2.2 (μ.up_left_mem h1.le (by simpa using h2) hx.2)
      · exact hx.1 (Prod.ext h1.symm h2.symm)

theorem mem_eraseCorner {c : ℕ × ℕ} {hc : IsCorner μ c} {x : ℕ × ℕ} :
    x ∈ eraseCorner μ c hc ↔ x ≠ c ∧ x ∈ μ := by
  show x ∈ μ.cells.erase c ↔ _
  rw [mem_erase, mem_cells]

theorem cells_eraseCorner {c : ℕ × ℕ} {hc : IsCorner μ c} :
    (eraseCorner μ c hc).cells = μ.cells.erase c := rfl

theorem card_eraseCorner {c : ℕ × ℕ} (hc : IsCorner μ c) :
    (eraseCorner μ c hc).card + 1 = μ.card := by
  simp only [YoungDiagram.card, cells_eraseCorner]
  exact card_erase_add_one hc.1

theorem eq_of_forall_lt_iff {m n : ℕ} (h : ∀ j, j < m ↔ j < n) : m = n := by
  rcases lt_trichotomy m n with h1 | h1 | h1
  · exact absurd ((h m).mpr h1) (lt_irrefl _)
  · exact h1
  · exact absurd ((h n).mp h1) (lt_irrefl _)

theorem rowLen_eraseCorner {c : ℕ × ℕ} (hc : IsCorner μ c) (i : ℕ) :
    (eraseCorner μ c hc).rowLen i = if i = c.1 then c.2 else μ.rowLen i := by
  apply eq_of_forall_lt_iff
  intro j
  rw [← mem_iff_lt_rowLen, mem_eraseCorner]
  split_ifs with hi
  · subst hi
    rw [mem_iff_lt_rowLen, rowLen_of_corner hc]
    constructor
    · rintro ⟨hne, hj⟩
      have : j ≠ c.2 := fun e => hne (Prod.ext rfl e)
      omega
    · intro hj
      exact ⟨fun e => by rw [Prod.ext_iff] at e; simp at e; omega, by omega⟩
  · rw [mem_iff_lt_rowLen]
    exact ⟨fun h => h.2, fun h => ⟨fun e => hi (by rw [← e]), h⟩⟩

theorem colLen_eraseCorner {c : ℕ × ℕ} (hc : IsCorner μ c) (j : ℕ) :
    (eraseCorner μ c hc).colLen j = if j = c.2 then c.1 else μ.colLen j := by
  apply eq_of_forall_lt_iff
  intro i
  rw [← mem_iff_lt_colLen, mem_eraseCorner]
  split_ifs with hj
  · subst hj
    rw [mem_iff_lt_colLen, colLen_of_corner hc]
    constructor
    · rintro ⟨hne, hi⟩
      have : i ≠ c.1 := fun e => hne (Prod.ext e rfl)
      omega
    · intro hi
      exact ⟨fun e => by rw [Prod.ext_iff] at e; simp at e; omega, by omega⟩
  · rw [mem_iff_lt_colLen]
    exact ⟨fun h => h.2, fun h => ⟨fun e => hj (by rw [← e]), h⟩⟩

/-- Removing a corner shortens the hooks of the cells in its row and its column by one. -/
theorem hook_eraseCorner {c : ℕ × ℕ} (hc : IsCorner μ c) {x : ℕ × ℕ}
    (hx : x ∈ eraseCorner μ c hc) :
    hook (eraseCorner μ c hc) x + (if x.1 = c.1 ∨ x.2 = c.2 then 1 else 0) = hook μ x := by
  obtain ⟨hne, hxμ⟩ := mem_eraseCorner.mp hx
  have hR := mem_iff_lt_rowLen.mp hxμ
  have hC := mem_iff_lt_colLen.mp hxμ
  have hR' := mem_iff_lt_rowLen.mp hx
  have hC' := mem_iff_lt_colLen.mp hx
  simp only [hook, rowLen_eraseCorner hc, colLen_eraseCorner hc] at hR' hC' ⊢
  have h1 := rowLen_of_corner hc
  have h2 := colLen_of_corner hc
  have hne' : ¬ (x.1 = c.1 ∧ x.2 = c.2) := fun h => hne (Prod.ext h.1 h.2)
  by_cases e1 : x.1 = c.1
  · have k1 : μ.rowLen x.1 = c.2 + 1 := by rw [e1]; exact h1
    by_cases e2 : x.2 = c.2
    · exact absurd ⟨e1, e2⟩ hne'
    · simp only [e1, e2, or_false, ↓reduceIte] at hR' hC' ⊢
      rw [e1] at k1 hC
      omega
  · by_cases e2 : x.2 = c.2
    · have k2 : μ.colLen x.2 = c.1 + 1 := by rw [e2]; exact h2
      simp only [e1, e2, or_true, ↓reduceIte] at hR' hC' ⊢
      rw [e2] at k2 hR
      omega
    · simp only [e1, e2, or_self, ↓reduceIte] at hR' hC' ⊢
      omega

theorem one_le_hook {x : ℕ × ℕ} (hx : x ∈ μ) : 1 ≤ hook μ x := by
  have := mem_iff_lt_rowLen.mp hx
  have := mem_iff_lt_colLen.mp hx
  simp only [hook]
  omega

theorem row_lt_of_corner {c : ℕ × ℕ} (hc : IsCorner μ c) {x : ℕ × ℕ} (hxμ : x ∈ μ) (hne : x ≠ c)
    (e1 : x.1 = c.1) : x.2 < c.2 := by
  have h := mem_iff_lt_rowLen.mp hxμ
  rw [e1, rowLen_of_corner hc] at h
  have : x.2 ≠ c.2 := fun e => hne (Prod.ext e1 e)
  omega

theorem col_lt_of_corner {c : ℕ × ℕ} (hc : IsCorner μ c) {x : ℕ × ℕ} (hxμ : x ∈ μ) (hne : x ≠ c)
    (e2 : x.2 = c.2) : x.1 < c.1 := by
  have h := mem_iff_lt_colLen.mp hxμ
  rw [e2, colLen_of_corner hc] at h
  have : x.1 ≠ c.1 := fun e => hne (Prod.ext e e2)
  omega

variable (μ) in
/-- The factor by which the hook of `x` shrinks when the corner `c` is removed. -/
def fac (c x : ℕ × ℕ) : ℚ :=
  if x.1 = c.1 then 1 + qc μ c x.2 else if x.2 = c.2 then 1 + qr μ c x.1 else 1

theorem hook_eq_mul {c : ℕ × ℕ} (hc : IsCorner μ c) {x : ℕ × ℕ}
    (hx : x ∈ eraseCorner μ c hc) :
    (hook μ x : ℚ) = hook (eraseCorner μ c hc) x * fac μ c x := by
  have H := hook_eraseCorner hc hx
  obtain ⟨hne, hxμ⟩ := mem_eraseCorner.mp hx
  by_cases e1 : x.1 = c.1
  · have h2 := two_le_hook_col hc (row_lt_of_corner hc hxμ hne e1)
    have hxe : (c.1, x.2) = x := Prod.ext e1.symm rfl
    rw [hxe] at h2
    simp only [e1, true_or, ↓reduceIte, fac, qc, hxe] at H ⊢
    have h3 : (hook (eraseCorner μ c hc) x : ℚ) = hook μ x - 1 := by
      rw [← H]; push_cast; ring
    have h4 : (hook μ x : ℚ) - 1 ≠ 0 := by
      have : (2 : ℚ) ≤ hook μ x := by exact_mod_cast h2
      linarith
    rw [h3]
    field_simp
    ring
  · by_cases e2 : x.2 = c.2
    · have h2 := two_le_hook_row hc (col_lt_of_corner hc hxμ hne e2)
      have hxe : (x.1, c.2) = x := Prod.ext rfl e2.symm
      rw [hxe] at h2
      simp only [e1, e2, or_true, ↓reduceIte, fac, qr, hxe] at H ⊢
      have h3 : (hook (eraseCorner μ c hc) x : ℚ) = hook μ x - 1 := by
        rw [← H]; push_cast; ring
      have h4 : (hook μ x : ℚ) - 1 ≠ 0 := by
        have : (2 : ℚ) ≤ hook μ x := by exact_mod_cast h2
        linarith
      rw [h3]
      field_simp
      ring
    · simp only [e1, e2, or_self, ↓reduceIte, fac, add_zero] at H ⊢
      rw [H, mul_one]

theorem prod_fac {c : ℕ × ℕ} (hc : IsCorner μ c) :
    ∏ x ∈ (eraseCorner μ c hc).cells, fac μ c x = G μ c := by
  set A := (range c.1).image fun i => (i, c.2)
  set B := (range c.2).image fun j => (c.1, j)
  have hsub : A ∪ B ⊆ (eraseCorner μ c hc).cells := by
    intro x hx
    rw [mem_cells, mem_eraseCorner]
    rcases mem_union.mp hx with hx | hx
    · obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
      rw [mem_range] at hi
      refine ⟨fun e => by rw [Prod.ext_iff] at e; simp at e; omega, ?_⟩
      rw [mem_iff_lt_colLen, colLen_of_corner hc]; omega
    · obtain ⟨j, hj, rfl⟩ := mem_image.mp hx
      rw [mem_range] at hj
      refine ⟨fun e => by rw [Prod.ext_iff] at e; simp at e; omega, ?_⟩
      rw [mem_iff_lt_rowLen, rowLen_of_corner hc]; omega
  rw [← prod_subset hsub]
  · rw [prod_union, prod_image, prod_image, G]
    · congr 1
      · refine prod_congr rfl fun i hi => ?_
        rw [mem_range] at hi
        have : i ≠ c.1 := by omega
        simp [fac, this]
      · refine prod_congr rfl fun j _ => ?_
        simp [fac]
    · intro a _ b _ e; simpa using e
    · intro a _ b _ e; simpa using e
    · rw [disjoint_left]
      intro x hxA hxB
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hxA
      obtain ⟨j, -, e⟩ := mem_image.mp hxB
      rw [mem_range] at hi
      rw [Prod.ext_iff] at e; simp at e; omega
  · intro x hx hxAB
    rw [mem_cells, mem_eraseCorner] at hx
    obtain ⟨hne, hxμ⟩ := hx
    by_cases e1 : x.1 = c.1
    · exact absurd (show x ∈ A ∪ B from mem_union_right _ (mem_image.mpr ⟨x.2,
        mem_range.mpr (row_lt_of_corner hc hxμ hne e1), Prod.ext e1.symm rfl⟩)) hxAB
    · by_cases e2 : x.2 = c.2
      · exact absurd (show x ∈ A ∪ B from mem_union_left _ (mem_image.mpr ⟨x.1,
          mem_range.mpr (col_lt_of_corner hc hxμ hne e2), Prod.ext rfl e2.symm⟩)) hxAB
      · simp [fac, e1, e2]

/-- **The hook product ratio**: `∏_μ h = G(c) · ∏_{μ − c} h`. -/
theorem prod_hook_eraseCorner {c : ℕ × ℕ} (hc : IsCorner μ c) :
    ∏ x ∈ μ.cells, (hook μ x : ℚ) =
      G μ c * ∏ x ∈ (eraseCorner μ c hc).cells, (hook (eraseCorner μ c hc) x : ℚ) := by
  rw [← insert_erase ((mem_cells _).mpr hc.1), prod_insert (notMem_erase _ _), hook_corner hc,
    Nat.cast_one, one_mul, ← cells_eraseCorner (hc := hc),
    prod_congr rfl fun x hx => hook_eq_mul hc ((mem_cells _).mp hx), prod_mul_distrib, prod_fac hc,
    mul_comm]

/-! ### Standard Young tableaux -/

variable (μ) in
/-- A standard Young tableau of shape `μ`: a bijection from the cells of `μ` to
`{0, 1, …, |μ| − 1}` increasing along each row and down each column. -/
def IsSYT (T : μ.cells → Fin μ.card) : Prop :=
  Function.Bijective T ∧
    (∀ x y : μ.cells, x.1.1 = y.1.1 → x.1.2 < y.1.2 → T x < T y) ∧
    (∀ x y : μ.cells, x.1.2 = y.1.2 → x.1.1 < y.1.1 → T x < T y)

variable (μ) in
/-- The standard Young tableaux of shape `μ`. -/
abbrev SYT : Type := {T : μ.cells → Fin μ.card // IsSYT μ T}

noncomputable instance : Fintype (SYT μ) := by classical infer_instance

variable (μ) in
/-- The number of standard Young tableaux of shape `μ`. -/
noncomputable def numSYT : ℕ := Fintype.card (SYT μ)

theorem card_cells_type : Fintype.card μ.cells = μ.card := by
  simp [YoungDiagram.card]

/-- Removing the corner `c`, which holds the largest entry, from a standard Young tableau. -/
noncomputable def fiberEquiv {c : ℕ × ℕ} (hc : IsCorner μ c) :
    {T : SYT μ // (T.1 ⟨c, (mem_cells _).mpr hc.1⟩ : ℕ) = (eraseCorner μ c hc).card} ≃
      SYT (eraseCorner μ c hc) where
  toFun T := ⟨fun x => ⟨T.1.1 ⟨x.1, mem_of_mem_erase x.2⟩, by
      have hcard := card_eraseCorner hc
      have hlt := (T.1.1 ⟨x.1, mem_of_mem_erase x.2⟩).2
      have hne : (T.1.1 ⟨x.1, mem_of_mem_erase x.2⟩ : ℕ) ≠ (eraseCorner μ c hc).card := by
        intro e
        have := T.1.2.1.1 (Fin.ext (e.trans T.2.symm))
        exact (mem_erase.mp x.2).1 (congrArg Subtype.val this)
      omega⟩, by
      refine ⟨(Fintype.bijective_iff_injective_and_card _).mpr ⟨fun x y e => ?_, ?_⟩, ?_, ?_⟩
      · have e' := congrArg Fin.val e
        simp only at e'
        have h := congrArg Subtype.val (T.1.2.1.1 (Fin.ext e'))
        exact Subtype.ext h
      · rw [card_cells_type, Fintype.card_fin]
      · intro x y h1 h2
        exact Fin.mk_lt_mk.mpr (T.1.2.2.1 ⟨x.1, _⟩ ⟨y.1, _⟩ h1 h2)
      · intro x y h1 h2
        exact Fin.mk_lt_mk.mpr (T.1.2.2.2 ⟨x.1, _⟩ ⟨y.1, _⟩ h1 h2)⟩
  invFun S := ⟨⟨fun x => if h : x.1 = c then ⟨(eraseCorner μ c hc).card, by
        have := card_eraseCorner hc; omega⟩
      else ⟨S.1 ⟨x.1, mem_erase.mpr ⟨h, x.2⟩⟩, by
        have := card_eraseCorner hc; have := (S.1 ⟨x.1, mem_erase.mpr ⟨h, x.2⟩⟩).2; omega⟩, by
      have hS := S.2
      refine ⟨(Fintype.bijective_iff_injective_and_card _).mpr ⟨fun x y e => ?_, ?_⟩, ?_, ?_⟩
      · by_cases hx : x.1 = c <;> by_cases hy : y.1 = c
        · exact Subtype.ext (hx.trans hy.symm)
        · simp only [hx, hy, ↓reduceDIte, Fin.mk.injEq] at e
          have := (S.1 ⟨y.1, mem_erase.mpr ⟨hy, y.2⟩⟩).2; omega
        · simp only [hx, hy, ↓reduceDIte, Fin.mk.injEq] at e
          have := (S.1 ⟨x.1, mem_erase.mpr ⟨hx, x.2⟩⟩).2; omega
        · simp only [hx, hy, ↓reduceDIte, Fin.mk.injEq] at e
          have h := congrArg Subtype.val (hS.1.1 (Fin.ext e))
          exact Subtype.ext h
      · rw [card_cells_type, Fintype.card_fin]
      · intro x y h1 h2
        by_cases hy : y.1 = c
        · have hx : x.1 ≠ c := fun hx => by rw [← hy] at hx; rw [hx] at h2; exact lt_irrefl _ h2
          simp only [hx, hy, ↓reduceDIte, Fin.mk_lt_mk]
          exact (S.1 ⟨x.1, mem_erase.mpr ⟨hx, x.2⟩⟩).2
        · by_cases hx : x.1 = c
          · have := row_lt_of_corner hc ((mem_cells _).mp y.2) hy (h1 ▸ congrArg Prod.fst hx)
            rw [hx] at h2; omega
          · simp only [hx, hy, ↓reduceDIte, Fin.mk_lt_mk]
            exact hS.2.1 ⟨x.1, _⟩ ⟨y.1, _⟩ h1 h2
      · intro x y h1 h2
        by_cases hy : y.1 = c
        · have hx : x.1 ≠ c := fun hx => by rw [← hy] at hx; rw [hx] at h2; exact lt_irrefl _ h2
          simp only [hx, hy, ↓reduceDIte, Fin.mk_lt_mk]
          exact (S.1 ⟨x.1, mem_erase.mpr ⟨hx, x.2⟩⟩).2
        · by_cases hx : x.1 = c
          · have := col_lt_of_corner hc ((mem_cells _).mp y.2) hy (h1 ▸ congrArg Prod.snd hx)
            rw [hx] at h2; omega
          · simp only [hx, hy, ↓reduceDIte, Fin.mk_lt_mk]
            exact hS.2.2 ⟨x.1, _⟩ ⟨y.1, _⟩ h1 h2⟩, by simp⟩
  left_inv T := by
    refine Subtype.ext (Subtype.ext (funext fun x => Fin.ext ?_))
    by_cases hx : x.1 = c
    · simp only [hx, ↓reduceDIte]
      have hxc : x = ⟨c, (mem_cells _).mpr hc.1⟩ := Subtype.ext hx
      rw [hxc]
      exact T.2.symm
    · simp only [hx, ↓reduceDIte]
  right_inv S := by
    refine Subtype.ext (funext fun x => Fin.ext ?_)
    have hx : x.1 ≠ c := (mem_erase.mp x.2).1
    simp only [hx, ↓reduceDIte]

variable (μ) in
/-- `μ` with `c` removed, if `c` is a corner. -/
def del (c : ℕ × ℕ) : YoungDiagram := if h : IsCorner μ c then eraseCorner μ c h else μ

theorem del_of_corner {c : ℕ × ℕ} (hc : IsCorner μ c) : del μ c = eraseCorner μ c hc := by
  simp only [del, hc, ↓reduceDIte]

/-- The cell holding the largest entry of a standard Young tableau is a corner. -/
theorem isCorner_of_last (T : SYT μ) (x : μ.cells) (hx : (T.1 x : ℕ) + 1 = μ.card) :
    IsCorner μ x.1 := by
  refine ⟨(mem_cells _).mp x.2, fun h => ?_, fun h => ?_⟩
  · have h1 := T.2.2.2 x ⟨_, (mem_cells _).mpr h⟩ rfl (Nat.lt_succ_self _)
    have h2 := (T.1 ⟨_, (mem_cells _).mpr h⟩).2
    rw [Fin.lt_def] at h1
    omega
  · have h1 := T.2.2.1 x ⟨_, (mem_cells _).mpr h⟩ rfl (Nat.lt_succ_self _)
    have h2 := (T.1 ⟨_, (mem_cells _).mpr h⟩).2
    rw [Fin.lt_def] at h1
    omega

/-- **The branching rule**: removing the largest entry of a standard Young tableau leaves a
standard Young tableau of `μ` minus a corner. -/
theorem numSYT_eq_sum (hpos : 0 < μ.card) :
    numSYT μ = ∑ c ∈ corners μ, numSYT (del μ c) := by
  classical
  have key : ∀ T : SYT μ, ∃ x : μ.cells, (T.1 x : ℕ) = μ.card - 1 := fun T => by
    obtain ⟨x, hx⟩ := T.2.1.2 ⟨μ.card - 1, by omega⟩
    exact ⟨x, by rw [hx]⟩
  choose f hf using key
  have hfu : ∀ T x, f T = x ↔ (T.1 x : ℕ) = μ.card - 1 := fun T x =>
    ⟨fun h => h ▸ hf T, fun h => T.2.1.1 (Fin.ext ((hf T).trans h.symm))⟩
  rw [numSYT, ← card_univ, card_eq_sum_card_fiberwise (f := f) (t := univ) fun _ _ => mem_univ _,
    corners, sum_filter, ← sum_coe_sort μ.cells]
  refine sum_congr rfl fun x _ => ?_
  rw [filter_congr fun T _ => hfu T x]
  split_ifs with hc
  · have hcard := card_eraseCorner hc
    rw [del_of_corner hc, numSYT, ← Fintype.card_congr (fiberEquiv hc), Fintype.card_subtype]
    congr 1
    refine filter_congr fun T _ => ?_
    change (T.1 x : ℕ) = μ.card - 1 ↔ (T.1 x : ℕ) = (eraseCorner μ x.1 hc).card
    omega
  · rw [card_eq_zero, filter_eq_empty_iff]
    intro T _ h
    exact hc (isCorner_of_last T x (by rw [h]; omega))

theorem numSYT_zero (h : μ.card = 0) : numSYT μ = 1 := by
  have hcells : μ.cells = ∅ := card_eq_zero.mp h
  have hE : IsEmpty μ.cells := ⟨fun x => eq_empty_iff_forall_notMem.mp hcells x.1 x.2⟩
  have hF : IsEmpty (Fin μ.card) := by rw [h]; infer_instance
  rw [numSYT, Fintype.card_eq_one_iff]
  refine ⟨⟨isEmptyElim, ⟨fun x => isEmptyElim x, fun y => isEmptyElim y⟩,
    fun x => isEmptyElim x, fun x => isEmptyElim x⟩, fun T => ?_⟩
  exact Subtype.ext (funext fun x => isEmptyElim x)

/-- **The hook length formula** (Frame–Robinson–Thrall 1954): the number of standard Young
tableaux of shape `μ`, times the product of the hook lengths of its cells, is `|μ|!`. -/
theorem hook_length_formula (μ : YoungDiagram) :
    numSYT μ * ∏ x ∈ μ.cells, hook μ x = μ.card.factorial := by
  suffices h : ∀ n (μ : YoungDiagram), μ.card = n →
      (numSYT μ : ℚ) * ∏ x ∈ μ.cells, (hook μ x : ℚ) = n.factorial by
    exact_mod_cast h _ μ rfl
  intro n
  induction n with
  | zero =>
    intro μ hμ
    have : μ.cells = ∅ := card_eq_zero.mp hμ
    simp [numSYT_zero hμ, this]
  | succ m ih =>
    intro μ hμ
    rw [numSYT_eq_sum (by omega), Nat.cast_sum, sum_mul]
    calc ∑ c ∈ corners μ, (numSYT (del μ c) : ℚ) * ∏ x ∈ μ.cells, (hook μ x : ℚ)
        = ∑ c ∈ corners μ, G μ c * (m.factorial : ℚ) := by
          refine sum_congr rfl fun c hc => ?_
          have hc' := mem_corners.mp hc
          rw [prod_hook_eraseCorner hc', del_of_corner hc',
            ← ih (eraseCorner μ c hc') (by have := card_eraseCorner hc'; omega)]
          ring
      _ = ((m + 1).factorial : ℕ) := by
          rw [← sum_mul, sum_G, hμ, Nat.factorial_succ]
          push_cast
          ring

/-! ### Example and control -/

theorem rowLen_eq {i k : ℕ} (h1 : (i, k - 1) ∈ μ ∨ k = 0) (h2 : (i, k) ∉ μ) : μ.rowLen i = k := by
  have := mt mem_iff_lt_rowLen.mpr h2
  rcases h1 with h1 | h1
  · have := mem_iff_lt_rowLen.mp h1; omega
  · omega

theorem colLen_eq {j k : ℕ} (h1 : (k - 1, j) ∈ μ ∨ k = 0) (h2 : (k, j) ∉ μ) : μ.colLen j = k := by
  have := mt mem_iff_lt_colLen.mpr h2
  rcases h1 with h1 | h1
  · have := mem_iff_lt_colLen.mp h1; omega
  · omega

/-- The shape `(3, 2)`. -/
def threeTwo : YoungDiagram := ofRowLens [3, 2] (by decide)

/-- Example: the shape `(3, 2)` has hooks `4, 3, 1, 2, 1`, so `120 / 24 = 5` standard Young
tableaux (the Catalan number `C₃`). -/
theorem three_two_example : numSYT threeTwo = 5 := by
  have hcells : threeTwo.cells = {(0, 0), (0, 1), (0, 2), (1, 0), (1, 1)} := by decide
  have r0 : threeTwo.rowLen 0 = 3 := rowLen_eq (by decide) (by decide)
  have r1 : threeTwo.rowLen 1 = 2 := rowLen_eq (by decide) (by decide)
  have c0 : threeTwo.colLen 0 = 2 := colLen_eq (by decide) (by decide)
  have c1 : threeTwo.colLen 1 = 2 := colLen_eq (by decide) (by decide)
  have c2 : threeTwo.colLen 2 = 1 := colLen_eq (by decide) (by decide)
  have hcard : threeTwo.card = 5 := by decide
  have h := hook_length_formula threeTwo
  rw [hcells, hcard] at h
  simp [hook, r0, r1, c0, c1, c2, Nat.factorial] at h
  omega

/-- Control: `5 < 5!`, so the row and column conditions cut down the `5!` bijections. -/
theorem three_two_control : numSYT threeTwo < threeTwo.card.factorial := by
  have hcard : threeTwo.card = 5 := by decide
  rw [three_two_example, hcard]
  decide

end GraphClassics.HookLength
