import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Pi
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Data.Fin.VecNotation

/-!
# The Shapley–Folkman lemma

**Shapley–Folkman (Starr 1969)**: let `S_1, …, S_n` be finite sets in `ℚ^d` and let
`x = ∑_i x_i` with each `x_i` a convex combination of points of `S_i`. Then `x = ∑_i y_i` with each
`y_i` a convex combination of points of `S_i` and **at most `d` of the `y_i` not in `S_i`** (every
other `y_i` is a single point of `S_i`).

* `GraphClassics.ShapleyFolkman.shapleyFolkman`: the lemma, with the convex combinations given by
  weights `λ_{i,s} ≥ 0`, `s ∈ S_i`, `∑_s λ_{i,s} = 1`; the `i` whose weights have two or more
  positive entries number at most `d`.
* `GraphClassics.ShapleyFolkman.exists_vertex`: conic Carathéodory in coordinates: nonnegative
  weights satisfying `r` linear equations can be replaced by ones with at most `r` positive entries.

## Proof

Take the weights `λ_{i,s}` as unknowns subject to the `d + n` equations
`∑_{i,s} λ_{i,s} s = x` and `∑_s λ_{i,s} = 1` (one per `i`). While more than `d + n` weights are
positive, a kernel vector on the positive weights (`LinearMap.ker_ne_bot_of_finrank_lt`) with a
negative entry gives a direction keeping the equations; move along it until a weight reaches `0`.
At the end at most `d + n` weights are positive, each `i` has at least one, so at most `d` of the
`i` have two or more.
-/

open Finset

namespace GraphClassics.ShapleyFolkman

set_option linter.unusedSectionVars false

section Vertex

variable {ι R : Type*} [DecidableEq ι] [Fintype R]

/-- The positive weights on `A`. -/
def pos (A : Finset ι) (μ : ι → ℚ) : Finset ι := A.filter fun q => 0 < μ q

lemma pos_subset (A : Finset ι) (μ : ι → ℚ) : pos A μ ⊆ A := filter_subset _ _

/-- Extension by zero. -/
def ext (F : Finset ι) : (F → ℚ) →ₗ[ℚ] (ι → ℚ) :=
  LinearMap.pi fun u => if h : u ∈ F then LinearMap.proj (⟨u, h⟩ : F) else 0

lemma ext_apply_mem {F : Finset ι} (z : F → ℚ) {u : ι} (h : u ∈ F) : ext F z u = z ⟨u, h⟩ := by
  simp [ext, h]

lemma ext_apply_not_mem {F : Finset ι} (z : F → ℚ) {u : ι} (h : u ∉ F) : ext F z u = 0 := by
  simp [ext, h]

/-- A nonzero direction on `F` killing fewer than `|F|` linear forms. -/
lemma exists_direction (a : R → ι → ℚ) (F : Finset ι) (hF : Fintype.card R < #F) :
    ∃ w : ι → ℚ, w ≠ 0 ∧ (∀ q ∉ F, w q = 0) ∧ ∀ r, ∑ q ∈ F, a r q * w q = 0 := by
  let L : (F → ℚ) →ₗ[ℚ] (R → ℚ) :=
    (LinearMap.pi fun r => ∑ q ∈ F, a r q • (LinearMap.proj q : (ι → ℚ) →ₗ[ℚ] ℚ)) ∘ₗ ext F
  have hker := LinearMap.ker_ne_bot_of_finrank_lt (f := L) (by
    rw [Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card, Fintype.card_coe]
    exact hF)
  obtain ⟨z, hz, hz0⟩ := (Submodule.ne_bot_iff _).1 hker
  refine ⟨ext F z, fun h => hz0 ?_, fun v hv => ext_apply_not_mem z hv, fun r => ?_⟩
  · ext ⟨u, hu⟩
    have := congrFun h u
    rwa [ext_apply_mem z hu] at this
  · have := congrFun (LinearMap.mem_ker.1 hz) r
    simpa [L] using this

/-- **The moving step**: with more positive weights than equations, move along a kernel direction
with a negative entry until a positive weight reaches `0`. -/
lemma exists_move (a : R → ι → ℚ) (A : Finset ι) (μ : ι → ℚ) (hμ : ∀ q ∈ A, 0 ≤ μ q)
    (hF : Fintype.card R < #(pos A μ)) :
    ∃ μ' : ι → ℚ, (∀ q ∈ A, 0 ≤ μ' q) ∧
      (∀ r, ∑ q ∈ A, a r q * μ' q = ∑ q ∈ A, a r q * μ q) ∧ #(pos A μ') < #(pos A μ) := by
  set F := pos A μ
  obtain ⟨w₀, hw0, hwF₀, hwr₀⟩ := exists_direction a F hF
  -- a direction with a negative entry
  obtain ⟨w, hwF, hwr, q₁, hq₁⟩ : ∃ w : ι → ℚ, (∀ q ∉ F, w q = 0) ∧
      (∀ r, ∑ q ∈ F, a r q * w q = 0) ∧ ∃ q₁, w q₁ < 0 := by
    obtain ⟨q₁, hq₁⟩ : ∃ q, w₀ q ≠ 0 := by
      by_contra h; push Not at h; exact hw0 (funext h)
    rcases lt_or_gt_of_ne hq₁ with h | h
    · exact ⟨w₀, hwF₀, hwr₀, q₁, h⟩
    · refine ⟨-w₀, fun q hq => by simp [hwF₀ q hq], fun r => ?_, q₁, by simp [h]⟩
      simp only [Pi.neg_apply, mul_neg, sum_neg_distrib, hwr₀ r, neg_zero]
  set T := F.filter fun q => w q < 0
  have hq₁F : q₁ ∈ F := by
    by_contra h; rw [hwF q₁ h] at hq₁; exact lt_irrefl _ hq₁
  have hT : T.Nonempty := ⟨q₁, mem_filter.2 ⟨hq₁F, hq₁⟩⟩
  have hTF : ∀ q ∈ T, q ∈ F := fun q hq => (mem_filter.1 hq).1
  have hpos : ∀ q ∈ T, 0 < μ q := fun q hq => (mem_filter.1 (hTF q hq)).2
  let lam : ι → ℚ := fun q => μ q / -w q
  have hlam_pos : ∀ q ∈ T, 0 < lam q := fun q hq =>
    div_pos (hpos q hq) (neg_pos.2 (mem_filter.1 hq).2)
  have hlam_mul : ∀ q ∈ T, lam q * w q = -μ q := by
    intro q hq
    have := (mem_filter.1 hq).2
    simp only [lam]
    field_simp
    rw [mul_div_assoc, div_self (ne_of_lt this), mul_one]
  obtain ⟨q0, hq0, hmin⟩ := exists_min_image T lam hT
  set c := lam q0
  have hc := hlam_pos q0 hq0
  have hsumw : ∀ r, ∑ q ∈ A, a r q * w q = 0 := by
    intro r
    rw [← sum_subset (pos_subset A μ) fun q _ hq => by rw [hwF q hq, mul_zero]]
    exact hwr r
  refine ⟨μ + c • w, fun q hqA => ?_, fun r => ?_, ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hq : q ∈ T
    · have hle := hmin q hq
      have hm := hlam_mul q hq
      have hw : w q < 0 := (mem_filter.1 hq).2
      have : lam q * w q ≤ c * w q := mul_le_mul_of_nonpos_right hle hw.le
      linarith
    · have hw : 0 ≤ w q := by
        by_cases hqF : q ∈ F
        · simpa [T, hqF] using hq
        · rw [hwF q hqF]
      have := hμ q hqA
      nlinarith
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, sum_add_distrib]
    rw [show ∑ q ∈ A, a r q * (c * w q) = c * ∑ q ∈ A, a r q * w q by
      rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring, hsumw r, mul_zero, add_zero]
  · have hsub : pos A (μ + c • w) ⊆ F.erase q0 := by
      intro q hq
      obtain ⟨hqA, hq1⟩ := mem_filter.1 hq
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hq1
      rw [mem_erase]
      refine ⟨fun h => ?_, ?_⟩
      · subst h
        have := hlam_mul q hq0
        linarith
      · by_contra hqF
        rw [hwF q hqF, mul_zero, add_zero] at hq1
        exact hqF (mem_filter.2 ⟨hqA, hq1⟩)
    exact lt_of_le_of_lt (card_le_card hsub) (card_erase_lt_of_mem (hTF q0 hq0))

/-- **Conic Carathéodory in coordinates**: nonnegative weights satisfying linear equations indexed
by `R` can be replaced by nonnegative weights satisfying the same equations with at most `|R|`
positive entries. -/
theorem exists_vertex (a : R → ι → ℚ) (A : Finset ι) :
    ∀ μ : ι → ℚ, (∀ q ∈ A, 0 ≤ μ q) → ∃ μ' : ι → ℚ, (∀ q ∈ A, 0 ≤ μ' q) ∧
      (∀ r, ∑ q ∈ A, a r q * μ' q = ∑ q ∈ A, a r q * μ q) ∧ #(pos A μ') ≤ Fintype.card R := by
  intro μ
  induction hm : #(pos A μ) using Nat.strong_induction_on generalizing μ with
  | _ m ih =>
  intro hμ
  by_cases hF : Fintype.card R < #(pos A μ)
  · obtain ⟨μ₁, hμ₁, hs₁, hlt⟩ := exists_move a A μ hμ hF
    obtain ⟨μ₂, hμ₂, hs₂, hle⟩ := ih _ (hm ▸ hlt) μ₁ rfl hμ₁
    exact ⟨μ₂, hμ₂, fun r => (hs₂ r).trans (hs₁ r), hle⟩
  · exact ⟨μ, hμ, fun _ => rfl, not_lt.1 hF⟩

end Vertex

variable {n d : ℕ}

/-- The index set of the weights: pairs `(i, s)` with `s ∈ S_i`. -/
abbrev Idx (d : ℕ) (n : ℕ) := Σ _ : Fin n, Fin d → ℚ

/-- The equations: one per coordinate of the sum, one per summand for the total weight. -/
def coef : Fin d ⊕ Fin n → Idx d n → ℚ
  | Sum.inl j, q => q.2 j
  | Sum.inr i, q => if q.1 = i then 1 else 0

/-- The indices `i` whose weights have at least two positive entries. -/
def bad (S : Fin n → Finset (Fin d → ℚ)) (μ : Idx d n → ℚ) : Finset (Fin n) :=
  univ.filter fun i => 2 ≤ #((S i).filter fun s => 0 < μ ⟨i, s⟩)

/-- **The Shapley–Folkman lemma**: if `x = ∑_i ∑_{s ∈ S_i} λ_{i,s} s` with `λ ≥ 0` and
`∑_s λ_{i,s} = 1` for each `i`, then the same holds for some weights `μ` with at most `d` indices
`i` having two or more positive weights. -/
theorem shapleyFolkman (S : Fin n → Finset (Fin d → ℚ)) (lam : Idx d n → ℚ)
    (h0 : ∀ q ∈ univ.sigma S, 0 ≤ lam q) (h1 : ∀ i, ∑ s ∈ S i, lam ⟨i, s⟩ = 1) :
    ∃ μ : Idx d n → ℚ, (∀ q ∈ univ.sigma S, 0 ≤ μ q) ∧ (∀ i, ∑ s ∈ S i, μ ⟨i, s⟩ = 1) ∧
      ∑ q ∈ univ.sigma S, μ q • q.2 = ∑ q ∈ univ.sigma S, lam q • q.2 ∧ #(bad S μ) ≤ d := by
  obtain ⟨μ, hμ0, hμs, hμp⟩ := exists_vertex coef (univ.sigma S) lam h0
  have hcardR : Fintype.card (Fin d ⊕ Fin n) = d + n := by simp
  rw [hcardR] at hμp
  -- the per-summand equations
  have hsum_i : ∀ g : Idx d n → ℚ, ∀ i, ∑ q ∈ univ.sigma S, coef (Sum.inr i) q * g q =
      ∑ s ∈ S i, g ⟨i, s⟩ := by
    intro g i
    rw [sum_sigma, sum_eq_single i]
    · simp [coef]
    · intro b _ hb; simp [coef, hb]
    · simp
  have hμ1 : ∀ i, ∑ s ∈ S i, μ ⟨i, s⟩ = 1 := by
    intro i; rw [← hsum_i, hμs, hsum_i, h1]
  refine ⟨μ, hμ0, hμ1, ?_, ?_⟩
  · ext j
    have := hμs (Sum.inl j)
    simp only [coef] at this
    rw [Finset.sum_apply, Finset.sum_apply]
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [show ∑ q ∈ univ.sigma S, μ q * q.2 j = ∑ q ∈ univ.sigma S, q.2 j * μ q from
      sum_congr rfl fun _ _ => mul_comm _ _, this]
    exact sum_congr rfl fun _ _ => mul_comm _ _
  · -- counting positive weights
    have hP : pos (univ.sigma S) μ = univ.sigma fun i => (S i).filter fun s => 0 < μ ⟨i, s⟩ := by
      ext ⟨i, s⟩
      simp [pos, mem_sigma]
    have hcount := hμp
    rw [hP, card_sigma] at hcount
    have hone : ∀ i, 1 + (if i ∈ bad S μ then 1 else 0) ≤ #((S i).filter fun s => 0 < μ ⟨i, s⟩) := by
      intro i
      have hne : ((S i).filter fun s => 0 < μ ⟨i, s⟩).Nonempty := by
        by_contra h
        rw [not_nonempty_iff_eq_empty, filter_eq_empty_iff] at h
        have : ∑ s ∈ S i, μ ⟨i, s⟩ = 0 := sum_eq_zero fun s hs =>
          le_antisymm (not_lt.1 (h hs)) (hμ0 ⟨i, s⟩ (mem_sigma.2 ⟨mem_univ _, hs⟩))
        rw [hμ1 i] at this; exact one_ne_zero this
      split_ifs with hb
      · exact (mem_filter.1 hb).2
      · exact hne.card_pos
    have := sum_le_sum fun i (_ : i ∈ univ) => hone i
    rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one,
      sum_boole, filter_mem_eq_inter, univ_inter] at this
    simp only [Nat.cast_id] at this
    omega

/-- Non-vacuity: two copies of `{0, 2}` on the line (`d = 1`) with weights `1/2, 1/2` each give
`x = 2`; the lemma moves to weights with at most one split summand (e.g. `0 + 2`). -/
theorem line_example :
    ∃ μ : Idx 1 2 → ℚ, (∀ q ∈ univ.sigma (fun _ : Fin 2 => ({![0], ![2]} : Finset (Fin 1 → ℚ))),
      0 ≤ μ q) ∧ (∀ i, ∑ s ∈ ({![0], ![2]} : Finset (Fin 1 → ℚ)), μ ⟨i, s⟩ = 1) ∧
      ∑ q ∈ univ.sigma (fun _ : Fin 2 => ({![0], ![2]} : Finset (Fin 1 → ℚ))), μ q • q.2 = ![2] ∧
      #(bad (fun _ : Fin 2 => ({![0], ![2]} : Finset (Fin 1 → ℚ))) μ) ≤ 1 := by
  have hne : (![0] : Fin 1 → ℚ) ≠ ![2] := by
    intro h; have := congrFun h 0; norm_num at this
  obtain ⟨μ, h0, h1, hs, hb⟩ := shapleyFolkman (fun _ : Fin 2 => ({![0], ![2]} : Finset (Fin 1 → ℚ)))
    (fun _ => 1 / 2) (fun _ _ => by norm_num) (fun i => by rw [sum_pair hne]; norm_num)
  refine ⟨μ, h0, h1, ?_, hb⟩
  rw [hs, sum_sigma]
  ext j
  fin_cases j
  simp [sum_pair hne]

/-- Control: the bound `d` is attained. On the line (`d = 1`) with one summand `S_1 = {0, 2}` and
`x = 1`, every admissible weighting splits the summand (`1 ∉ {0, 2}`), so one index is bad. -/
theorem sharp_control (μ : Idx 1 1 → ℚ)
    (h1 : ∀ i, ∑ s ∈ ({![0], ![2]} : Finset (Fin 1 → ℚ)), μ ⟨i, s⟩ = 1)
    (hx : ∑ q ∈ univ.sigma (fun _ : Fin 1 => ({![0], ![2]} : Finset (Fin 1 → ℚ))), μ q • q.2 = ![1]) :
    #(bad (fun _ : Fin 1 => ({![0], ![2]} : Finset (Fin 1 → ℚ))) μ) = 1 := by
  have hne : (![0] : Fin 1 → ℚ) ≠ ![2] := by
    intro h; have := congrFun h 0; norm_num at this
  have ha := h1 0
  rw [sum_pair hne] at ha
  have hb := congrFun hx 0
  rw [sum_sigma, Finset.sum_apply] at hb
  simp only [Fin.sum_univ_one, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hb
  rw [sum_pair hne] at hb
  simp at hb
  have hμ2 : μ ⟨0, ![2]⟩ = 1 / 2 := by linarith
  have hμ0 : μ ⟨0, ![0]⟩ = 1 / 2 := by linarith
  have hbad : bad (fun _ : Fin 1 => ({![0], ![2]} : Finset (Fin 1 → ℚ))) μ = univ := by
    ext i
    fin_cases i
    simp only [bad, mem_filter, mem_univ, true_and]
    rw [filter_true_of_mem fun s hs => by
      rcases mem_insert.1 hs with rfl | hs
      · simp [hμ0]
      · rw [mem_singleton.1 hs]; simp [hμ2]]
    simp [card_pair hne]
  rw [hbad, card_univ, Fintype.card_fin]

end GraphClassics.ShapleyFolkman
