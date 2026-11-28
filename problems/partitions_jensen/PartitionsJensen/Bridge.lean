import XiJensenLarge

/-!
# Bridges between GORZ's `HasGORZExpansion` and the `roots.card = natDegree` wording

* `PartitionsJensen.isHyperbolic_iff_card_roots`: for a nonzero real polynomial, all complex zeros
  real (`JensenPolya.IsHyperbolic`) iff `p.roots.card = p.natDegree` (the wording of the
  atlas-lean targets).
* `PartitionsJensen.sum_eq_jensenPoly`: the polynomial written out in the atlas-lean statements is
  `jensenPoly a d n`, by definition.
* `PartitionsJensen.hasGORZExpansion_of_le_one`: in degree `d ≤ 1` every sequence has the
  expansion (15).
* `PartitionsJensen.hasGORZExpansion_shift`: the expansion survives a shift `n ↦ n + N`.
* `PartitionsJensen.eventually_card_roots_of_hasGORZ`: the expansion and eventual positivity give
  `roots.card = natDegree` for all large `n`.
-/

open Polynomial Finset Filter Topology Asymptotics JensenPolya XiJensenLarge

namespace PartitionsJensen

/-- A nonzero real polynomial is hyperbolic iff it has as many real roots (with multiplicity) as
its degree. -/
theorem isHyperbolic_iff_card_roots {p : ℝ[X]} (hp : p ≠ 0) :
    IsHyperbolic p ↔ p.roots.card = p.natDegree := by
  rw [← splits_iff_card_roots]
  constructor
  · intro h
    refine Splits.of_splits_map (algebraMap ℝ ℂ) (IsAlgClosed.splits _) fun a ha => ?_
    have hz : aeval a p = 0 := by
      rw [mem_roots (map_ne_zero hp), IsRoot.def, eval_map_algebraMap] at ha
      exact ha
    refine ⟨a.re, ?_⟩
    apply Complex.ext <;> simp [h a hz]
  · intro hs z hz
    have hx : (p.map (algebraMap ℝ ℂ)).IsRoot z := by
      rw [IsRoot.def, eval_map_algebraMap]; exact hz
    obtain ⟨x, rfl⟩ := hs.mem_range_of_isRoot hp hx
    simp

/-- The polynomial written out in the atlas-lean statements is `jensenPoly`. -/
theorem sum_eq_jensenPoly (a : ℕ → ℝ) (d n : ℕ) :
    (∑ j ∈ range (d + 1), C ((d.choose j : ℝ) * a (n + j)) * X ^ j) = jensenPoly a d n := rfl

theorem jensenPoly_ne_zero {a : ℕ → ℝ} {d n : ℕ} (h : a (n + d) ≠ 0) : jensenPoly a d n ≠ 0 := by
  intro h0
  have := coeff_jensenPoly a d n d
  rw [h0, coeff_zero, Nat.choose_self, Nat.cast_one, one_mul] at this
  exact h this.symm

/-- In degree `d ≤ 1` the expansion (15) holds for every sequence (take `δ n = 1/(n+1)` and let
`A` absorb the one shift). -/
theorem hasGORZExpansion_of_le_one (α : ℕ → ℝ) {d : ℕ} (hd : d ≤ 1) : HasGORZExpansion α d := by
  refine ⟨fun n => Real.log (α (n + 1) / α n) + (1 / ((n : ℝ) + 1)) ^ 2,
    fun n => 1 / ((n : ℝ) + 1), fun _ _ => 0, tendsto_one_div_add_atTop_nhds_zero_nat,
    fun n => by positivity, fun i hi => by rw [mem_Icc] at hi; omega, fun j hj => ?_⟩
  have hI : Icc 3 d = ∅ := by ext i; simp only [mem_Icc, Finset.notMem_empty, iff_false]; omega
  refine (isLittleO_zero _ _).congr' (Eventually.of_forall fun n => ?_) EventuallyEq.rfl
  rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
  · simp [hI]
  · simp only [hI, sum_empty, add_zero, Nat.cast_one, mul_one, one_pow]
    ring

/-- The expansion (15) survives the shift `n ↦ n + N`. -/
theorem hasGORZExpansion_shift {α : ℕ → ℝ} {d : ℕ} (h : HasGORZExpansion α d) (N : ℕ) :
    HasGORZExpansion (fun n => α (n + N)) d := by
  obtain ⟨A, δ, g, hδ, hδ0, hg, hexp⟩ := h
  have hN : Tendsto (fun n : ℕ => n + N) atTop atTop := tendsto_add_atTop_nat N
  refine ⟨fun n => A (n + N), fun n => δ (n + N), fun i n => g i (n + N), hδ.comp hN,
    fun n => hδ0 _, fun i hi => (hg i hi).comp_tendsto hN, fun j hj => ?_⟩
  refine ((hexp j hj).comp_tendsto hN).congr' (Eventually.of_forall fun n => ?_)
    EventuallyEq.rfl
  simp only [Function.comp_apply, add_right_comm]

/-- **GORZ in the atlas-lean wording.** If `α` is eventually positive and has the expansion (15)
in degree `d`, then for all large `n` the Jensen polynomial has `d` real roots with multiplicity
(`roots.card = natDegree`). -/
theorem eventually_card_roots_of_hasGORZ {α : ℕ → ℝ} {d : ℕ} (hα : ∀ᶠ n in atTop, 0 < α n)
    (h : HasGORZExpansion α d) :
    ∀ᶠ n in atTop, (jensenPoly α d n).roots.card = (jensenPoly α d n).natDegree := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 hα
  have hpos : ∀ n, 0 < α (n + N) := fun n => hN _ (by omega)
  have hshift := (hasGORZExpansion_shift h N).eventually_isHyperbolic hpos
  obtain ⟨M, hM⟩ := eventually_atTop.1 hshift
  refine eventually_atTop.2 ⟨M + N, fun m hm => ?_⟩
  have hm' := hM (m - N) (by omega)
  have heq : jensenPoly (fun n => α (n + N)) d (m - N) = jensenPoly α d m := by
    simp only [jensenPoly]
    refine sum_congr rfl fun j _ => ?_
    rw [show m - N + j + N = m + j by omega]
  rw [heq] at hm'
  exact (isHyperbolic_iff_card_roots (jensenPoly_ne_zero (hN _ (by omega)).ne')).1 hm'

end PartitionsJensen
