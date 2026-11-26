import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Pi

/-!
# Seymour's theorem on minimally non-2-colourable hypergraphs

**Seymour (1974)**: a hypergraph that is not 2-colourable, but becomes 2-colourable when any one
edge is removed, has at least as many edges as (non-isolated) vertices.

A hypergraph is a finite set `E` of edges, each a `Finset V`; it is 2-colourable (`TwoColorable`,
"property B") when some `f : V → Bool` takes both values on every edge.

* `GraphClassics.Seymour.eq_zero_of_sum_eq_zero`: the key lemma. For such an `E`, a rational vector
  `x` supported on covered vertices with `∑_{v ∈ e} x v = 0` on every edge is zero.
* `GraphClassics.Seymour.card_le`: the theorem, `|⋃ E| ≤ |E|`.
* `GraphClassics.Seymour.fano_example`: the Fano plane is minimally non-2-colourable with 7 edges on
  7 points, so the bound is attained.
* `GraphClassics.Seymour.singleton_control`: without minimality the bound fails: the edges `{0}`
  and `{0, 1, 2, 3}` are not 2-colourable, yet 2 edges cover 4 points.

## Proof

The linear-algebra proof. If `|⋃ E| > |E|` the incidence vectors of the covered vertices in
`ℚ^E` are dependent, giving `x ≠ 0` with zero sum on every edge. The edges on which `x` vanishes
miss some edge, so by minimality they have a 2-colouring `g`. Colour `v` true if `x v > 0`, false
if `x v < 0`, and `g v` otherwise. An edge where `x` vanishes is split by `g`; any other edge, having
zero sum, contains both a positive and a negative entry. So `E` is 2-colourable, a contradiction.
-/

open Finset

namespace GraphClassics.Seymour

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `E` is 2-colourable: some `f : V → Bool` takes both values on every edge. -/
def TwoColorable (E : Finset (Finset V)) : Prop :=
  ∃ f : V → Bool, ∀ e ∈ E, ∃ u ∈ e, ∃ v ∈ e, f u ≠ f v

omit [Fintype V] [DecidableEq V] in
theorem TwoColorable.mono {E F : Finset (Finset V)} (h : E ⊆ F) (hF : TwoColorable F) :
    TwoColorable E :=
  let ⟨f, hf⟩ := hF
  ⟨f, fun e he => hf e (h he)⟩

/-- Minimally non-2-colourable: not 2-colourable, but 2-colourable after removing any edge. -/
def MinimalNonTwoColorable (E : Finset (Finset V)) : Prop :=
  ¬ TwoColorable E ∧ ∀ e ∈ E, TwoColorable (E.erase e)

/-- **Key lemma.** For a minimally non-2-colourable `E`, a rational vector supported on covered
vertices summing to zero on every edge vanishes. -/
theorem eq_zero_of_sum_eq_zero {E : Finset (Finset V)} (hE : MinimalNonTwoColorable E)
    (x : V → ℚ) (hx : ∀ e ∈ E, ∑ v ∈ e, x v = 0) (hsupp : ∀ v, x v ≠ 0 → ∃ e ∈ E, v ∈ e) :
    x = 0 := by
  classical
  by_contra hne
  obtain ⟨w, hw⟩ : ∃ w, x w ≠ 0 := by
    by_contra h
    push Not at h
    exact hne (funext h)
  obtain ⟨e₀, he₀, hwe₀⟩ := hsupp w hw
  set E' := E.filter fun e => ∀ v ∈ e, x v = 0
  have hsub : E' ⊆ E.erase e₀ := by
    intro e he
    obtain ⟨heE, hz⟩ := mem_filter.mp he
    refine mem_erase.mpr ⟨fun h => ?_, heE⟩
    subst h
    exact hw (hz w hwe₀)
  obtain ⟨g, hg⟩ := (hE.2 e₀ he₀).mono hsub
  refine hE.1 ⟨fun v => if 0 < x v then true else if x v < 0 then false else g v, fun e he => ?_⟩
  by_cases hz : ∀ v ∈ e, x v = 0
  · obtain ⟨u, hu, v, hv, huv⟩ := hg e (mem_filter.mpr ⟨he, hz⟩)
    refine ⟨u, hu, v, hv, ?_⟩
    simp only [hz u hu, hz v hv, lt_irrefl, ↓reduceIte]
    exact huv
  · push Not at hz
    obtain ⟨v, hv, hxv⟩ := hz
    have hpos : ∃ u ∈ e, 0 < x u := by
      by_contra h
      push Not at h
      have := (sum_eq_zero_iff_of_nonpos h).mp (hx e he) v hv
      exact hxv this
    have hneg : ∃ u ∈ e, x u < 0 := by
      by_contra h
      push Not at h
      have := (sum_eq_zero_iff_of_nonneg h).mp (hx e he) v hv
      exact hxv this
    obtain ⟨u, hu, hu'⟩ := hpos
    obtain ⟨u', hu2, hu2'⟩ := hneg
    refine ⟨u, hu, u', hu2, ?_⟩
    simp [hu', hu2', not_lt.mpr hu2'.le]

/-- **Seymour's theorem.** A minimally non-2-colourable hypergraph has at least as many edges as
covered vertices. -/
theorem card_le {E : Finset (Finset V)} (hE : MinimalNonTwoColorable E) :
    #(E.biUnion id) ≤ #E := by
  classical
  set W := E.biUnion id
  let c : W → (E → ℚ) := fun v e => if (v : V) ∈ (e : Finset V) then 1 else 0
  have hli : LinearIndependent ℚ c := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    let x : V → ℚ := fun v => if h : v ∈ W then g ⟨v, h⟩ else 0
    have hx : ∀ e ∈ E, ∑ v ∈ e, x v = 0 := by
      intro e he
      have h1 := congrFun hg ⟨e, he⟩
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, c, mul_ite,
        mul_one, mul_zero] at h1
      have heW : e ⊆ W := fun v hv => mem_biUnion.mpr ⟨e, he, hv⟩
      calc ∑ v ∈ e, x v = ∑ v ∈ W, if v ∈ e then x v else 0 := by
            rw [sum_ite_mem, inter_eq_right.mpr heW]
        _ = ∑ i : W, if (i : V) ∈ e then x i else 0 := (sum_coe_sort W _).symm
        _ = ∑ i : W, if (i : V) ∈ (e : Finset V) then g i else 0 :=
            sum_congr rfl fun i _ => by simp [x, i.2]
        _ = 0 := h1
    have hsupp : ∀ v, x v ≠ 0 → ∃ e ∈ E, v ∈ e := by
      intro v hv
      by_cases h : v ∈ W
      · simpa using mem_biUnion.mp h
      · exact absurd (by simp [x, h]) hv
    have h0 := eq_zero_of_sum_eq_zero hE x hx hsupp
    intro i
    have := congrFun h0 i
    simpa [x, i.2] using this
  have := hli.fintype_card_le_finrank
  rwa [Fintype.card_coe, Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at this

/-- The lines of the Fano plane on `Fin 7`. -/
def fano : Finset (Finset (Fin 7)) :=
  {{0, 1, 2}, {0, 3, 4}, {0, 5, 6}, {1, 3, 5}, {1, 4, 6}, {2, 3, 6}, {2, 4, 5}}

instance : DecidablePred (TwoColorable (V := Fin 7)) := fun E => by
  unfold TwoColorable; infer_instance

/-- Example: the Fano plane is minimally non-2-colourable, with 7 lines covering 7 points, so
Seymour's bound is attained. -/
theorem fano_example : MinimalNonTwoColorable fano ∧ #(fano.biUnion id) = 7 ∧ #fano = 7 := by
  refine ⟨⟨by decide +kernel, by decide +kernel⟩, by decide +kernel, by decide +kernel⟩

/-- Control: minimality is needed. The edges `{0}` and `{0, 1, 2, 3}` on `Fin 4` are not
2-colourable (`{0}` cannot take two colours), yet 2 edges cover 4 points. -/
theorem singleton_control :
    ¬ TwoColorable ({{0}, {0, 1, 2, 3}} : Finset (Finset (Fin 4))) ∧
      #(({{0}, {0, 1, 2, 3}} : Finset (Finset (Fin 4))).biUnion id) = 4 ∧
      #({{0}, {0, 1, 2, 3}} : Finset (Finset (Fin 4))) = 2 := by
  refine ⟨fun ⟨f, hf⟩ => ?_, by decide, by decide⟩
  obtain ⟨u, hu, v, hv, huv⟩ := hf {0} (by simp)
  rw [mem_singleton] at hu hv
  exact huv (by rw [hu, hv])

end GraphClassics.Seymour
