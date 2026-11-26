import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Ring

/-!
# Rosa's parity condition for graceful labellings

A graceful labelling of a graph with `m` edges gives its vertices distinct labels in `{0, …, m}`
so that the edges get distinct gaps `|f(u) − f(v)|`; the gaps are then exactly `1, …, m`. If every
vertex has even degree and `G` has a graceful labelling, then `m ≡ 0` or `3 (mod 4)`:
`GraphClassics.Graceful.rosa`. The definition and the statement for Eulerian graphs are as in the
Wikipedia article "Graceful labeling", read 2026-10-14, which credits A. Rosa (1967), "On certain
valuations of the vertices of a graph"; Rosa's paper was not checked. Here the graph need not be
connected, only have every degree even.

* `GraphClassics.Graceful.sum_endSum`: the weighted degree sum `Σ_{uv ∈ E} (h(u) + h(v)) =
  Σ_v d(v) h(v)`.
* `GraphClassics.Graceful.image_gap`: the gaps of a graceful labelling are exactly `1, …, m`.
* `GraphClassics.Graceful.control`: the path on 3 vertices (2 edges, degrees 1, 2, 1) is graceful,
  so the even-degree hypothesis is needed.

## Proof

The gaps are `1, …, m`, so they sum to `m(m + 1)/2`. Modulo 2, `|a − b| ≡ a + b`, so the sum is
`≡ Σ_{uv} (f(u) + f(v)) = Σ_v d(v) f(v) ≡ 0`. So `4 ∣ m(m + 1)`, i.e. `m ≡ 0, 3 (mod 4)`.
-/

set_option linter.unusedSectionVars false

namespace GraphClassics.Graceful

open Finset SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The gap `|f(u) − f(v)|` of the edge `uv`. -/
def gap (f : V → ℕ) : Sym2 V → ℕ :=
  Sym2.lift ⟨fun a b => f a - f b + (f b - f a), fun _ _ => Nat.add_comm _ _⟩

/-- The sum `h(u) + h(v)` over the ends of `uv`. -/
def endSum (h : V → ℕ) : Sym2 V → ℕ :=
  Sym2.lift ⟨fun a b => h a + h b, fun _ _ => Nat.add_comm _ _⟩

/-- `f` is a graceful labelling of `G`: distinct labels in `{0, …, m}` and distinct edge gaps. -/
def IsGraceful (f : V → ℕ) : Prop :=
  Function.Injective f ∧ (∀ v, f v ≤ #G.edgeFinset) ∧ Set.InjOn (gap f) G.edgeSet

/-- The weighted degree sum: `Σ_{uv ∈ E} (h(u) + h(v)) = Σ_v d(v) h(v)`. -/
lemma sum_endSum (h : V → ℕ) :
    ∑ e ∈ G.edgeFinset, endSum h e = ∑ v, G.degree v * h v := by
  have h1 : ∑ v, G.degree v * h v = ∑ d : G.Dart, h d.fst := by
    rw [← sum_fiberwise univ (fun d : G.Dart => d.fst) (fun d => h d.fst)]
    refine sum_congr rfl fun v _ => ?_
    rw [sum_congr rfl fun d hd => by rw [(mem_filter.mp hd).2], sum_const, smul_eq_mul,
      dart_fst_fiber_card_eq_degree]
  have h2 : ∑ d : G.Dart, h d.fst = ∑ e ∈ G.edgeFinset, endSum h e := by
    rw [← sum_fiberwise_of_maps_to (g := Dart.edge) (t := G.edgeFinset)
      (fun d _ => mem_edgeFinset.mpr d.edge_mem)]
    refine sum_congr rfl fun e he => ?_
    induction e using Sym2.ind with
    | h a b =>
    have hab : G.Adj a b := mem_edgeFinset.mp he
    obtain ⟨d, hd⟩ : ∃ d : G.Dart, d = ⟨(a, b), hab⟩ := ⟨_, rfl⟩
    have hfib : ({d' : G.Dart | d'.edge = s(a, b)} : Finset _) = {d, d.symm} := by
      rw [← d.edge_fiber, hd]; rfl
    rw [hfib, sum_pair d.symm_ne.symm, hd]
    rfl
  rw [h1, h2]

/-- The gaps of a graceful labelling are exactly `1, …, m`. -/
lemma image_gap {f : V → ℕ} (hf : IsGraceful G f) :
    G.edgeFinset.image (gap f) = Icc 1 #G.edgeFinset := by
  obtain ⟨hinj, hle, hgap⟩ := hf
  apply eq_of_subset_of_card_le
  · intro k hk
    obtain ⟨e, he, rfl⟩ := mem_image.mp hk
    induction e using Sym2.ind with
    | h a b =>
    have hab : G.Adj a b := mem_edgeFinset.mp he
    have hne : f a ≠ f b := fun h => hab.ne (hinj h)
    have ha := hle a
    have hb := hle b
    rw [mem_Icc]
    change 1 ≤ f a - f b + (f b - f a) ∧ f a - f b + (f b - f a) ≤ _
    omega
  · rw [Nat.card_Icc, Nat.add_sub_cancel, card_image_of_injOn]
    rwa [coe_edgeFinset]

/-- Gauss: `2 (1 + ⋯ + m) = m (m + 1)`. -/
lemma sum_Icc_mul_two (m : ℕ) : (∑ k ∈ Icc 1 m, k) * 2 = m * (m + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_Icc_succ_top (by omega), add_mul, ih]
    ring

/-- **Rosa's parity condition**: a graph with every degree even and a graceful labelling has
`m ≡ 0` or `3 (mod 4)` edges. -/
theorem rosa (heven : ∀ v, Even (G.degree v)) {f : V → ℕ} (hf : IsGraceful G f) :
    #G.edgeFinset % 4 = 0 ∨ #G.edgeFinset % 4 = 3 := by
  obtain ⟨m, hm⟩ : ∃ m, m = #G.edgeFinset := ⟨_, rfl⟩
  rw [← hm]
  have hsum : ∑ e ∈ G.edgeFinset, gap f e = ∑ k ∈ Icc 1 m, k := by
    rw [hm, ← image_gap G hf, sum_image]
    intro x hx y hy hxy
    exact hf.2.2 (mem_edgeFinset.mp hx) (mem_edgeFinset.mp hy) hxy
  have hpar : (∑ e ∈ G.edgeFinset, gap f e) % 2 = 0 := by
    have hg : (∑ e ∈ G.edgeFinset, gap f e) % 2 = (∑ e ∈ G.edgeFinset, endSum f e) % 2 := by
      rw [sum_nat_mod, sum_nat_mod (f := endSum f)]
      congr 1
      refine sum_congr rfl fun e _ => ?_
      induction e using Sym2.ind with
      | h a b =>
      change (f a - f b + (f b - f a)) % 2 = (f a + f b) % 2
      omega
    rw [hg, sum_endSum, sum_nat_mod]
    rw [sum_eq_zero fun v _ => by
      obtain ⟨r, hr⟩ := heven v
      rw [hr, ← two_mul, Nat.mul_assoc, Nat.mul_mod_right]]
    rfl
  obtain ⟨P, hP⟩ : ∃ P, P = m * (m + 1) := ⟨_, rfl⟩
  have h4 : P % 4 = 0 := by
    have := sum_Icc_mul_two m
    rw [← hP, ← hsum] at this
    omega
  have hmod : (m % 4) * ((m + 1) % 4) % 4 = 0 := by rw [← Nat.mul_mod, ← hP]; exact h4
  rcases (by omega : m % 4 = 0 ∨ m % 4 = 1 ∨ m % 4 = 2 ∨ m % 4 = 3) with h | h | h | h
  · exact Or.inl h
  · rw [h, (by omega : (m + 1) % 4 = 2)] at hmod; exact absurd hmod (by decide)
  · rw [h, (by omega : (m + 1) % 4 = 3)] at hmod; exact absurd hmod (by decide)
  · exact Or.inr h

/-- The path on 3 vertices, `0 - 1 - 2`. -/
def path3 : SimpleGraph (Fin 3) where
  Adj i j := i.val + 1 = j.val ∨ j.val + 1 = i.val
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => by omega⟩

instance : DecidableRel path3.Adj := fun i j => by unfold path3; infer_instance

/-- Control: the path `0 - 1 - 2` has 2 edges, `2 ≢ 0, 3 (mod 4)`, a vertex of odd degree, and
the graceful labelling `i ↦ 2i mod 3`, i.e. `0, 2, 1`; so the even-degree hypothesis of `rosa` is
needed. -/
theorem control :
    #path3.edgeFinset = 2 ∧ ¬ Even (path3.degree 0) ∧
      IsGraceful path3 (fun i => 2 * i.val % 3) := by
  refine ⟨by decide, by decide, ?_, ?_, ?_⟩
  · decide
  · decide
  · intro e he e' he' h
    rw [← coe_edgeFinset, mem_coe] at he he'
    revert e e' h
    decide

end GraphClassics.Graceful
