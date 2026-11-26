import Mathlib.FieldTheory.ChevalleyWarning
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Algebra.Field.ZMod

/-!
# Regular subgraphs via Chevalley–Warning (Alon–Friedland–Kalai 1984)

* `GraphClassics.AlonFriedlandKalai.exists_edges_dvd_degree`: for a prime `p`, a finite simple
  graph with more than `(p - 1) |V|` edges has a nonempty edge set `F` in which every vertex lies
  on a multiple of `p` edges.
* `GraphClassics.AlonFriedlandKalai.exists_regular_edges`: if moreover every degree is at most
  `2p - 1`, every vertex lies on `0` or `p` edges of `F`, i.e. `F` spans a `p`-regular subgraph.
* `GraphClassics.AlonFriedlandKalai.exists_regular_subgraph`: the same as a Mathlib subgraph
  `H ≤ G` (`fromEdgeSet F`) with an edge in which every degree is `0` or `p`.
* `GraphClassics.AlonFriedlandKalai.exists_three_regular_edges`: the case `p = 3`, the
  Alon–Friedland–Kalai theorem that a graph of maximum degree `≤ 5` with more than `2 |V|`
  edges (e.g. a 4-regular graph plus one edge) contains a 3-regular subgraph.

## Proof

Take a variable `x_e ∈ ℤ/p` per edge and the polynomial `Σ_{e ∋ v} x_e ^ (p - 1)` per vertex. The
degrees add up to `(p - 1) |V| < |E|`, the number of variables, so by Mathlib's Chevalley–Warning
theorem `p` divides the number of common zeros. Zero is one of them, so there is another, `x`; by
Fermat, at `x` the polynomial of `v` counts the edges at `v` with `x_e ≠ 0`, mod `p`.
-/

open Finset MvPolynomial

namespace GraphClassics.AlonFriedlandKalai

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The number of edges of `F` at `v`. -/
def degIn (F : Finset (Sym2 V)) (v : V) : ℕ := #{e ∈ F | v ∈ e}

lemma degIn_le_degree {F : Finset (Sym2 V)} (hF : F ⊆ G.edgeFinset) (v : V) :
    degIn F v ≤ G.degree v := by
  rw [← G.card_incidenceFinset_eq_degree]
  refine card_le_card fun e he => ?_
  rw [mem_filter] at he
  rw [G.mem_incidenceFinset]
  exact ⟨G.mem_edgeFinset.1 (hF he.1), he.2⟩

/-- A graph with more than `(p - 1) |V|` edges has a nonempty edge set in which every degree is
divisible by `p`. -/
theorem exists_edges_dvd_degree (p : ℕ) [Fact p.Prime]
    (hE : (p - 1) * Fintype.card V < #G.edgeFinset) :
    ∃ F ⊆ G.edgeFinset, F.Nonempty ∧ ∀ v, p ∣ degIn F v := by
  classical
  have hp := (Fact.out : p.Prime)
  let σ := {e // e ∈ G.edgeFinset}
  let f : V → MvPolynomial σ (ZMod p) := fun v =>
    ∑ e ∈ (univ.filter fun e : σ => v ∈ (e : Sym2 V)), X e ^ (p - 1)
  have hdeg : ∀ v, (f v).totalDegree ≤ p - 1 := fun v =>
    totalDegree_finsetSum_le fun e _ => by rw [totalDegree_X_pow]
  have hsum : (∑ v, (f v).totalDegree) < Fintype.card σ := by
    calc (∑ v, (f v).totalDegree) ≤ ∑ _v : V, (p - 1) := sum_le_sum fun v _ => hdeg v
      _ = (p - 1) * Fintype.card V := by rw [sum_const, card_univ, smul_eq_mul, mul_comm]
      _ < #G.edgeFinset := hE
      _ = Fintype.card σ := (Fintype.card_coe _).symm
  have hdvd := char_dvd_card_solutions_of_fintype_sum_lt (K := ZMod p) p hsum
  -- the value of `f v` at `x` counts the edges at `v` where `x` does not vanish
  have heval : ∀ (x : σ → ZMod p) v,
      eval x (f v) = (#{e : σ | v ∈ (e : Sym2 V) ∧ x e ≠ 0} : ZMod p) := by
    intro x v
    simp only [f, map_sum, map_pow, eval_X]
    rw [sum_filter, natCast_card_filter]
    refine sum_congr rfl fun e _ => ?_
    have hp1 : p - 1 ≠ 0 := by have := hp.two_le; omega
    by_cases hv : v ∈ (e : Sym2 V) <;> by_cases hx : x e = 0 <;>
      simp [hv, hx, zero_pow hp1, ZMod.pow_card_sub_one_eq_one]
  -- a nonzero common zero
  obtain ⟨x, hx0, hx⟩ : ∃ x : σ → ZMod p, x ≠ 0 ∧ ∀ v, eval x (f v) = 0 := by
    by_contra! hcon
    have hle : Fintype.card {x : σ → ZMod p // ∀ v, eval x (f v) = 0} ≤ 1 := by
      rw [Fintype.card_le_one_iff]
      intro a b
      apply Subtype.ext
      by_cases ha : a.1 = 0
      · by_cases hb : b.1 = 0
        · rw [ha, hb]
        · obtain ⟨v, hv⟩ := hcon b.1 hb; exact absurd (b.2 v) hv
      · obtain ⟨v, hv⟩ := hcon a.1 ha; exact absurd (a.2 v) hv
    have hpos : 0 < Fintype.card {x : σ → ZMod p // ∀ v, eval x (f v) = 0} :=
      Fintype.card_pos_iff.2 ⟨⟨0, fun v => by rw [heval]; simp⟩⟩
    have := Nat.le_of_dvd hpos hdvd
    have := hp.two_le
    omega
  refine ⟨(univ.filter fun e : σ => x e ≠ 0).map (Function.Embedding.subtype _), ?_, ?_, ?_⟩
  · intro e he
    obtain ⟨e', -, rfl⟩ := mem_map.1 he
    exact e'.2
  · obtain ⟨e, he⟩ : ∃ e, x e ≠ 0 := by
      by_contra! h; exact hx0 (funext h)
    exact ⟨_, mem_map_of_mem _ (mem_filter.2 ⟨mem_univ _, he⟩)⟩
  · intro v
    have h := hx v
    rw [heval, ZMod.natCast_eq_zero_iff] at h
    convert h using 1
    rw [degIn, filter_map, card_map, filter_filter]
    congr 1
    ext e
    simp only [mem_filter, mem_univ, true_and, and_comm]
    exact Iff.rfl

/-- **Alon–Friedland–Kalai** (1984): for a prime `p`, a graph of maximum degree at most `2p - 1`
with more than `(p - 1) |V|` edges has a nonempty edge set in which every vertex lies on `0` or `p`
edges, i.e. a `p`-regular subgraph. -/
theorem exists_regular_edges (p : ℕ) [Fact p.Prime] (hΔ : ∀ v, G.degree v ≤ 2 * p - 1)
    (hE : (p - 1) * Fintype.card V < #G.edgeFinset) :
    ∃ F ⊆ G.edgeFinset, F.Nonempty ∧ ∀ v, degIn F v = 0 ∨ degIn F v = p := by
  obtain ⟨F, hF, hne, hdvd⟩ := exists_edges_dvd_degree G p hE
  refine ⟨F, hF, hne, fun v => ?_⟩
  obtain ⟨k, hk⟩ := hdvd v
  have hle := (degIn_le_degree G hF v).trans (hΔ v)
  rcases k with _ | _ | k
  · left; simpa using hk
  · right; simpa using hk
  · exfalso
    have := (Fact.out : p.Prime).two_le
    rw [hk] at hle
    have : p * 2 ≤ p * (k + 1 + 1) := Nat.mul_le_mul_left p (by omega)
    omega

/-- The same as a Mathlib subgraph: `H ≤ G` has an edge and every vertex has degree `0` or `p`
in `H`. -/
theorem exists_regular_subgraph (p : ℕ) [Fact p.Prime] (hΔ : ∀ v, G.degree v ≤ 2 * p - 1)
    (hE : (p - 1) * Fintype.card V < #G.edgeFinset) :
    ∃ H : SimpleGraph V, ∃ _ : DecidableRel H.Adj, H ≤ G ∧ H ≠ ⊥ ∧
      ∀ v, H.degree v = 0 ∨ H.degree v = p := by
  classical
  obtain ⟨F, hF, ⟨e₀, he₀⟩, hdeg⟩ := exists_regular_edges G p hΔ hE
  have hFG : ∀ e ∈ F, e ∈ G.edgeSet := fun e he => G.mem_edgeFinset.1 (hF he)
  refine ⟨SimpleGraph.fromEdgeSet (F : Set (Sym2 V)), inferInstance, ?_, ?_, fun v => ?_⟩
  · intro a b h
    rw [SimpleGraph.fromEdgeSet_adj] at h
    exact hFG _ h.1
  · intro h
    have he : e₀ ∈ (SimpleGraph.fromEdgeSet (F : Set (Sym2 V))).edgeSet := by
      rw [SimpleGraph.edgeSet_fromEdgeSet]
      exact ⟨he₀, G.not_isDiag_of_mem_edgeSet (hFG _ he₀)⟩
    rw [h, SimpleGraph.edgeSet_bot] at he
    exact he
  · have key : (SimpleGraph.fromEdgeSet (F : Set (Sym2 V))).degree v = degIn F v := by
      rw [← SimpleGraph.card_incidenceFinset_eq_degree, degIn]
      congr 1
      ext e
      rw [SimpleGraph.mem_incidenceFinset, mem_filter]
      simp only [SimpleGraph.incidenceSet, SimpleGraph.edgeSet_fromEdgeSet, Set.mem_ofPred_eq,
        Set.mem_sdiff, mem_coe]
      constructor
      · rintro ⟨⟨h1, -⟩, h2⟩; exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨⟨h1, G.not_isDiag_of_mem_edgeSet (hFG _ h1)⟩, h2⟩
    rw [key]
    exact hdeg v

/-- **Alon–Friedland–Kalai**, `p = 3`: a graph of maximum degree at most 5 with more than `2 |V|`
edges (for instance a 4-regular graph with one edge added) has a 3-regular subgraph. -/
theorem exists_three_regular_edges (hΔ : ∀ v, G.degree v ≤ 5)
    (hE : 2 * Fintype.card V < #G.edgeFinset) :
    ∃ F ⊆ G.edgeFinset, F.Nonempty ∧ ∀ v, degIn F v = 0 ∨ degIn F v = 3 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  exact exists_regular_edges G 3 hΔ hE

/-- The hypotheses of the `p = 3` case are satisfiable: `K₆` has maximum degree 5 and
`15 > 2 · 6` edges. -/
example : (∀ v, (⊤ : SimpleGraph (Fin 6)).degree v ≤ 5) ∧
    2 * Fintype.card (Fin 6) < #(⊤ : SimpleGraph (Fin 6)).edgeFinset := by decide

end GraphClassics.AlonFriedlandKalai
