import Mathlib.Combinatorics.SimpleGraph.LineGraph
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.ZMod.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# The chromatic index of complete graphs

The edges of `K_m` (`m ≥ 2`) can be properly coloured with `k` colours exactly when
`k ≥ m - 1` for even `m` and `k ≥ m` for odd `m`
(`GraphClassics.CompleteEdgeColoring.colorable_lineGraph_top_iff`), stated with Mathlib's
`lineGraph` and `Colorable`. For even `m` this is the round-robin tournament: `K_m` has a
1-factorization.

## Proof

For odd `m`, colour the edge `{a, b}` of `K_m` on `Fin m` by `a + b`: two edges at `a` with the
same colour have the same other end. For even `m = 2n + 2`, add a vertex `∞` to `Fin (2n + 1)`
and colour `{∞, a}` by `2a`; doubling is injective modulo the odd number `2n + 1`, and `2a = a + b`
forces `a = b`. Conversely the `m - 1` edges at a vertex pairwise touch, and for odd `m = 2n + 1`
each colour class is a matching, so has at most `n` edges, while `K_m` has `n (2n + 1)`.
-/

set_option linter.unusedSectionVars false

open Finset

namespace GraphClassics.CompleteEdgeColoring

/-- Transport an edge colouring of `K` along an injection of vertex types. -/
lemma colorable_of_injective {V W : Type*} (e : V → W) (he : Function.Injective e) {k : ℕ}
    (h : (⊤ : SimpleGraph W).lineGraph.Colorable k) :
    (⊤ : SimpleGraph V).lineGraph.Colorable k := by
  obtain ⟨c⟩ := h
  have hmem : ∀ x : (⊤ : SimpleGraph V).edgeSet,
      Sym2.map e x.1 ∈ (⊤ : SimpleGraph W).edgeSet := fun x => by
    rw [SimpleGraph.edgeSet_top, Set.mem_compl_iff, Sym2.mem_diagSet, Sym2.isDiag_map he]
    exact (⊤ : SimpleGraph V).not_isDiag_of_mem_edgeSet x.2
  refine ⟨SimpleGraph.Coloring.mk (fun x => c ⟨_, hmem x⟩) fun {x y} hxy => ?_⟩
  apply c.valid
  obtain ⟨hne, v, hvx, hvy⟩ := SimpleGraph.lineGraph_adj_iff_exists.1 hxy
  refine SimpleGraph.lineGraph_adj_iff_exists.2 ⟨fun h => hne ?_, e v, ?_, ?_⟩
  · exact Subtype.ext (Sym2.map.injective he (congrArg Subtype.val h))
  · exact Sym2.mem_map.2 ⟨v, hvx, rfl⟩
  · exact Sym2.mem_map.2 ⟨v, hvy, rfl⟩

lemma mod_cases {x m : ℕ} (h : x < 2 * m) :
    (x < m ∧ x % m = x) ∨ (m ≤ x ∧ x % m = x - m) := by
  rcases lt_or_ge x m with hx | hx
  · exact Or.inl ⟨hx, Nat.mod_eq_of_lt hx⟩
  · right
    rw [Nat.mod_eq_sub_mod hx, Nat.mod_eq_of_lt (by omega)]
    exact ⟨hx, rfl⟩

/-- **Odd complete graphs**: `K_{2n+1}` is edge-colourable with `2n + 1` colours. -/
lemma colorable_odd (n : ℕ) : (⊤ : SimpleGraph (Fin (2 * n + 1))).lineGraph.Colorable (2 * n + 1) := by
  let f : Sym2 (Fin (2 * n + 1)) → Fin (2 * n + 1) := Sym2.lift ⟨fun a b => a + b, add_comm⟩
  refine ⟨SimpleGraph.Coloring.mk (fun x => f x.1) fun {x y} hxy h => ?_⟩
  obtain ⟨hne, v, hvx, hvy⟩ := SimpleGraph.lineGraph_adj_iff_exists.1 hxy
  obtain ⟨a, ha⟩ := Sym2.mem_iff_exists.1 hvx
  obtain ⟨b, hb⟩ := Sym2.mem_iff_exists.1 hvy
  have hab : v + a = v + b := by
    have := h
    simp only [f, ha, hb, Sym2.lift_mk] at this
    exact this
  apply hne
  apply Subtype.ext
  rw [ha, hb, add_left_cancel hab]

/-- The colour of an edge of `K_{2n+2}` on `Option (Fin (2n + 1))`. -/
def evenColor {m : ℕ} [NeZero m] : Option (Fin m) → Option (Fin m) → Fin m
  | some a, some b => a + b
  | some a, none => a + a
  | none, some b => b + b
  | none, none => 0

lemma evenColor_comm {m : ℕ} [NeZero m] (p q : Option (Fin m)) : evenColor p q = evenColor q p := by
  rcases p with _ | a <;> rcases q with _ | b <;> simp [evenColor, add_comm]

lemma double_inj {n : ℕ} {a b : Fin (2 * n + 1)} (h : a + a = b + b) : a = b := by
  have hv := congrArg Fin.val h
  rw [Fin.val_add, Fin.val_add] at hv
  have ha : a.val < 2 * n + 1 := a.isLt
  have hb : b.val < 2 * n + 1 := b.isLt
  have hA : a.val + a.val < 2 * (2 * n + 1) := by omega
  have hB : b.val + b.val < 2 * (2 * n + 1) := by omega
  apply Fin.ext
  rcases mod_cases hA with ⟨h1', h1⟩ | ⟨h1', h1⟩ <;>
    rcases mod_cases hB with ⟨h2', h2⟩ | ⟨h2', h2⟩ <;>
    rw [h1, h2] at hv <;> omega

/-- **Even complete graphs**: `K_{2n+2}` is edge-colourable with `2n + 1` colours (a
1-factorization, the round-robin schedule). -/
lemma colorable_even (n : ℕ) :
    (⊤ : SimpleGraph (Option (Fin (2 * n + 1)))).lineGraph.Colorable (2 * n + 1) := by
  let f : Sym2 (Option (Fin (2 * n + 1))) → Fin (2 * n + 1) :=
    Sym2.lift ⟨evenColor, evenColor_comm⟩
  refine ⟨SimpleGraph.Coloring.mk (fun x => f x.1) fun {x y} hxy h => ?_⟩
  obtain ⟨hne, v, hvx, hvy⟩ := SimpleGraph.lineGraph_adj_iff_exists.1 hxy
  obtain ⟨p, hp⟩ := Sym2.mem_iff_exists.1 hvx
  obtain ⟨q, hq⟩ := Sym2.mem_iff_exists.1 hvy
  have hpv : v ≠ p := by
    have := x.2
    rw [hp, SimpleGraph.mem_edgeSet, SimpleGraph.top_adj] at this
    exact this
  have hqv : v ≠ q := by
    have := y.2
    rw [hq, SimpleGraph.mem_edgeSet, SimpleGraph.top_adj] at this
    exact this
  have hc : evenColor v p = evenColor v q := by
    have := h
    simp only [f, hp, hq, Sym2.lift_mk] at this
    exact this
  apply hne
  apply Subtype.ext
  rw [hp, hq]
  congr 1
  rcases v with _ | v <;> rcases p with _ | a <;> rcases q with _ | b <;>
    simp only [evenColor] at hc
  · exact absurd rfl hpv
  · exact absurd rfl hpv
  · exact absurd rfl hqv
  · rw [double_inj hc]
  · rfl
  · exact absurd (congrArg some (add_left_cancel hc)) hqv
  · exact absurd (congrArg some (add_left_cancel hc).symm) hpv
  · rw [add_left_cancel hc]

/-- The `m - 1` edges at a vertex pairwise touch: `K_m` needs `m - 1` colours. -/
lemma le_of_colorable {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ}
    (h : (⊤ : SimpleGraph V).lineGraph.Colorable k) (v : V) : Fintype.card V - 1 ≤ k := by
  classical
  have hmem : ∀ w ∈ univ.erase v, s(v, w) ∈ (⊤ : SimpleGraph V).edgeSet := fun w hw => by
    rw [SimpleGraph.mem_edgeSet, SimpleGraph.top_adj]
    exact (ne_of_mem_erase hw).symm
  let s : Finset (⊤ : SimpleGraph V).edgeSet :=
    (univ.erase v).attach.image fun w => ⟨s(v, w.1), hmem w.1 w.2⟩
  have hs : #s = Fintype.card V - 1 := by
    rw [card_image_of_injective, card_attach, card_erase_of_mem (mem_univ _), card_univ]
    intro a b hab
    have := congrArg Subtype.val hab
    rcases Sym2.eq_iff.1 this with ⟨-, h⟩ | ⟨-, h2⟩
    · exact Subtype.ext h
    · exact absurd h2 (ne_of_mem_erase a.2)
  have hcl : (⊤ : SimpleGraph V).lineGraph.IsClique (s : Set (⊤ : SimpleGraph V).edgeSet) := by
    intro x hx y hy hxy
    simp only [s, coe_image, Set.mem_image, mem_coe, mem_attach, true_and] at hx hy
    obtain ⟨a, rfl⟩ := hx
    obtain ⟨b, rfl⟩ := hy
    exact SimpleGraph.lineGraph_adj_iff_exists.2 ⟨hxy, v, Sym2.mem_mk_left _ _,
      Sym2.mem_mk_left _ _⟩
  rw [← hs]
  exact hcl.card_le_of_colorable h

/-- For odd `m = 2n + 1`, each colour class is a matching, so `K_m` needs `m` colours. -/
lemma le_of_colorable_odd {V : Type*} [Fintype V] [DecidableEq V] {k n : ℕ}
    (hV : Fintype.card V = 2 * n + 1) (hn : 1 ≤ n)
    (h : (⊤ : SimpleGraph V).lineGraph.Colorable k) : 2 * n + 1 ≤ k := by
  classical
  obtain ⟨c⟩ := h
  let E := (⊤ : SimpleGraph V).edgeSet
  -- each colour class covers twice its size in vertices
  have hclass : ∀ i : Fin k, 2 * #(univ.filter fun x : E => c x = i) ≤ 2 * n + 1 := by
    intro i
    let C := univ.filter fun x : E => c x = i
    have h2 : ∀ x : E, #(univ.filter fun v : V => v ∈ (x : Sym2 V)) = 2 := by
      rintro ⟨x, hx⟩
      induction x using Sym2.ind with
      | h a b =>
        rw [SimpleGraph.mem_edgeSet, SimpleGraph.top_adj] at hx
        rw [show (univ.filter fun v : V => v ∈ s(a, b)) = {a, b} by
          ext v; simp [Sym2.mem_iff], card_pair hx]
    have hle : ∀ v : V, #(C.filter fun x : E => v ∈ (x : Sym2 V)) ≤ 1 := by
      intro v
      refine card_le_one.2 fun x hx y hy => ?_
      simp only [C, mem_filter, mem_univ, true_and] at hx hy
      by_contra hxy
      exact c.valid (SimpleGraph.lineGraph_adj_iff_exists.2 ⟨hxy, v, hx.2, hy.2⟩)
        (hx.1.trans hy.1.symm)
    calc 2 * #C = ∑ x ∈ C, #(univ.filter fun v : V => v ∈ (x : Sym2 V)) := by
          rw [sum_congr rfl fun x _ => h2 x, sum_const, smul_eq_mul, mul_comm]
      _ = ∑ v : V, #(C.filter fun x : E => v ∈ (x : Sym2 V)) := by
          simp only [card_eq_sum_ones, sum_filter]
          exact sum_comm
      _ ≤ ∑ _v : V, 1 := sum_le_sum fun v _ => hle v
      _ = 2 * n + 1 := by rw [sum_const, card_univ, hV, smul_eq_mul, mul_one]
  have hcls : ∀ i : Fin k, #(univ.filter fun x : E => c x = i) ≤ n := fun i => by
    have := hclass i
    omega
  have htot : Fintype.card E = (2 * n + 1) * n := by
    rw [← SimpleGraph.edgeFinset_card, SimpleGraph.card_edgeFinset_top_eq_card_choose_two, hV,
      Nat.choose_two_right]
    rw [show (2 * n + 1) * (2 * n + 1 - 1) = 2 * ((2 * n + 1) * n) by
      rw [Nat.add_sub_cancel, Nat.mul_left_comm]]
    omega
  have hsum : Fintype.card E = ∑ i : Fin k, #(univ.filter fun x : E => c x = i) := by
    rw [← card_univ, card_eq_sum_card_fiberwise (f := fun x : E => c x) (t := univ)
      (fun _ _ => mem_univ _)]
  have : (2 * n + 1) * n ≤ k * n := by
    rw [← htot, hsum]
    calc ∑ i : Fin k, #(univ.filter fun x : E => c x = i) ≤ ∑ _i : Fin k, n :=
          sum_le_sum fun i _ => hcls i
      _ = k * n := by rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
  exact Nat.le_of_mul_le_mul_right this (by omega)

/-- **The chromatic index of `K_m`**: for `m ≥ 2` vertices, the edges of the complete graph can
be properly coloured with `k` colours (Mathlib's `lineGraph.Colorable k`) exactly when
`k ≥ m - 1` for even `m` and `k ≥ m` for odd `m`. -/
theorem colorable_lineGraph_top_iff {V : Type*} [Fintype V] [DecidableEq V]
    (h2 : 2 ≤ Fintype.card V) {k : ℕ} :
    (⊤ : SimpleGraph V).lineGraph.Colorable k ↔
      if Even (Fintype.card V) then Fintype.card V - 1 ≤ k else Fintype.card V ≤ k := by
  classical
  obtain ⟨v⟩ : Nonempty V := Fintype.card_pos_iff.1 (by omega)
  rcases Nat.even_or_odd (Fintype.card V) with ⟨n, hn⟩ | ⟨n, hn⟩
  · have hev : Even (Fintype.card V) := ⟨n, hn⟩
    simp only [hev, ↓reduceIte]
    refine ⟨fun h => le_of_colorable h v, fun hk => ?_⟩
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have hcard : Fintype.card V = Fintype.card (Option (Fin (2 * m + 1))) := by
      rw [Fintype.card_option, Fintype.card_fin]; omega
    have e := Fintype.equivOfCardEq hcard
    exact (colorable_of_injective e e.injective (colorable_even m)).mono (by omega)
  · have hodd : ¬ Even (Fintype.card V) := by rw [Nat.not_even_iff_odd]; exact ⟨n, hn⟩
    simp only [hodd, ↓reduceIte]
    refine ⟨fun h => ?_, fun hk => ?_⟩
    · have := le_of_colorable_odd (k := k) hn (by omega) h
      omega
    · have hcard : Fintype.card V = Fintype.card (Fin (2 * n + 1)) := by
        rw [Fintype.card_fin, hn]
      have e := Fintype.equivOfCardEq hcard
      exact (colorable_of_injective e e.injective (colorable_odd n)).mono (by omega)

/-- **`χ'(K_{2n+2}) = 2n + 1`**, as Mathlib's `chromaticNumber` of the line graph. -/
theorem chromaticNumber_lineGraph_top_even {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}
    (hV : Fintype.card V = 2 * n + 2) :
    (⊤ : SimpleGraph V).lineGraph.chromaticNumber = ((2 * n : ℕ) : ℕ∞) + 1 := by
  have hev : Even (Fintype.card V) := ⟨n + 1, by omega⟩
  rw [SimpleGraph.chromaticNumber_eq_iff_colorable_not_colorable,
    colorable_lineGraph_top_iff (by omega), colorable_lineGraph_top_iff (by omega)]
  simp only [hev, ↓reduceIte]
  omega

/-- **`χ'(K_{2n+1}) = 2n + 1`** for `n ≥ 1`, as Mathlib's `chromaticNumber` of the line graph. -/
theorem chromaticNumber_lineGraph_top_odd {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}
    (hn : 1 ≤ n) (hV : Fintype.card V = 2 * n + 1) :
    (⊤ : SimpleGraph V).lineGraph.chromaticNumber = ((2 * n : ℕ) : ℕ∞) + 1 := by
  have hodd : ¬ Even (Fintype.card V) := by rw [Nat.not_even_iff_odd]; exact ⟨n, hV⟩
  rw [SimpleGraph.chromaticNumber_eq_iff_colorable_not_colorable,
    colorable_lineGraph_top_iff (by omega), colorable_lineGraph_top_iff (by omega)]
  simp only [hodd, ↓reduceIte]
  omega

end GraphClassics.CompleteEdgeColoring
