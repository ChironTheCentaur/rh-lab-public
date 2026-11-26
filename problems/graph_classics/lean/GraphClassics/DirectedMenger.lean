import GraphClassics.MaxFlowMinCut

/-!
# Menger's theorem for arc-disjoint paths in a directed graph

For a finite digraph `adj` and vertices `s ≠ t`: there are `k` pairwise arc-disjoint directed
`s`–`t` paths if and only if every vertex set `S` with `s ∈ S`, `t ∉ S` has at least `k` arcs
leaving it (Menger 1927, arc form; Ford–Fulkerson, Elias–Feinstein–Shannon).

* `exists_arcDisjoint_paths`: `k` arcs leaving every cut give `k` arc-disjoint paths;
* `le_card_cutArcs`: `k` arc-disjoint paths force `k` arcs out of every cut.

Paths are lists `s :: l` without repeated vertices, consecutive vertices joined by arcs and ending
at `t`; two paths are arc-disjoint when their lists of consecutive pairs share no pair.

## Proof

Give every arc capacity 1. By `GraphClassics.MaxFlowMinCut.max_flow_min_cut` there is an
`ℕ`-valued flow of value at least `k`. While the value is positive, `t` is reachable from `s` along
arcs carrying flow (otherwise the set reachable from `s` would be a cut with nothing leaving it), so
a path without repeated vertices runs along such arcs; removing it from the flow lowers the value by
one and frees none of the other arcs.
-/

open Finset GraphClassics.MaxFlowMinCut

namespace GraphClassics.DirectedMenger

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Capacity one on every arc. -/
def arcCap (adj : V → V → Prop) [DecidableRel adj] (u v : V) : ℕ := if adj u v then 1 else 0

/-- The arcs leaving `S`. -/
def cutArcs (adj : V → V → Prop) [DecidableRel adj] (S : Finset V) : Finset (V × V) :=
  (S ×ˢ Sᶜ).filter fun p => adj p.1 p.2

/-- `s :: l` is a directed `s`–`t` path without repeated vertices. -/
def IsPath (adj : V → V → Prop) (s t : V) (l : List V) : Prop :=
  (s :: l).IsChain adj ∧ (s :: l).Nodup ∧ (s :: l).getLast? = some t

theorem cutCap_arcCap (adj : V → V → Prop) [DecidableRel adj] (S : Finset V) :
    cutCap (arcCap adj) S = #(cutArcs adj S) := by
  rw [cutCap, cutArcs, card_filter, sum_product]
  push_cast
  simp only [arcCap, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]

omit [DecidableEq V] in
/-- The net flow of an `ℕ`-valued flow, as a net flow. -/
theorem isNetFlow_of_isFlow {cap : V → V → ℕ} {s t : V} {f : V → V → ℕ} (hf : IsFlow cap s t f) :
    IsNetFlow cap s t fun u v => (f u v : ℤ) - f v u := by
  refine ⟨fun u v => by ring, fun u v => ?_, fun u hus hut => ?_⟩
  · have := hf.1 u v
    have : (0 : ℤ) ≤ f v u := Nat.cast_nonneg _
    push_cast
    omega
  · rw [sum_sub_distrib, sub_eq_zero, ← Nat.cast_sum, ← Nat.cast_sum, hf.2 u hus hut]

/-- A flow of positive value has a path along arcs that carry flow. -/
theorem exists_path_of_pos {cap : V → V → ℕ} {s t : V} {f : V → V → ℕ} (hf : IsFlow cap s t f)
    (hpos : 0 < natValue f s) :
    ∃ l, (s :: l).IsChain (fun u v => 0 < f u v) ∧ (s :: l).Nodup ∧ (s :: l).getLast? = some t := by
  classical
  by_cases hreach : Relation.ReflTransGen (fun u v => 0 < f u v) s t
  · exact exists_nodup_chain hreach
  · exfalso
    set R := univ.filter fun v => Relation.ReflTransGen (fun u v => 0 < f u v) s v
    have hsR : s ∈ R := mem_filter.mpr ⟨mem_univ _, Relation.ReflTransGen.refl⟩
    have htR : t ∉ R := fun h => hreach (mem_filter.mp h).2
    have hval := value_eq_across (isNetFlow_of_isFlow hf) hsR htR
    rw [sum_sub_distrib] at hval
    have hzero : ∀ u ∈ R, ∀ v ∈ Rᶜ, f u v = 0 := fun u hu v hv => by
      by_contra hne
      rw [mem_compl, mem_filter] at hv
      exact hv ⟨mem_univ _, (mem_filter.mp hu).2.tail (Nat.pos_of_ne_zero hne)⟩
    have hle : ∑ u ∈ R, ∑ v ∈ Rᶜ, ((f u v : ℤ) - f v u) ≤ 0 :=
      sum_nonpos fun u hu => sum_nonpos fun v hv => by
        rw [hzero u hu v hv]
        have : (0 : ℤ) ≤ f v u := Nat.cast_nonneg _
        push_cast
        omega
    rw [natValue] at hpos
    omega

/-- Removing a path that runs along arcs carrying flow lowers the value by one. -/
theorem remove_path {cap : V → V → ℕ} {s t : V} (hst : s ≠ t) {f : V → V → ℕ}
    (hf : IsFlow cap s t f) {l : List V} (hl : (s :: l).IsChain (fun u v => 0 < f u v))
    (hnd : (s :: l).Nodup) (hlast : (s :: l).getLast? = some t) :
    IsFlow cap s t (fun u v => f u v - (pairs (s :: l)).count (u, v)) ∧
      natValue (fun u v => f u v - (pairs (s :: l)).count (u, v)) s = natValue f s - 1 := by
  have hfst : ((pairs (s :: l)).map Prod.fst).Nodup := by
    rw [map_fst_pairs]
    exact hnd.sublist (List.dropLast_sublist _)
  have hPnd : (pairs (s :: l)).Nodup := hfst.of_map _
  have hres : ∀ p ∈ pairs (s :: l), 0 < f p.1 p.2 := rel_of_mem_pairs _ hl
  have hl0 : l ≠ [] := by
    rintro rfl
    simp only [List.getLast?_singleton, Option.some.injEq] at hlast
    exact hst hlast
  have hsl : s ∉ l := (List.nodup_cons.mp hnd).1
  have hwlast : (s :: l).getLast (List.cons_ne_nil _ _) = t := by
    rw [List.getLast?_eq_some_getLast (List.cons_ne_nil _ _)] at hlast
    exact Option.some.inj hlast
  have hc1 : ∀ u v, (pairs (s :: l)).count (u, v) ≤ f u v := fun u v => by
    by_cases h : (pairs (s :: l)).count (u, v) = 0
    · rw [h]
      exact Nat.zero_le _
    · have h3 : 0 < f u v := hres (u, v) (List.count_pos_iff.mp (Nat.pos_of_ne_zero h))
      have h4 : (pairs (s :: l)).count (u, v) ≤ 1 := List.nodup_iff_count_le_one.mp hPnd (u, v)
      omega
  have hsub : ∀ u v, ((f u v - (pairs (s :: l)).count (u, v) : ℕ) : ℤ) =
      (f u v : ℤ) - (pairs (s :: l)).count (u, v) := fun u v => by
    rw [Nat.cast_sub (hc1 u v)]
  -- out-count minus in-count along the path
  have hdiff : ∀ u, ∑ v, ((pairs (s :: l)).count (u, v) : ℤ) -
      ∑ v, ((pairs (s :: l)).count (v, u) : ℤ) =
      ((s :: l).dropLast.count u : ℤ) - (l.count u : ℤ) := fun u => by
    rw [sum_count_left, sum_count_right, map_fst_pairs, map_snd_pairs, List.tail_cons]
  have hnet : ∀ u, ∑ v, ((f u v - (pairs (s :: l)).count (u, v) : ℕ) : ℤ) -
      ∑ v, ((f v u - (pairs (s :: l)).count (v, u) : ℕ) : ℤ) =
      (∑ v, (f u v : ℤ) - ∑ v, (f v u : ℤ)) -
        (((s :: l).dropLast.count u : ℤ) - (l.count u : ℤ)) := fun u => by
    rw [← hdiff u]
    simp only [hsub, sum_sub_distrib]
    ring
  refine ⟨⟨fun u v => (Nat.sub_le _ _).trans (hf.1 u v), fun u hus hut => ?_⟩, ?_⟩
  · have h1 : (s :: l).count u = l.count u := by
      rw [List.count_cons]
      simp [hus.symm]
    have h2 : (s :: l).dropLast.count u = (s :: l).count u := by
      conv_rhs => rw [← List.dropLast_append_getLast (List.cons_ne_nil s l)]
      rw [List.count_append, hwlast, List.count_singleton]
      simp [hut.symm]
    have hcons : (∑ v, (f u v : ℤ)) - ∑ v, (f v u : ℤ) = 0 := by
      rw [sub_eq_zero, ← Nat.cast_sum, ← Nat.cast_sum, hf.2 u hus hut]
    have h := hnet u
    rw [h2, h1, sub_self, sub_zero, hcons, sub_eq_zero, ← Nat.cast_sum, ← Nat.cast_sum] at h
    exact_mod_cast h
  · have h1 : l.count s = 0 := List.count_eq_zero_of_not_mem hsl
    have h2 : (s :: l).dropLast.count s = 1 := by
      obtain ⟨x, l', rfl⟩ := List.exists_cons_of_ne_nil hl0
      rw [List.dropLast_cons_cons, List.count_cons_self]
      have : s ∉ (x :: l').dropLast := fun h => hsl (List.dropLast_subset _ h)
      rw [List.count_eq_zero_of_not_mem this]
    rw [natValue, natValue, hnet s, h1, h2]
    push_cast
    ring

/-- Arc-disjointness of two paths from `s`. -/
def ArcDisjoint (s : V) (l m : List V) : Prop :=
  Disjoint (pairs (s :: l)).toFinset (pairs (s :: m)).toFinset

/-- A flow of value at least `k` with unit capacities splits off `k` arc-disjoint paths. -/
theorem exists_paths_of_flow (adj : V → V → Prop) [DecidableRel adj] {s t : V} (hst : s ≠ t) :
    ∀ (k : ℕ) (f : V → V → ℕ), IsFlow (arcCap adj) s t f → (k : ℤ) ≤ natValue f s →
      ∃ P : List (List V), P.length = k ∧
        (∀ l ∈ P, IsPath adj s t l ∧ ∀ p ∈ pairs (s :: l), 0 < f p.1 p.2) ∧
        P.Pairwise (ArcDisjoint s) := by
  intro k
  induction k with
  | zero => exact fun _ _ _ => ⟨[], rfl, by simp, List.Pairwise.nil⟩
  | succ k ih =>
    intro f hf hk
    have hle1 : ∀ u v, f u v ≤ 1 := fun u v => (hf.1 u v).trans (by unfold arcCap; split_ifs <;> omega)
    have hadj : ∀ u v, 0 < f u v → adj u v := fun u v h => by
      have := hf.1 u v
      unfold arcCap at this
      split_ifs at this with ha
      · exact ha
      · omega
    obtain ⟨l, hl, hnd, hlast⟩ := exists_path_of_pos hf (by push_cast at hk; omega)
    obtain ⟨hf', hval⟩ := remove_path hst hf hl hnd hlast
    obtain ⟨P, hlen, hP, hdisj⟩ := ih _ hf' (by rw [hval]; push_cast at hk; omega)
    refine ⟨l :: P, by rw [List.length_cons, hlen], ?_, ?_⟩
    · intro m hm
      rcases List.mem_cons.mp hm with rfl | hm
      · exact ⟨⟨hl.imp fun u v h => hadj u v h, hnd, hlast⟩, rel_of_mem_pairs _ hl⟩
      · refine ⟨(hP m hm).1, fun p hp => ?_⟩
        have := (hP m hm).2 p hp
        exact lt_of_lt_of_le this (Nat.sub_le _ _)
    · refine List.pairwise_cons.mpr ⟨fun m hm => ?_, hdisj⟩
      rw [ArcDisjoint, disjoint_left]
      intro p hpl hpm
      rw [List.mem_toFinset] at hpl hpm
      have hpos : 0 < f p.1 p.2 - (pairs (s :: l)).count (p.1, p.2) := (hP m hm).2 p hpm
      rw [Prod.mk.eta] at hpos
      have hc : 1 ≤ (pairs (s :: l)).count p := List.count_pos_iff.mpr hpl
      have := hle1 p.1 p.2
      omega

/-- **Menger's theorem, arc form**: if every cut has at least `k` arcs leaving it, there are `k`
pairwise arc-disjoint directed `s`–`t` paths. -/
theorem exists_arcDisjoint_paths (adj : V → V → Prop) [DecidableRel adj] {s t : V} (hst : s ≠ t)
    (k : ℕ) (hcut : ∀ S : Finset V, s ∈ S → t ∉ S → k ≤ #(cutArcs adj S)) :
    ∃ P : List (List V), P.length = k ∧ (∀ l ∈ P, IsPath adj s t l) ∧ P.Pairwise (ArcDisjoint s) := by
  obtain ⟨⟨f, hf, S, hs, ht, hval⟩, -⟩ := max_flow_min_cut (arcCap adj) hst
  have hk : (k : ℤ) ≤ natValue f s := by
    rw [hval, cutCap_arcCap]
    exact_mod_cast hcut S hs ht
  obtain ⟨P, hlen, hP, hdisj⟩ := exists_paths_of_flow adj hst k f hf hk
  exact ⟨P, hlen, fun l hl => (hP l hl).1, hdisj⟩

omit [Fintype V] in
/-- A path from inside `S` to outside `S` uses an arc leaving `S`. -/
theorem exists_crossing (adj : V → V → Prop) {S : Finset V} {t : V} (ht : t ∉ S) :
    ∀ (l : List V) (x : V), (x :: l).IsChain adj → x ∈ S → (x :: l).getLast? = some t →
      ∃ p ∈ pairs (x :: l), adj p.1 p.2 ∧ p.1 ∈ S ∧ p.2 ∉ S
  | [], x, _, hx, hlast => by
    simp only [List.getLast?_singleton, Option.some.injEq] at hlast
    exact absurd (hlast ▸ hx) ht
  | y :: l, x, h, hx, hlast => by
    rw [List.isChain_cons_cons] at h
    by_cases hy : y ∈ S
    · obtain ⟨p, hp, hp'⟩ := exists_crossing adj ht l y h.2 hy (by rwa [List.getLast?_cons_cons] at hlast)
      exact ⟨p, by simp only [pairs, List.mem_cons]; exact Or.inr hp, hp'⟩
    · exact ⟨(x, y), by simp [pairs], h.1, hx, hy⟩

/-- **Menger's theorem, easy direction**: `k` pairwise arc-disjoint `s`–`t` paths force at least `k`
arcs out of every cut. -/
theorem le_card_cutArcs (adj : V → V → Prop) [DecidableRel adj] {s t : V} (P : List (List V))
    (hP : ∀ l ∈ P, IsPath adj s t l) (hdisj : P.Pairwise (ArcDisjoint s)) {S : Finset V}
    (hs : s ∈ S) (ht : t ∉ S) : P.length ≤ #(cutArcs adj S) := by
  classical
  have hcross : ∀ l ∈ P, ∃ p ∈ pairs (s :: l), p ∈ cutArcs adj S := fun l hl => by
    obtain ⟨p, hp, hadj, h1, h2⟩ := exists_crossing adj ht l s (hP l hl).1 hs (hP l hl).2.2
    refine ⟨p, hp, ?_⟩
    rw [cutArcs, mem_filter, mem_product, mem_compl]
    exact ⟨⟨h1, h2⟩, hadj⟩
  let g : List V → V × V := fun l =>
    if h : ∃ p ∈ pairs (s :: l), p ∈ cutArcs adj S then h.choose else (s, s)
  have hg : ∀ l ∈ P, g l ∈ pairs (s :: l) ∧ g l ∈ cutArcs adj S := fun l hl => by
    simp only [g]
    split_ifs with h
    · exact h.choose_spec
    · exact absurd (hcross l hl) h
  have hnd : (P.map g).Nodup := by
    rw [List.Nodup, List.pairwise_map]
    refine hdisj.imp_of_mem fun {l m} hl hm hlm heq => ?_
    rw [ArcDisjoint, disjoint_left] at hlm
    exact hlm (List.mem_toFinset.mpr (hg l hl).1) (heq ▸ List.mem_toFinset.mpr (hg m hm).1)
  calc P.length = (P.map g).length := (List.length_map _).symm
    _ = #(P.map g).toFinset := (List.toFinset_card_of_nodup hnd).symm
    _ ≤ #(cutArcs adj S) := card_le_card fun p hp => by
        obtain ⟨l, hl, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hp)
        exact (hg l hl).2

/-- Example: in the digraph with arcs `0 → 1 → 3`, `0 → 2 → 3`, the two paths are arc-disjoint. -/
theorem two_paths_example :
    let adj : Fin 4 → Fin 4 → Prop := fun u v =>
      (u, v) = (0, 1) ∨ (u, v) = (1, 3) ∨ (u, v) = (0, 2) ∨ (u, v) = (2, 3)
    IsPath adj 0 3 [1, 3] ∧ IsPath adj 0 3 [2, 3] ∧ ArcDisjoint 0 [1, 3] [2, 3] := by
  intro adj
  refine ⟨⟨by decide, by decide, rfl⟩, ⟨by decide, by decide, rfl⟩, by unfold ArcDisjoint; decide⟩

/-- Control: on the single path `0 → 1 → 2`, a path is not arc-disjoint from itself, and the cut
`{0}` has one leaving arc, so two arc-disjoint paths cannot exist. -/
theorem shared_arc_control :
    let adj : Fin 3 → Fin 3 → Prop := fun u v => (u, v) = (0, 1) ∨ (u, v) = (1, 2)
    ¬ ArcDisjoint 0 [1, 2] [1, 2] ∧ #(cutArcs adj {0}) = 1 := by
  intro adj
  exact ⟨by unfold ArcDisjoint; decide, by decide⟩

end GraphClassics.DirectedMenger
