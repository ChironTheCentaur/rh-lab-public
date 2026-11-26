import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.Chain
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The max-flow min-cut theorem (Ford–Fulkerson 1956; Elias–Feinstein–Shannon 1956)

A network on a finite vertex type `V` has capacities `cap : V → V → ℕ`, a source `s` and a sink `t`.
A flow `f : V → V → ℕ` satisfies `f u v ≤ cap u v` and conservation at every vertex other than `s`
and `t`. Its value is the net flow out of `s`. A cut is a vertex set `S` with `s ∈ S`, `t ∉ S`; its
capacity is the total capacity of the arcs leaving `S`.

* `natValue_le_cutCap`: every flow's value is at most every cut's capacity;
* `max_flow_min_cut`: some flow's value equals some cut's capacity, so the maximum flow value equals
  the minimum cut capacity, and the maximum is attained by an integer flow (integrality theorem).

## Proof

Work with net flows `g u v = -g v u ≤ cap u v` in `ℤ`. For a cut `S`, the value is
`∑_{u ∈ S, v ∉ S} g u v` (the arcs inside `S` cancel), which is at most the capacity of `S`. If the
sink is reachable from the source along arcs with `g u v < cap u v`, a shortest such path has no
repeated vertex, and pushing one unit along it gives a flow of value one more; otherwise the
reachable set is a cut whose leaving arcs are all saturated. Values are bounded, so augmenting
cannot go on forever.
-/

open Finset

namespace GraphClassics.MaxFlowMinCut

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The consecutive pairs of a list. -/
def pairs : List V → List (V × V)
  | x :: y :: l => (x, y) :: pairs (y :: l)
  | _ => []

omit [Fintype V] [DecidableEq V] in
theorem map_fst_pairs : ∀ l : List V, (pairs l).map Prod.fst = l.dropLast
  | [] => rfl
  | [_] => rfl
  | x :: y :: l => by
    simp only [pairs, List.map_cons, map_fst_pairs (y :: l), List.dropLast_cons_cons]

omit [Fintype V] [DecidableEq V] in
theorem map_snd_pairs : ∀ l : List V, (pairs l).map Prod.snd = l.tail
  | [] => rfl
  | [_] => rfl
  | x :: y :: l => by
    simp only [pairs, List.map_cons, map_snd_pairs (y :: l), List.tail_cons]

omit [Fintype V] [DecidableEq V] in
theorem rel_of_mem_pairs {r : V → V → Prop} :
    ∀ l : List V, l.IsChain r → ∀ p ∈ pairs l, r p.1 p.2
  | [], _, _, hp => by simp [pairs] at hp
  | [_], _, _, hp => by simp [pairs] at hp
  | x :: y :: l, h, p, hp => by
    rw [List.isChain_cons_cons] at h
    simp only [pairs, List.mem_cons] at hp
    rcases hp with rfl | hp
    · exact h.1
    · exact rel_of_mem_pairs (y :: l) h.2 p hp

theorem sum_count_left (P : List (V × V)) (u : V) :
    ∑ v, (P.count (u, v) : ℤ) = ((P.map Prod.fst).count u : ℤ) := by
  induction P with
  | nil => simp
  | cons p P ih =>
    simp only [List.count_cons, List.map_cons, Nat.cast_add, sum_add_distrib, ih, beq_iff_eq]
    congr 1
    obtain ⟨a, b⟩ := p
    by_cases h : a = u
    · subst h
      simp [Prod.ext_iff]
    · simp [Prod.ext_iff, h]

theorem sum_count_right (P : List (V × V)) (u : V) :
    ∑ v, (P.count (v, u) : ℤ) = ((P.map Prod.snd).count u : ℤ) := by
  induction P with
  | nil => simp
  | cons p P ih =>
    simp only [List.count_cons, List.map_cons, Nat.cast_add, sum_add_distrib, ih, beq_iff_eq]
    congr 1
    obtain ⟨a, b⟩ := p
    by_cases h : b = u
    · subst h
      simp [Prod.ext_iff]
    · simp [Prod.ext_iff, h]

omit [Fintype V] in
/-- A reflexive-transitive path can be taken without repeated vertices. -/
theorem exists_nodup_chain {r : V → V → Prop} {s t : V} (h : Relation.ReflTransGen r s t) :
    ∃ l : List V, (s :: l).IsChain r ∧ (s :: l).Nodup ∧ (s :: l).getLast? = some t := by
  refine Relation.ReflTransGen.head_induction_on h ⟨[], .singleton _, List.nodup_singleton _, rfl⟩ ?_
  intro c d hcd _ ⟨l, hl, hnd, hlast⟩
  by_cases hc : c ∈ d :: l
  · obtain ⟨a, b, hab⟩ := List.append_of_mem hc
    have hsuf : (c :: b) <:+ (d :: l) := hab ▸ List.suffix_append a (c :: b)
    refine ⟨b, hl.suffix hsuf, hnd.sublist hsuf.sublist, ?_⟩
    rw [← hlast, hab, List.getLast?_append, List.getLast?_eq_some_getLast (List.cons_ne_nil c b)]
    rfl
  · refine ⟨d :: l, List.IsChain.cons_cons hcd hl, List.nodup_cons.mpr ⟨hc, hnd⟩, ?_⟩
    rw [List.getLast?_cons_cons, hlast]

/-- A net flow: antisymmetric, below capacity, conserved away from `s` and `t`. -/
def IsNetFlow (cap : V → V → ℕ) (s t : V) (g : V → V → ℤ) : Prop :=
  (∀ u v, g u v = -g v u) ∧ (∀ u v, g u v ≤ cap u v) ∧ ∀ u, u ≠ s → u ≠ t → ∑ v, g u v = 0

/-- The capacity of the arcs leaving `S`. -/
def cutCap (cap : V → V → ℕ) (S : Finset V) : ℤ := ∑ u ∈ S, ∑ v ∈ Sᶜ, (cap u v : ℤ)

/-- For a cut, the net flow out of `s` equals the net flow across the cut. -/
theorem value_eq_across {cap : V → V → ℕ} {s t : V} {g : V → V → ℤ} (hg : IsNetFlow cap s t g)
    {S : Finset V} (hs : s ∈ S) (ht : t ∉ S) :
    ∑ v, g s v = ∑ u ∈ S, ∑ v ∈ Sᶜ, g u v := by
  have h1 : ∑ u ∈ S, ∑ v, g u v = ∑ v, g s v := by
    refine sum_eq_single_of_mem s hs fun u hu hus => hg.2.2 u hus ?_
    rintro rfl
    exact ht hu
  have h2 : ∑ u ∈ S, ∑ v ∈ S, g u v = 0 := by
    have h3 : ∑ u ∈ S, ∑ v ∈ S, g u v = -∑ u ∈ S, ∑ v ∈ S, g u v := by
      conv_lhs => rw [sum_comm]
      rw [← sum_neg_distrib]
      refine sum_congr rfl fun u _ => ?_
      rw [← sum_neg_distrib]
      exact sum_congr rfl fun v _ => hg.1 v u
    omega
  rw [← h1]
  have : ∀ u, ∑ v, g u v = ∑ v ∈ S, g u v + ∑ v ∈ Sᶜ, g u v := fun u =>
    (sum_add_sum_compl S _).symm
  simp only [this, sum_add_distrib, h2, zero_add]

/-- **Weak duality** for net flows. -/
theorem value_le_cutCap {cap : V → V → ℕ} {s t : V} {g : V → V → ℤ} (hg : IsNetFlow cap s t g)
    {S : Finset V} (hs : s ∈ S) (ht : t ∉ S) : ∑ v, g s v ≤ cutCap cap S := by
  rw [value_eq_across hg hs ht, cutCap]
  exact sum_le_sum fun u _ => sum_le_sum fun v _ => hg.2.1 u v

/-- Augmenting along a path without repeated vertices raises the value by one. -/
theorem augment {cap : V → V → ℕ} {s t : V} (hst : s ≠ t) {g : V → V → ℤ}
    (hg : IsNetFlow cap s t g) {l : List V} (hl : (s :: l).IsChain (fun u v => g u v < cap u v))
    (hnd : (s :: l).Nodup) (hlast : (s :: l).getLast? = some t) :
    ∃ g', IsNetFlow cap s t g' ∧ ∑ v, g' s v = ∑ v, g s v + 1 := by
  have hfst : ((pairs (s :: l)).map Prod.fst).Nodup := by
    rw [map_fst_pairs]
    exact hnd.sublist (List.dropLast_sublist _)
  have hPnd : (pairs (s :: l)).Nodup := hfst.of_map _
  have hres : ∀ p ∈ pairs (s :: l), g p.1 p.2 < cap p.1 p.2 := rel_of_mem_pairs _ hl
  have hl0 : l ≠ [] := by
    rintro rfl
    simp only [List.getLast?_singleton, Option.some.injEq] at hlast
    exact hst hlast
  have hsl : s ∉ l := (List.nodup_cons.mp hnd).1
  have hwlast : (s :: l).getLast (List.cons_ne_nil _ _) = t := by
    rw [List.getLast?_eq_some_getLast (List.cons_ne_nil _ _)] at hlast
    exact Option.some.inj hlast
  -- out-count minus in-count of a vertex along the path
  have hdiff : ∀ u, ∑ v, ((pairs (s :: l)).count (u, v) : ℤ) -
      ∑ v, ((pairs (s :: l)).count (v, u) : ℤ) =
      ((s :: l).dropLast.count u : ℤ) - (l.count u : ℤ) := fun u => by
    rw [sum_count_left, sum_count_right, map_fst_pairs, map_snd_pairs, List.tail_cons]
  have hc1 : ∀ u v, ((pairs (s :: l)).count (u, v) : ℤ) ≤ 1 := fun u v => by
    exact_mod_cast List.nodup_iff_count_le_one.mp hPnd (u, v)
  have hcres : ∀ u v, (pairs (s :: l)).count (u, v) ≠ 0 → g u v < cap u v := fun u v h =>
    hres _ (List.count_pos_iff.mp (Nat.pos_of_ne_zero h))
  refine ⟨fun u v => g u v + (pairs (s :: l)).count (u, v) - (pairs (s :: l)).count (v, u),
    ⟨fun u v => ?_, fun u v => ?_, fun u hus hut => ?_⟩, ?_⟩
  · show g u v + _ - _ = -(g v u + _ - _)
    rw [hg.1 u v]
    ring
  · show g u v + _ - _ ≤ _
    have h1 := hc1 u v
    have h2 : (0 : ℤ) ≤ (pairs (s :: l)).count (v, u) := Nat.cast_nonneg _
    by_cases h : (pairs (s :: l)).count (u, v) = 0
    · have := hg.2.1 u v
      rw [h, Nat.cast_zero]
      omega
    · have := hcres u v h
      omega
  · -- conservation at an inner vertex
    show ∑ v, (g u v + _ - _) = 0
    rw [sum_sub_distrib, sum_add_distrib, hg.2.2 u hus hut, zero_add, hdiff]
    have h1 : (s :: l).count u = l.count u := by
      rw [List.count_cons]
      simp [hus.symm]
    have h2 : (s :: l).dropLast.count u = (s :: l).count u := by
      conv_rhs => rw [← List.dropLast_append_getLast (List.cons_ne_nil s l)]
      rw [List.count_append, hwlast, List.count_singleton]
      simp [hut.symm]
    rw [h2, h1, sub_self]
  · -- the value goes up by one
    show ∑ v, (g s v + _ - _) = _
    rw [sum_sub_distrib, sum_add_distrib, add_sub_assoc, hdiff]
    have h1 : l.count s = 0 := List.count_eq_zero_of_not_mem hsl
    have h2 : (s :: l).dropLast.count s = 1 := by
      obtain ⟨x, l', rfl⟩ := List.exists_cons_of_ne_nil hl0
      rw [List.dropLast_cons_cons, List.count_cons_self]
      have : s ∉ (x :: l').dropLast := fun h => hsl (List.dropLast_subset _ h)
      rw [List.count_eq_zero_of_not_mem this]
    rw [h1, h2]
    push_cast
    ring

/-- **Max-flow min-cut for net flows**: some net flow has value equal to some cut's capacity. -/
theorem exists_netFlow_eq_cutCap (cap : V → V → ℕ) {s t : V} (hst : s ≠ t) :
    ∃ g, IsNetFlow cap s t g ∧ ∃ S : Finset V, s ∈ S ∧ t ∉ S ∧ ∑ v, g s v = cutCap cap S := by
  classical
  by_contra hno
  push Not at hno
  -- every flow can be augmented
  have hstep : ∀ g, IsNetFlow cap s t g → ∃ g', IsNetFlow cap s t g' ∧
      ∑ v, g' s v = ∑ v, g s v + 1 := by
    intro g hg
    by_cases hreach : Relation.ReflTransGen (fun u v => g u v < cap u v) s t
    · obtain ⟨l, hl, hnd, hlast⟩ := exists_nodup_chain hreach
      exact augment hst hg hl hnd hlast
    · exfalso
      set R := univ.filter fun v => Relation.ReflTransGen (fun u v => g u v < cap u v) s v
      have hsR : s ∈ R := mem_filter.mpr ⟨mem_univ _, Relation.ReflTransGen.refl⟩
      have htR : t ∉ R := fun h => hreach (mem_filter.mp h).2
      refine hno g hg R hsR htR ?_
      rw [value_eq_across hg hsR htR, cutCap]
      refine sum_congr rfl fun u hu => sum_congr rfl fun v hv => le_antisymm (hg.2.1 u v) ?_
      by_contra hlt
      push Not at hlt
      rw [mem_compl, mem_filter] at hv
      exact hv ⟨mem_univ _, (mem_filter.mp hu).2.tail hlt⟩
  have hzero : IsNetFlow cap s t fun _ _ => 0 :=
    ⟨fun _ _ => by simp, fun _ _ => by positivity, fun _ _ _ => by simp⟩
  have hgrow : ∀ n : ℕ, ∃ g, IsNetFlow cap s t g ∧ (n : ℤ) ≤ ∑ v, g s v := by
    intro n
    induction n with
    | zero => exact ⟨_, hzero, by simp⟩
    | succ n ih =>
      obtain ⟨g, hg, hn⟩ := ih
      obtain ⟨g', hg', hv⟩ := hstep g hg
      exact ⟨g', hg', by push_cast; omega⟩
  obtain ⟨g, hg, hn⟩ := hgrow ((cutCap cap {s}).toNat + 1)
  have hle := value_le_cutCap hg (mem_singleton_self s) (by simpa using hst.symm)
  have := Int.self_le_toNat (cutCap cap {s})
  push_cast at hn
  omega

/-- A flow with values in `ℕ`: below capacity and conserved away from `s` and `t`. -/
def IsFlow (cap : V → V → ℕ) (s t : V) (f : V → V → ℕ) : Prop :=
  (∀ u v, f u v ≤ cap u v) ∧ ∀ u, u ≠ s → u ≠ t → ∑ v, f u v = ∑ v, f v u

/-- The value of a flow: what leaves `s` minus what enters it. -/
def natValue (f : V → V → ℕ) (s : V) : ℤ := ∑ v, (f s v : ℤ) - ∑ v, (f v s : ℤ)

/-- **Weak duality**: the value of any flow is at most the capacity of any cut. -/
theorem natValue_le_cutCap {cap : V → V → ℕ} {s t : V} {f : V → V → ℕ} (hf : IsFlow cap s t f)
    {S : Finset V} (hs : s ∈ S) (ht : t ∉ S) : natValue f s ≤ cutCap cap S := by
  have hg : IsNetFlow cap s t fun u v => (f u v : ℤ) - f v u := by
    refine ⟨fun u v => by ring, fun u v => ?_, fun u hus hut => ?_⟩
    · have := hf.1 u v
      have : (0 : ℤ) ≤ f v u := by positivity
      push_cast
      omega
    · rw [sum_sub_distrib, sub_eq_zero, ← Nat.cast_sum, ← Nat.cast_sum, hf.2 u hus hut]
  have := value_le_cutCap hg hs ht
  rwa [sum_sub_distrib] at this

/-- **The max-flow min-cut theorem** (Ford–Fulkerson), with integrality: for `s ≠ t` there is an
`ℕ`-valued flow and a cut with equal value and capacity, and no flow exceeds any cut. -/
theorem max_flow_min_cut (cap : V → V → ℕ) {s t : V} (hst : s ≠ t) :
    (∃ f, IsFlow cap s t f ∧ ∃ S : Finset V, s ∈ S ∧ t ∉ S ∧ natValue f s = cutCap cap S) ∧
      ∀ f, IsFlow cap s t f → ∀ S : Finset V, s ∈ S → t ∉ S → natValue f s ≤ cutCap cap S := by
  refine ⟨?_, fun f hf S hs ht => natValue_le_cutCap hf hs ht⟩
  obtain ⟨g, hg, S, hs, ht, heq⟩ := exists_netFlow_eq_cutCap cap hst
  have hnet : ∀ u v, ((g u v).toNat : ℤ) - ((g v u).toNat : ℤ) = g u v := fun u v => by
    rw [hg.1 v u]
    exact Int.toNat_sub_toNat_neg _
  refine ⟨fun u v => (g u v).toNat, ⟨fun u v => ?_, fun u hus hut => ?_⟩, S, hs, ht, ?_⟩
  · show (g u v).toNat ≤ cap u v
    exact Int.toNat_le.mpr (hg.2.1 u v)
  · show ∑ v, (g u v).toNat = ∑ v, (g v u).toNat
    have h : ∑ v, ((g u v).toNat : ℤ) - ∑ v, ((g v u).toNat : ℤ) = 0 := by
      rw [← sum_sub_distrib, ← hg.2.2 u hus hut]
      exact sum_congr rfl fun v _ => hnet u v
    rw [sub_eq_zero, ← Nat.cast_sum, ← Nat.cast_sum] at h
    exact_mod_cast h
  · rw [natValue, ← heq, ← sum_sub_distrib]
    exact sum_congr rfl fun v _ => hnet s v

/-- Example: two disjoint unit paths `0 → 1 → 3` and `0 → 2 → 3` carry a flow of value 2, which
equals the capacity of the cut `{0}`. -/
theorem two_paths_example :
    let cap : Fin 4 → Fin 4 → ℕ := fun u v =>
      if (u, v) = (0, 1) ∨ (u, v) = (1, 3) ∨ (u, v) = (0, 2) ∨ (u, v) = (2, 3) then 1 else 0
    IsFlow cap 0 3 cap ∧ natValue cap 0 = 2 ∧ cutCap cap {0} = 2 := by
  refine ⟨⟨fun _ _ => le_rfl, ?_⟩, by decide, by decide⟩
  decide

/-- Control: without conservation the bound fails. With one unit of capacity on `0 → 1` and none on
`1 → 2`, sending one unit `0 → 1` has value 1 > 0 = the capacity of the cut `{0, 1}`. -/
theorem conservation_control :
    let cap : Fin 3 → Fin 3 → ℕ := fun u v => if (u, v) = (0, 1) then 1 else 0
    natValue cap 0 = 1 ∧ cutCap cap {0, 1} = 0 ∧
      ¬ (∑ v, cap 1 v = ∑ v, cap v 1) := by
  decide

end GraphClassics.MaxFlowMinCut
