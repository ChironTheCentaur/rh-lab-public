import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Data.Finset.Card

/-!
# The Gallai–Milgram theorem

The vertices of a finite digraph can be covered by at most `α` vertex-disjoint directed paths,
where `α` is the independence number of the underlying graph (Gallai–Milgram 1960):
`exists_pathCover_of_forall_lt_card`, and with Mathlib's `indepNum` in
`exists_pathCover_card_le_indepNum`.

A cover by disjoint paths is given by a successor map `s : V → Option V` that follows arcs,
is injective where defined, and strictly increases some rank function `h` (so it has no cycles).
Its paths end at the vertices with `s v = none`, so their number is the number of such ends.

## Proof

The key lemma (`exists_fewer`): a path cover of `U` with more than `α` ends can be replaced by
one whose ends form a set one smaller, contained in the old ends. Two ends are joined by an arc
`v → w`. If `w` is alone on its path, hang it after `v`. Otherwise delete `w`, making its
predecessor `w'` an end, and apply induction to `U \ {w}`. In the cover found there, `w'` or `v`
is still an end (otherwise the new ends would be two fewer); hang `w` after it.
-/

namespace GraphClassics.GallaiMilgram

open Finset

variable {V : Type*} [DecidableEq V] (R : V → V → Prop)

/-- `s` is a cover of `U` by disjoint `R`-paths, with rank function `h`. -/
def PP (U : Finset V) (s : V → Option V) (h : V → ℕ) : Prop :=
  (∀ v w, s v = some w → v ∈ U ∧ w ∈ U ∧ R v w) ∧
  (∀ v v' w, s v = some w → s v' = some w → v = v') ∧
  (∀ v w, s v = some w → h v < h w)

/-- The ends of the paths. -/
def ends (U : Finset V) (s : V → Option V) : Finset V := U.filter fun v => s v = none

variable {R}

omit [DecidableEq V] in
lemma ends_subset {U : Finset V} {s : V → Option V} : ends U s ⊆ U := filter_subset _ _

/-- Hang a new vertex `w` after the end `t`. -/
lemma append {U : Finset V} {s : V → Option V} {h : V → ℕ} (hp : PP R U s h) {t w : V}
    (ht : t ∈ ends U s) (hw : w ∉ U) (htw : R t w) :
    PP R (insert w U) (Function.update s t (some w)) (Function.update h w (h t + 1)) ∧
      ends (insert w U) (Function.update s t (some w)) = insert w ((ends U s).erase t) := by
  have htU : t ∈ U := ends_subset ht
  have htw' : t ≠ w := fun h => hw (h ▸ htU)
  have hsw : s w = none := by
    cases hs : s w with
    | none => rfl
    | some y => exact absurd (hp.1 w y hs).1 hw
  have nw : ∀ x, s x ≠ some w := fun x hx => hw (hp.1 x w hx).2.1
  refine ⟨⟨fun x y hxy => ?_, fun x x' y hx hx' => ?_, fun x y hxy => ?_⟩, ?_⟩
  · by_cases hxt : x = t
    · subst hxt
      rw [Function.update_self, Option.some.injEq] at hxy
      subst hxy
      exact ⟨mem_insert_of_mem htU, mem_insert_self _ _, htw⟩
    · rw [Function.update_of_ne hxt] at hxy
      obtain ⟨h1, h2, h3⟩ := hp.1 x y hxy
      exact ⟨mem_insert_of_mem h1, mem_insert_of_mem h2, h3⟩
  · by_cases hxt : x = t <;> by_cases hx't : x' = t
    · rw [hxt, hx't]
    · rw [hxt, Function.update_self, Option.some.injEq] at hx
      rw [Function.update_of_ne hx't, ← hx] at hx'
      exact absurd hx' (nw x')
    · rw [hx't, Function.update_self, Option.some.injEq] at hx'
      rw [Function.update_of_ne hxt, ← hx'] at hx
      exact absurd hx (nw x)
    · rw [Function.update_of_ne hxt] at hx
      rw [Function.update_of_ne hx't] at hx'
      exact hp.2.1 x x' y hx hx'
  · by_cases hxt : x = t
    · subst hxt
      rw [Function.update_self, Option.some.injEq] at hxy
      subst hxy
      rw [Function.update_self, Function.update_of_ne htw']
      omega
    · rw [Function.update_of_ne hxt] at hxy
      obtain ⟨h1, h2, -⟩ := hp.1 x y hxy
      rw [Function.update_of_ne (by rintro rfl; exact hw h1),
        Function.update_of_ne (by rintro rfl; exact hw h2)]
      exact hp.2.2 x y hxy
  · ext u
    simp only [ends, mem_filter, mem_insert, mem_erase]
    by_cases huw : u = w
    · subst huw
      rw [Function.update_of_ne (Ne.symm htw'), hsw]
      simp
    · by_cases hut : u = t
      · subst hut
        simp [huw]
      · rw [Function.update_of_ne hut]
        simp [huw, hut]

/-- Delete the last vertex `w` of a path whose predecessor is `w'`. -/
lemma remove {U : Finset V} {s : V → Option V} {h : V → ℕ} (hp : PP R U s h) {w w' : V}
    (hsw : s w = none) (hw' : s w' = some w) :
    PP R (U.erase w) (Function.update s w' none) h ∧
      ends (U.erase w) (Function.update s w' none) = insert w' ((ends U s).erase w) := by
  have hww' : w' ≠ w := fun h => by rw [h, hsw] at hw'; cases hw'
  refine ⟨⟨fun x y hxy => ?_, fun x x' y hx hx' => ?_, fun x y hxy => ?_⟩, ?_⟩
  · by_cases hxw' : x = w'
    · subst hxw'; simp at hxy
    · rw [Function.update_of_ne hxw'] at hxy
      obtain ⟨h1, h2, h3⟩ := hp.1 x y hxy
      have hxw : x ≠ w := fun h => by rw [h, hsw] at hxy; cases hxy
      have hyw : y ≠ w := fun h => hxw' (hp.2.1 x w' w (h ▸ hxy) hw')
      exact ⟨mem_erase.mpr ⟨hxw, h1⟩, mem_erase.mpr ⟨hyw, h2⟩, h3⟩
  · by_cases hxw : x = w'
    · subst hxw; simp at hx
    · by_cases hx'w : x' = w'
      · subst hx'w; simp at hx'
      · rw [Function.update_of_ne hxw] at hx
        rw [Function.update_of_ne hx'w] at hx'
        exact hp.2.1 x x' y hx hx'
  · by_cases hxw : x = w'
    · subst hxw; simp at hxy
    · rw [Function.update_of_ne hxw] at hxy
      exact hp.2.2 x y hxy
  · ext u
    simp only [ends, mem_filter, mem_insert, mem_erase]
    by_cases huw : u = w'
    · subst huw
      simp [hww', (hp.1 u w hw').1]
    · rw [Function.update_of_ne huw]
      simp only [huw, false_or]
      tauto

/-- Delete a vertex `w` that is alone on its path. -/
lemma remove_single {U : Finset V} {s : V → Option V} {h : V → ℕ} (hp : PP R U s h) {w : V}
    (hsw : s w = none) (hpred : ∀ x, s x ≠ some w) :
    PP R (U.erase w) s h ∧ ends (U.erase w) s = (ends U s).erase w := by
  refine ⟨⟨fun x y hxy => ?_, hp.2.1, hp.2.2⟩, ?_⟩
  · obtain ⟨h1, h2, h3⟩ := hp.1 x y hxy
    have hxw : x ≠ w := fun h => by rw [h, hsw] at hxy; cases hxy
    have hyw : y ≠ w := fun h => hpred x (h ▸ hxy)
    exact ⟨mem_erase.mpr ⟨hxw, h1⟩, mem_erase.mpr ⟨hyw, h2⟩, h3⟩
  · ext u
    simp only [ends, mem_filter, mem_erase]
    tauto

/-- **Key lemma**: a path cover with more than `a` ends, where every set of more than `a`
vertices contains an arc, can be improved to one whose ends are one fewer, among the old ends. -/
lemma exists_fewer (a : ℕ) : ∀ (n : ℕ) (U : Finset V), #U = n →
    (∀ S ⊆ U, a < #S → ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ R x y) →
    ∀ s h, PP R U s h → a < #(ends U s) →
    ∃ s' h', PP R U s' h' ∧ ends U s' ⊆ ends U s ∧ #(ends U s') + 1 = #(ends U s) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro U hU hind s h hp hlt
  obtain ⟨v, hv, w, hw, hvw, hR⟩ := hind (ends U s) ends_subset hlt
  have hwU : w ∈ U := ends_subset hw
  have hsw : s w = none := (mem_filter.mp hw).2
  have hUw : insert w (U.erase w) = U := insert_erase hwU
  by_cases hpred : ∀ x, s x ≠ some w
  · -- `w` is alone: hang it after `v`
    obtain ⟨hp1, he1⟩ := remove_single hp hsw hpred
    have hv1 : v ∈ ends (U.erase w) s := by rw [he1]; exact mem_erase.mpr ⟨hvw, hv⟩
    obtain ⟨hp2, he2⟩ := append hp1 hv1 (notMem_erase w U) hR
    rw [hUw] at hp2 he2
    refine ⟨_, _, hp2, ?_, ?_⟩
    · rw [he2, he1]
      intro u hu
      rcases mem_insert.mp hu with rfl | hu
      · exact hw
      · exact mem_of_mem_erase (mem_of_mem_erase hu)
    · rw [he2, he1, card_insert_of_notMem (fun h => by simp at h),
        card_erase_of_mem (mem_erase.mpr ⟨hvw, hv⟩), card_erase_of_mem hw]
      have : 1 < #(ends U s) := one_lt_card.mpr ⟨v, hv, w, hw, hvw⟩
      omega
  · push Not at hpred
    obtain ⟨w', hw'⟩ := hpred
    obtain ⟨hp1, he1⟩ := remove hp hsw hw'
    have hw'w : w' ≠ w := fun h => by rw [h, hsw] at hw'; cases hw'
    have hw'e : w' ∉ ends U s := fun h => by
      rw [ends, mem_filter, hw'] at h; cases h.2
    have hcard1 : #(ends (U.erase w) (Function.update s w' none)) = #(ends U s) := by
      rw [he1, card_insert_of_notMem (fun h => hw'e (mem_of_mem_erase h)), card_erase_of_mem hw]
      have : 0 < #(ends U s) := card_pos.mpr ⟨v, hv⟩
      omega
    obtain ⟨s₂, h₂, hp2, hsub2, hcard2⟩ := ih (n - 1) (by have := card_pos.mpr ⟨w, hwU⟩; omega)
      (U.erase w) (by rw [card_erase_of_mem hwU, hU])
      (fun S hS hS' => hind S (hS.trans (erase_subset _ _)) hS') _ _ hp1 (by rw [hcard1]; exact hlt)
    rw [he1] at hsub2
    have hR' : R w' w := (hp.1 w' w hw').2.2
    -- hang `w` after a surviving end `t` with an arc `t → w`
    have finish : ∀ t ∈ ends (U.erase w) s₂, R t w → (t = w' ∨ w' ∉ ends (U.erase w) s₂) →
        ∃ s' h', PP R U s' h' ∧ ends U s' ⊆ ends U s ∧ #(ends U s') + 1 = #(ends U s) := by
      intro t ht htw hcase
      obtain ⟨hp3, he3⟩ := append hp2 ht (notMem_erase w U) htw
      rw [hUw] at hp3 he3
      refine ⟨_, _, hp3, ?_, ?_⟩
      · rw [he3]
        intro u hu
        rcases mem_insert.mp hu with rfl | hu
        · exact hw
        · obtain ⟨hut, hu2⟩ := mem_erase.mp hu
          rcases mem_insert.mp (hsub2 hu2) with rfl | hu3
          · rcases hcase with rfl | hcase
            · exact absurd rfl hut
            · exact absurd hu2 hcase
          · exact mem_of_mem_erase hu3
      · rw [he3, card_insert_of_notMem (fun h => by
            have := ends_subset (mem_of_mem_erase h); simp at this),
          card_erase_of_mem ht]
        have : 0 < #(ends (U.erase w) s₂) := card_pos.mpr ⟨t, ht⟩
        omega
    by_cases hw'2 : w' ∈ ends (U.erase w) s₂
    · exact finish w' hw'2 hR' (Or.inl rfl)
    · by_cases hv2 : v ∈ ends (U.erase w) s₂
      · exact finish v hv2 hR (Or.inr hw'2)
      · -- otherwise the new ends miss both `w'` and `v`: two fewer
        exfalso
        have hsub : ends (U.erase w) s₂ ⊆ ((ends U s).erase w).erase v := by
          intro u hu
          rcases mem_insert.mp (hsub2 hu) with rfl | hu'
          · exact absurd hu hw'2
          · exact mem_erase.mpr ⟨fun h => hv2 (h ▸ hu), hu'⟩
        have := card_le_card hsub
        rw [card_erase_of_mem (mem_erase.mpr ⟨hvw, hv⟩), card_erase_of_mem hw] at this
        have h3 : 1 < #(ends U s) := one_lt_card.mpr ⟨v, hv, w, hw, hvw⟩
        rw [hcard1] at hcard2
        omega

end GraphClassics.GallaiMilgram

open GraphClassics.GallaiMilgram Finset in
/-- **Gallai–Milgram theorem**: if every set of more than `a` vertices of a finite digraph `R`
contains an arc, the vertices can be covered by vertex-disjoint directed paths with at most `a`
paths. The cover is a successor map `s` (`s v = some w` means `w` follows `v` on its path) that
follows arcs, is injective where defined, and strictly increases a rank `h`; its paths are counted
by their last vertices, those with `s v = none`. -/
theorem exists_pathCover_of_forall_lt_card {V : Type*} [Fintype V] [DecidableEq V]
    (R : V → V → Prop) (a : ℕ) (hind : ∀ S : Finset V, a < #S → ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ R x y) :
    ∃ (s : V → Option V) (h : V → ℕ), (∀ v w, s v = some w → R v w) ∧
      (∀ v v' w, s v = some w → s v' = some w → v = v') ∧ (∀ v w, s v = some w → h v < h w) ∧
      #(univ.filter fun v => s v = none) ≤ a := by
  -- improve the trivial cover until it has at most `a` paths
  have key : ∀ m, ∀ s h, PP R univ s h → #(ends univ s) = m →
      ∃ s' h', PP R univ s' h' ∧ #(ends univ s') ≤ a := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
    intro s h hp hm
    by_cases hle : #(ends univ s) ≤ a
    · exact ⟨s, h, hp, hle⟩
    · obtain ⟨s', h', hp', -, hcard⟩ := exists_fewer a _ univ rfl
        (fun S _ hS => hind S hS) s h hp (by omega)
      exact ih _ (by omega) s' h' hp' rfl
  obtain ⟨s, h, hp, hle⟩ := key _ (fun _ => none) (fun _ => 0)
    ⟨fun _ _ h => by simp at h, fun _ _ _ h => by simp at h, fun _ _ h => by simp at h⟩ rfl
  exact ⟨s, h, fun v w hvw => (hp.1 v w hvw).2.2, hp.2.1, hp.2.2, hle⟩

open Finset in
/-- **Gallai–Milgram theorem**, with the independence number: the vertices of a finite digraph
`R` can be covered by at most `α` vertex-disjoint directed paths, where `α` is the independence
number of the underlying simple graph `SimpleGraph.fromRel R`. -/
theorem exists_pathCover_card_le_indepNum {V : Type*} [Fintype V] [DecidableEq V]
    (R : V → V → Prop) :
    ∃ (s : V → Option V) (h : V → ℕ), (∀ v w, s v = some w → R v w) ∧
      (∀ v v' w, s v = some w → s v' = some w → v = v') ∧ (∀ v w, s v = some w → h v < h w) ∧
      #(univ.filter fun v => s v = none) ≤ (SimpleGraph.fromRel R).indepNum := by
  refine exists_pathCover_of_forall_lt_card R _ fun S hS => ?_
  by_contra! hno
  have hind : (SimpleGraph.fromRel R).IsIndepSet (S : Set V) := by
    intro x hx y hy hxy hadj
    rw [SimpleGraph.fromRel_adj] at hadj
    rcases hadj.2 with h | h
    · exact hno x hx y hy hxy h
    · exact hno y hy x hx hxy.symm h
  exact absurd hind.card_le_indepNum (Nat.not_le.mpr hS)
