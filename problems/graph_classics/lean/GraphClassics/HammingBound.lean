import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Action.Defs

/-!
# The Hamming (sphere-packing) and Gilbert–Varshamov bounds

Words are functions `ι → A` over a finite alphabet `A` of size `q`, with `n = |ι|` positions, and
`dist x y = #{i | x i ≠ y i}` (the same formula as Mathlib's `hammingDist`, restated here so that
this file does not import Mathlib's analysis library). `V(n, r) = ∑_{i ≤ r} C(n, i) (q - 1)^i`.

* `card_ball`: every Hamming ball of radius `r` has exactly `V(n, r)` words.
* `card_mul_vol_le_of_two_mul_add_one_le_dist` (**Hamming 1950**): a code with minimum distance
  `≥ 2t + 1` has `|C| · V(n, t) ≤ qⁿ`.
* `exists_code_card_mul_vol_ge` (**Gilbert 1952, Varshamov 1957**): for `d ≥ 1` some code with
  minimum distance `≥ d` has `|C| · V(n, d - 1) ≥ qⁿ`.

## Proof

Words at distance exactly `i` from `x` are counted by their set of differing positions (`C(n, i)`
choices) and the letters there (`q - 1` each). Balls of radius `t` around codewords at distance
`≥ 2t + 1` are disjoint. A code of largest size with minimum distance `≥ d` has its radius-`(d-1)`
balls covering every word.
-/

open Finset

namespace GraphClassics.Hamming

variable {ι A : Type*} [Fintype ι] [DecidableEq ι] [Fintype A] [DecidableEq A]

/-- Hamming distance (the same formula as Mathlib's `hammingDist`). -/
def dist (x y : ι → A) : ℕ := #(univ.filter fun i => x i ≠ y i)

omit [DecidableEq ι] [Fintype A] in
lemma dist_comm (x y : ι → A) : dist x y = dist y x := by
  simp only [dist, ne_comm]

omit [Fintype A] in
lemma dist_triangle (x y z : ι → A) : dist x z ≤ dist x y + dist y z := by
  refine (card_le_card fun i hi => ?_).trans (card_union_le _ _)
  simp only [mem_filter, mem_univ, true_and, mem_union] at hi ⊢
  by_contra h
  push Not at h
  exact hi (h.1.trans h.2)

/-- The volume `V(n, r) = ∑_{i ≤ r} C(n, i) (q - 1)^i`. -/
def vol (n q r : ℕ) : ℕ := ∑ i ∈ range (r + 1), n.choose i * (q - 1) ^ i

/-- The Hamming ball. -/
def ball (x : ι → A) (r : ℕ) : Finset (ι → A) := univ.filter fun y => dist x y ≤ r

lemma card_sphere (x : ι → A) (i : ℕ) :
    #(univ.filter fun y => dist x y = i) =
      (Fintype.card ι).choose i * (Fintype.card A - 1) ^ i := by
  let diff : (ι → A) → Finset ι := fun y => univ.filter fun j => x j ≠ y j
  have hmaps : ∀ y ∈ univ.filter (fun y => dist x y = i),
      diff y ∈ powersetCard i (univ : Finset ι) := by
    intro y hy
    simp only [mem_filter, mem_univ, true_and] at hy
    exact mem_powersetCard.2 ⟨subset_univ _, hy⟩
  rw [card_eq_sum_card_fiberwise hmaps]
  have hfiber : ∀ S ∈ powersetCard i (univ : Finset ι),
      #((univ.filter fun y => dist x y = i).filter fun y => diff y = S) =
        (Fintype.card A - 1) ^ i := by
    intro S hS
    obtain ⟨-, hSi⟩ := mem_powersetCard.1 hS
    have : ((univ.filter fun y => dist x y = i).filter fun y => diff y = S) =
        Fintype.piFinset fun j => if j ∈ S then univ.erase (x j) else {x j} := by
      ext y
      simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
      constructor
      · rintro ⟨-, hy⟩ j
        have hj : x j ≠ y j ↔ j ∈ S := by rw [← hy]; simp [diff]
        split_ifs with hjS
        · exact mem_erase.2 ⟨fun h => hj.2 hjS h.symm, mem_univ _⟩
        · exact mem_singleton.2 (not_not.1 fun h => hjS (hj.1 (Ne.symm h)))
      · intro hy
        have hS' : diff y = S := by
          ext j
          have := hy j
          simp only [diff, mem_filter, mem_univ, true_and]
          split_ifs at this with hjS
          · exact ⟨fun _ => hjS, fun _ h => (mem_erase.1 this).1 h.symm⟩
          · exact ⟨fun h => absurd (mem_singleton.1 this).symm h, fun h => absurd h hjS⟩
        refine ⟨?_, hS'⟩
        show #(diff y) = i
        rw [hS', hSi]
    rw [this, Fintype.card_piFinset]
    have hc : ∀ j, #(if j ∈ S then univ.erase (x j) else {x j}) =
        if j ∈ S then Fintype.card A - 1 else 1 := by
      intro j
      split_ifs
      · rw [card_erase_of_mem (mem_univ _), card_univ]
      · rfl
    rw [prod_congr rfl fun j _ => hc j, prod_ite_mem, univ_inter, prod_const, hSi]
  rw [sum_congr rfl hfiber, sum_const, card_powersetCard, card_univ, smul_eq_mul]

lemma card_ball (x : ι → A) (r : ℕ) : #(ball x r) = vol (Fintype.card ι) (Fintype.card A) r := by
  have hmaps : ∀ y ∈ ball x r, dist x y ∈ range (r + 1) := fun y hy => by
    simp only [ball, mem_filter, mem_univ, true_and] at hy
    exact mem_range.2 (by omega)
  rw [card_eq_sum_card_fiberwise hmaps, vol]
  refine sum_congr rfl fun i hi => ?_
  rw [← card_sphere x i]
  congr 1
  ext y
  simp only [ball, mem_filter, mem_univ, true_and]
  constructor
  · exact fun h => h.2
  · intro h
    exact ⟨by rw [h]; exact Nat.lt_succ_iff.1 (mem_range.1 hi), h⟩

end GraphClassics.Hamming

open GraphClassics.Hamming in
/-- **Hamming bound**: a code with minimum distance at least `2t + 1` has `|C| · V(n, t) ≤ qⁿ`. -/
theorem card_mul_vol_le_of_two_mul_add_one_le_dist {ι A : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype A] [DecidableEq A] (C : Finset (ι → A)) (t : ℕ)
    (hC : ∀ c ∈ C, ∀ c' ∈ C, c ≠ c' → 2 * t + 1 ≤ dist c c') :
    #C * vol (Fintype.card ι) (Fintype.card A) t ≤ Fintype.card A ^ Fintype.card ι := by
  have hdisj : (C : Set (ι → A)).PairwiseDisjoint fun c => ball c t := by
    intro c hc c' hc' hcc'
    refine disjoint_left.2 fun y hy hy' => ?_
    simp only [ball, mem_filter, mem_univ, true_and] at hy hy'
    have := hC c hc c' hc' hcc'
    have := dist_triangle c y c'
    rw [dist_comm y c'] at this
    omega
  have := card_le_univ (C.biUnion fun c => ball c t)
  rw [card_biUnion hdisj, sum_congr rfl fun c _ => card_ball c t, sum_const, smul_eq_mul,
    Fintype.card_fun] at this
  exact this

open GraphClassics.Hamming in
/-- **Gilbert–Varshamov bound**: for `d ≥ 1` there is a code with minimum distance at least `d` and
`|C| · V(n, d - 1) ≥ qⁿ`. -/
theorem exists_code_card_mul_vol_ge {ι A : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype A] [DecidableEq A] (d : ℕ) (hd : 1 ≤ d) :
    ∃ C : Finset (ι → A), (∀ c ∈ C, ∀ c' ∈ C, c ≠ c' → d ≤ dist c c') ∧
      Fintype.card A ^ Fintype.card ι ≤ #C * vol (Fintype.card ι) (Fintype.card A) (d - 1) := by
  let P : Finset (ι → A) → Prop := fun C => ∀ c ∈ C, ∀ c' ∈ C, c ≠ c' → d ≤ dist c c'
  obtain ⟨C, hCmem, hCmax⟩ := exists_max_image ((univ : Finset (ι → A)).powerset.filter P) card
    ⟨∅, mem_filter.2 ⟨empty_mem_powerset _, by simp [P]⟩⟩
  have hC : P C := (mem_filter.1 hCmem).2
  refine ⟨C, hC, ?_⟩
  -- the balls of radius `d - 1` cover every word
  have hcover : (univ : Finset (ι → A)) ⊆ C.biUnion fun c => ball c (d - 1) := by
    intro y _
    by_contra hy
    simp only [mem_biUnion, ball, mem_filter, mem_univ, true_and, not_exists, not_and,
      not_le] at hy
    have hyC : y ∉ C := fun h => by
      have := hy y h
      simp [dist] at this
    have hP : P (insert y C) := by
      intro c hc c' hc' hcc'
      rcases mem_insert.1 hc with h1 | h1 <;> rcases mem_insert.1 hc' with h2 | h2
      · exact absurd (h1.trans h2.symm) hcc'
      · rw [h1, dist_comm]; have := hy c' h2; omega
      · rw [h2]; have := hy c h1; omega
      · exact hC c h1 c' h2 hcc'
    have := hCmax (insert y C) (mem_filter.2 ⟨mem_powerset.2 (subset_univ _), hP⟩)
    rw [card_insert_of_notMem hyC] at this
    omega
  have := (card_le_card hcover).trans card_biUnion_le
  rw [card_univ, Fintype.card_fun, sum_congr rfl fun c _ => card_ball c (d - 1), sum_const,
    smul_eq_mul] at this
  exact this

open GraphClassics.Hamming in
/-- **Singleton bound**: a code of length `n` with minimum distance at least `d ≥ 1` has at most
`q ^ (n - d + 1)` words. -/
theorem card_le_pow_of_le_dist {ι A : Type*} [Fintype ι] [DecidableEq ι] [Fintype A]
    [DecidableEq A] (C : Finset (ι → A)) (d : ℕ) (hd : 1 ≤ d) (hdn : d ≤ Fintype.card ι)
    (hC : ∀ c ∈ C, ∀ c' ∈ C, c ≠ c' → d ≤ dist c c') :
    #C ≤ Fintype.card A ^ (Fintype.card ι - d + 1) := by
  obtain ⟨T, -, hT⟩ := exists_subset_card_eq (s := (univ : Finset ι))
    (n := Fintype.card ι - d + 1) (by rw [card_univ]; omega)
  have hinj : Set.InjOn (fun c : ι → A => fun j : T => c j) C := by
    intro c hc c' hc' hcc'
    by_contra hne
    have h1 := hC c hc c' hc' hne
    have h2 : dist c c' ≤ #(univ \ T) := card_le_card fun j hj => by
      simp only [mem_filter, mem_univ, true_and] at hj
      refine mem_sdiff.2 ⟨mem_univ _, fun hjT => hj ?_⟩
      exact congrFun hcc' ⟨j, hjT⟩
    rw [card_sdiff_of_subset (subset_univ _), card_univ, hT] at h2
    omega
  have := card_le_card_of_injOn _ (fun c _ => mem_univ _) hinj
  rwa [card_univ, Fintype.card_fun, Fintype.card_coe, hT] at this
