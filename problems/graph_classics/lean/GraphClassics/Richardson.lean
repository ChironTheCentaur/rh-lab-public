import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Ring.Parity
import Mathlib.Tactic.Push
import Mathlib.Data.Fintype.Powerset

/-!
# Richardson's theorem: digraphs without odd cycles have kernels

A **kernel** of a digraph `R` on `V` is a vertex set `K` with no arc inside it such that every
vertex outside `K` has an arc into `K`.

* `GraphClassics.Richardson.exists_isKernel` (Richardson 1953): a finite digraph in which every
  directed cycle has even length has a kernel.
* `GraphClassics.Richardson.exists_odd_cycle`: a closed directed walk of odd length contains a
  directed cycle of odd length.

A directed cycle of length `n ≥ 1` is `f : ℕ → V` with `f 0 = f n`, an arc `f i → f (i + 1)` for
each `i < n`, and `f 0, …, f (n - 1)` distinct; a loop is a cycle of length 1, so the hypothesis
excludes loops.

## Proof

A shortest odd closed walk is a cycle: a repeated vertex splits it into two closed walks whose
lengths add up to its length, one of them odd. For the kernel, work inside a vertex set `U` by
induction on `|U|`. Take `v ∈ U` reaching the fewest vertices of `U`; the set `C` of vertices it
reaches is strongly connected and has no arcs leaving it inside `U`. Every closed walk is even, so
walks from `v` to a vertex of `C` all have the same parity, and `K₀`, the vertices of `C` at even
distance, has no arc inside, while every other vertex of `C` has an arc (its first step towards
`v`) into `K₀`. Delete `K₀` and the vertices with an arc into it (all of `C` among them), take a
kernel of the rest by induction, and add `K₀`.
-/

namespace GraphClassics.Richardson

open Finset

variable {V : Type*} (R : V → V → Prop)

/-- `K` is a kernel of `R` inside `U`: no arc inside `K`, and every other vertex of `U` has an
arc into `K`. -/
def IsKernelIn (U K : Finset V) : Prop :=
  K ⊆ U ∧ (∀ x ∈ K, ∀ y ∈ K, ¬ R x y) ∧ ∀ x ∈ U, x ∉ K → ∃ y ∈ K, R x y

variable {R}

/-- **A closed walk of odd length contains a cycle of odd length.** -/
theorem exists_odd_cycle : ∀ n, Odd n → ∀ f : ℕ → V, f 0 = f n →
    (∀ i < n, R (f i) (f (i + 1))) →
    ∃ m, ∃ g : ℕ → V, Odd m ∧ g 0 = g m ∧ (∀ i < m, R (g i) (g (i + 1))) ∧
      ∀ i < m, ∀ j < m, g i = g j → i = j := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn f hf hR
    by_cases hinj : ∀ i < n, ∀ j < n, f i = f j → i = j
    · exact ⟨n, f, hn, hf, hR, hinj⟩
    push Not at hinj
    obtain ⟨i₀, hi₀, j₀, hj₀, hij₀, hne₀⟩ := hinj
    -- order the repeated pair
    obtain ⟨i, j, hij, hj, hfij⟩ : ∃ i j, i < j ∧ j < n ∧ f i = f j := by
      rcases Nat.lt_or_gt_of_ne hne₀ with h | h
      · exact ⟨i₀, j₀, h, hj₀, hij₀⟩
      · exact ⟨j₀, i₀, h, hi₀, hij₀.symm⟩
    -- the walk from `f i` to `f j`, and the walk from `f j` around to `f i`
    have hsum : (j - i) + (n - j + i) = n := by omega
    have hn' : Odd ((j - i) + (n - j + i)) := by rw [hsum]; exact hn
    by_cases hodd : Odd (j - i)
    · refine ih (j - i) (by omega) hodd (fun t => f (i + t)) ?_ fun t ht => ?_
      · simp only [Nat.add_zero, Nat.add_sub_cancel' hij.le, hfij]
      · have := hR (i + t) (by omega)
        rwa [Nat.add_assoc] at this
    · have hodd' : Odd (n - j + i) := by
        rw [Nat.not_odd_iff_even] at hodd
        exact (Nat.odd_add'.mp hn').mpr hodd
      refine ih (n - j + i) (by omega) hodd'
        (fun t => if t ≤ n - j then f (j + t) else f (t - (n - j))) ?_ fun t ht => ?_
      · show (if 0 ≤ n - j then f (j + 0) else f (0 - (n - j))) =
          (if n - j + i ≤ n - j then f (j + (n - j + i)) else f (n - j + i - (n - j)))
        rw [ite_eq_left (Nat.zero_le _), Nat.add_zero]
        by_cases hi0 : i = 0
        · subst hi0
          rw [ite_eq_left (by omega), show j + (n - j + 0) = n by omega, ← hfij, hf]
        · rw [ite_eq_right (by omega), show n - j + i - (n - j) = i by omega, hfij]
      · show R (if t ≤ n - j then f (j + t) else f (t - (n - j)))
          (if t + 1 ≤ n - j then f (j + (t + 1)) else f (t + 1 - (n - j)))
        by_cases h1 : t + 1 ≤ n - j
        · rw [ite_eq_left (by omega), ite_eq_left h1, ← Nat.add_assoc]
          exact hR (j + t) (by omega)
        · by_cases h2 : t ≤ n - j
          · have ht' : t = n - j := by omega
            subst ht'
            rw [ite_eq_left h2, ite_eq_right h1, Nat.add_sub_cancel' hj.le,
              show n - j + 1 - (n - j) = 1 by omega, ← hf]
            exact hR 0 (by omega)
          · rw [ite_eq_right h2, ite_eq_right h1, show t + 1 - (n - j) = t - (n - j) + 1 by omega]
            exact hR _ (by omega)

variable (R) in
/-- Walks inside `U`: `f 0 = x`, `f n = y`, and each step is an arc between vertices of `U`. -/
def Walk (U : Finset V) (x y : V) (n : ℕ) : Prop :=
  ∃ f : ℕ → V, f 0 = x ∧ f n = y ∧ ∀ i < n, f i ∈ U ∧ f (i + 1) ∈ U ∧ R (f i) (f (i + 1))

variable {U : Finset V}

lemma Walk.refl (x : V) : Walk R U x x 0 := ⟨fun _ => x, rfl, rfl, fun _ h => absurd h (by omega)⟩

lemma Walk.step {x y : V} (hx : x ∈ U) (hy : y ∈ U) (h : R x y) : Walk R U x y 1 :=
  ⟨fun i => if i = 0 then x else y, rfl, rfl, fun i hi => by
    obtain rfl : i = 0 := by omega
    simpa using ⟨hx, hy, h⟩⟩

lemma Walk.append {x y z : V} {m n : ℕ} (h₁ : Walk R U x y m) (h₂ : Walk R U y z n) :
    Walk R U x z (m + n) := by
  obtain ⟨f, hf0, hfm, hf⟩ := h₁
  obtain ⟨g, hg0, hgn, hg⟩ := h₂
  refine ⟨fun i => if i ≤ m then f i else g (i - m), ?_, ?_, fun i hi => ?_⟩
  · simp [hf0]
  · by_cases hn : n = 0
    · subst hn; simp [hfm, ← hg0, hgn]
    · simp only [show ¬ m + n ≤ m by omega, ite_false, Nat.add_sub_cancel_left, hgn]
  · by_cases h1 : i + 1 ≤ m
    · simp only [show i ≤ m by omega, h1, ite_true]
      exact hf i (by omega)
    · by_cases h2 : i ≤ m
      · have : i = m := by omega
        subst this
        simp only [le_refl, ite_true, h1, ite_false, show i + 1 - i = 0 + 1 by omega]
        have := hg 0 (by omega)
        rwa [hg0, ← hfm] at this
      · simp only [h2, h1, ite_false, show i + 1 - m = i - m + 1 by omega]
        exact hg _ (by omega)

/-- With no odd cycles, every closed walk has even length. -/
lemma Walk.even_of_eq (hcyc : ∀ n, ∀ f : ℕ → V, 0 < n → f 0 = f n → (∀ i < n, R (f i) (f (i + 1))) →
      (∀ i < n, ∀ j < n, f i = f j → i = j) → Even n)
    {x : V} {n : ℕ} (h : Walk R U x x n) : Even n := by
  by_contra hn
  rw [Nat.not_even_iff_odd] at hn
  obtain ⟨f, hf0, hfn, hf⟩ := h
  obtain ⟨m, g, hm, hg0, hg, hinj⟩ :=
    exists_odd_cycle n hn f (hf0.trans hfn.symm) fun i hi => (hf i hi).2.2
  exact (Nat.not_even_iff_odd.mpr hm) (hcyc m g (by obtain ⟨k, rfl⟩ := hm; omega) hg0 hg hinj)

variable [DecidableEq V]

/-- The kernel construction inside a vertex set `U`, by induction on `|U|`. -/
theorem exists_isKernelIn (hcyc : ∀ n, ∀ f : ℕ → V, 0 < n → f 0 = f n →
      (∀ i < n, R (f i) (f (i + 1))) → (∀ i < n, ∀ j < n, f i = f j → i = j) → Even n) :
    ∀ m (U : Finset V), #U = m → ∃ K, IsKernelIn R U K := by
  classical
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro U hU
  rcases U.eq_empty_or_nonempty with rfl | hne
  · exact ⟨∅, empty_subset _, by simp, by simp⟩
  let reach : V → Finset V := fun x => U.filter fun y => ∃ n, Walk R U x y n
  obtain ⟨v, hvU, hvmin⟩ := exists_min_image U (fun x => #(reach x)) hne
  set C := reach v with hC
  -- every vertex of `C` reaches `v`
  have hback : ∀ u ∈ C, ∃ n, Walk R U u v n := by
    intro u hu
    obtain ⟨huU, a, ha⟩ := mem_filter.mp hu
    have hsub : reach u ⊆ C := fun y hy => by
      obtain ⟨hyU, b, hb⟩ := mem_filter.mp hy
      exact mem_filter.mpr ⟨hyU, a + b, ha.append hb⟩
    have heq := eq_of_subset_of_card_le hsub (hvmin u huU)
    have : v ∈ reach u := heq ▸ mem_filter.mpr ⟨hvU, 0, Walk.refl v⟩
    exact (mem_filter.mp this).2
  -- walks from `v` to a vertex of `C` all have the same parity
  have hpar : ∀ u ∈ C, ∀ a b, Walk R U v u a → Walk R U v u b → (Even a ↔ Even b) := by
    intro u hu a b ha hb
    obtain ⟨c, hc⟩ := hback u hu
    have h1 := (ha.append hc).even_of_eq hcyc
    have h2 := (hb.append hc).even_of_eq hcyc
    rw [Nat.even_add] at h1 h2
    rw [h1, h2]
  let K0 := C.filter fun u => ∃ n, Even n ∧ Walk R U v u n
  have hK0C : K0 ⊆ C := filter_subset _ _
  have hCU : C ⊆ U := filter_subset _ _
  have hvK0 : v ∈ K0 :=
    mem_filter.mpr ⟨mem_filter.mpr ⟨hvU, 0, Walk.refl v⟩, 0, ⟨0, rfl⟩, Walk.refl v⟩
  -- no arc leaves `C` inside `U`
  have hclosed : ∀ x ∈ C, ∀ y ∈ U, R x y → y ∈ C := by
    intro x hx y hy hxy
    obtain ⟨hxU, a, ha⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨hy, a + 1, ha.append (Walk.step hxU hy hxy)⟩
  have hK0ind : ∀ x ∈ K0, ∀ y ∈ K0, ¬ R x y := by
    intro x hx y hy hxy
    obtain ⟨hxC, a, hae, ha⟩ := mem_filter.mp hx
    obtain ⟨hyC, b, hbe, hb⟩ := mem_filter.mp hy
    have := (hpar y hyC (a + 1) b (ha.append (Walk.step (hCU hxC) (hCU hyC) hxy)) hb).mpr hbe
    rw [Nat.even_add_one] at this
    exact this hae
  have hK0abs : ∀ x ∈ C, x ∉ K0 → ∃ y ∈ K0, R x y := by
    intro x hx hxK
    obtain ⟨hxU, a, ha⟩ := mem_filter.mp hx
    have hao : ¬ Even a := fun h => hxK (mem_filter.mpr ⟨hx, a, h, ha⟩)
    obtain ⟨c, f, hf0, hfc, hf⟩ := hback x hx
    have hc0 : c ≠ 0 := by
      rintro rfl
      apply hxK
      rw [← hf0, hfc]
      exact hvK0
    obtain ⟨-, h2, h3⟩ := hf 0 (by omega)
    rw [hf0] at h3
    refine ⟨f 1, mem_filter.mpr ⟨hclosed x hx _ h2 h3, a + 1, ?_,
      ha.append (Walk.step hxU h2 h3)⟩, h3⟩
    rw [Nat.even_add_one]
    exact hao
  -- delete `K0` and the vertices with an arc into it
  let Rm := U.filter fun x => x ∈ K0 ∨ ∃ y ∈ K0, R x y
  have hCRm : C ⊆ Rm := fun x hx => mem_filter.mpr ⟨hCU hx, by
    by_cases h : x ∈ K0
    · exact Or.inl h
    · exact Or.inr (hK0abs x hx h)⟩
  have hlt : #(U \ Rm) < m := by
    rw [← hU]
    refine card_lt_card ⟨sdiff_subset, fun h => ?_⟩
    have := h hvU
    exact (mem_sdiff.mp this).2 (hCRm (hK0C hvK0))
  obtain ⟨K', hK'U, hK'ind, hK'abs⟩ := ih _ hlt (U \ Rm) rfl
  refine ⟨K0 ∪ K', union_subset (hK0C.trans hCU) (hK'U.trans sdiff_subset), ?_, ?_⟩
  · intro x hx y hy hxy
    rcases mem_union.mp hx with hx | hx <;> rcases mem_union.mp hy with hy | hy
    · exact hK0ind x hx y hy hxy
    · have hyU' := hK'U hy
      exact (mem_sdiff.mp hyU').2 (hCRm (hclosed x (hK0C hx) y (mem_sdiff.mp hyU').1 hxy))
    · have hxU' := hK'U hx
      exact (mem_sdiff.mp hxU').2
        (mem_filter.mpr ⟨(mem_sdiff.mp hxU').1, Or.inr ⟨y, hy, hxy⟩⟩)
    · exact hK'ind x hx y hy hxy
  · intro x hxU hxK
    rw [mem_union, not_or] at hxK
    by_cases hRm : x ∈ Rm
    · rcases (mem_filter.mp hRm).2 with h | ⟨y, hy, hxy⟩
      · exact absurd h hxK.1
      · exact ⟨y, mem_union_left _ hy, hxy⟩
    · obtain ⟨y, hy, hxy⟩ := hK'abs x (mem_sdiff.mpr ⟨hxU, hRm⟩) hxK.2
      exact ⟨y, mem_union_right _ hy, hxy⟩

/-- **Richardson's theorem** (1953): a finite digraph in which every directed cycle has even
length has a kernel: a vertex set with no arc inside it into which every other vertex has an
arc. -/
theorem exists_isKernel [Fintype V] (hcyc : ∀ n, ∀ f : ℕ → V, 0 < n → f 0 = f n →
      (∀ i < n, R (f i) (f (i + 1))) → (∀ i < n, ∀ j < n, f i = f j → i = j) → Even n) :
    ∃ K : Finset V, (∀ x ∈ K, ∀ y ∈ K, ¬ R x y) ∧ ∀ x ∉ K, ∃ y ∈ K, R x y := by
  obtain ⟨K, -, hind, habs⟩ := exists_isKernelIn hcyc _ univ rfl
  exact ⟨K, hind, fun x hx => habs x (mem_univ x) hx⟩

/-- The hypothesis is needed: the directed triangle `0 → 1 → 2 → 0` has no kernel. -/
theorem not_exists_isKernel_triangle :
    ¬ ∃ K : Finset (Fin 3), (∀ x ∈ K, ∀ y ∈ K, ¬ y = x + 1) ∧ ∀ x ∉ K, ∃ y ∈ K, y = x + 1 := by
  decide

end GraphClassics.Richardson
