import GraphClassics.MaxFlowMinCut
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-!
# Baranyai's theorem

**Baranyai (1975)**: if `k ∣ n`, the `k`-subsets of an `n`-set can be partitioned into
`C(n − 1, k − 1)` perfect matchings (parallel classes). For `k = 2` this is the 1-factorization of
`K_n` for even `n`.

* `GraphClassics.Baranyai.exists_round`: integral rounding. A fractional assignment of each
  `l ∈ L` to the `r ∈ R` with rows summing to `1` and integer column sums `need r` can be replaced
  by a function `σ : L → R` that stays in the support and hits each `r` exactly `need r` times. It
  comes from the integrality of max-flow min-cut (`GraphClassics.MaxFlowMinCut.max_flow_min_cut`).
* `GraphClassics.Baranyai.baranyai`: the theorem. A colouring `c` of the `k`-sets with values below
  `C(n − 1, k − 1)` in which every colour class covers every point exactly once.
* `GraphClassics.Baranyai.baranyai_iff`: for `1 ≤ k ≤ n` such a colouring exists exactly when
  `k ∣ n` (`dvd_of_matching` gives the converse).
* `GraphClassics.Baranyai.six_three_example`, `three_two_control`: the triples of a 6-set split
  into 10 perfect matchings; the pairs of a 3-set do not split into 2.

## Proof

Baranyai's flow argument, in its usual textbook form. Stage `i` consists of `M = C(n − 1, k − 1)`
partial matchings, each a partition of `{0, …, i − 1}` into `m = n / k` labelled (possibly empty)
parts, such that each set `S ⊆ {0, …, i − 1}` with `|S| ≤ k` occurs exactly `C(n − i, k − |S|)`
times in all (`Inv`). Stage `0` is `M m = C(n, k)` empty parts. To pass from `i` to `i + 1`, each
matching gives the point `i` to one part. Giving it to a part `S` with weight `(k − |S|)/(n − i)`
is a fractional choice: the weights of a matching sum to `(mk − i)/(n − i) = 1`, and the parts
equal to `S` receive `C(n − i, k − |S|)(k − |S|)/(n − i) = C(n − i − 1, k − |S| − 1)` in all.
Integral rounding makes the choice integral with the same totals, and Pascal's rule restores the
invariant at `i + 1`. At stage `n` each `k`-set occurs exactly once and no other set occurs, so the
matchings are perfect matchings of `k`-sets that use every `k`-set once.
-/

set_option linter.unusedSectionVars false

open Finset GraphClassics.MaxFlowMinCut

namespace GraphClassics.Baranyai

section Rounding

variable {L R : Type*} [Fintype L] [Fintype R] [DecidableEq L] [DecidableEq R]

/-- The network nodes: `none` is the source and `some none` the sink. -/
abbrev Node (L R : Type*) := Option (Option (L ⊕ R))

/-- Capacities: source to each `l` one unit, `l` to `r` `mult l r`, `r` to the sink `need r`. -/
def cap (mult : L → R → ℕ) (need : R → ℕ) : Node L R → Node L R → ℕ
  | none, some (some (Sum.inl _)) => 1
  | some (some (Sum.inl l)), some (some (Sum.inr r)) => mult l r
  | some (some (Sum.inr r)), some none => need r
  | _, _ => 0

theorem sum_node {M : Type*} [AddCommMonoid M] (g : Node L R → M) :
    ∑ v, g v = g none + g (some none) + ∑ l, g (some (some (Sum.inl l))) +
      ∑ r, g (some (some (Sum.inr r))) := by
  simp [Fintype.sum_option, Fintype.sum_sum_type, add_assoc]


/-- Every cut of the network has capacity at least `|L|`, given a fractional assignment `w`. -/
theorem card_le_cutCap (mult : L → R → ℕ) (need : R → ℕ) (w : L → R → ℚ)
    (hw0 : ∀ l r, 0 ≤ w l r) (hw1 : ∀ l r, w l r ≤ mult l r) (hrow : ∀ l, ∑ r, w l r = 1)
    (hcol : ∀ r, ∑ l, w l r = need r) {S : Finset (Node L R)} (hs : none ∈ S)
    (ht : some none ∉ S) : (Fintype.card L : ℤ) ≤ cutCap (cap mult need) S := by
  classical
  set a : L → ℚ := fun l => if some (some (Sum.inl l)) ∈ S then 1 else 0
  set b : R → ℚ := fun r => if some (some (Sum.inr r)) ∈ S then 1 else 0
  have hcut : (cutCap (cap mult need) S : ℚ) =
      ∑ l, (1 - a l) + ∑ l, ∑ r, a l * (1 - b r) * mult l r + ∑ r, b r * need r := by
    have h1 : cutCap (cap mult need) S = ∑ u,
        (if u ∈ S then ∑ v, (if v ∈ Sᶜ then (cap mult need u v : ℤ) else 0) else 0) := by
      simp_rw [sum_ite_mem, univ_inter, cutCap]
    rw [h1]
    push_cast
    rw [sum_node]
    simp only [sum_node (L := L) (R := R), cap, hs, ht, mem_compl, ite_true, not_true_eq_false, not_false_eq_true, Nat.cast_zero,
      Nat.cast_one, ite_self, add_zero, zero_add, sum_const_zero]
    simp only [a, b]
    rw [← sum_add_distrib]
    congr 1
    · rw [← sum_add_distrib]
      refine sum_congr rfl fun l _ => ?_
      split_ifs
      · simp only [sub_self, zero_add]
        refine sum_congr rfl fun r _ => ?_
        split_ifs <;> simp
      · simp
    · refine sum_congr rfl fun r _ => ?_
      split_ifs <;> simp
  have key : (Fintype.card L : ℚ) ≤ cutCap (cap mult need) S := by
    rw [hcut]
    have ha : ∀ l, 0 ≤ a l ∧ a l ≤ 1 := fun l => by simp only [a]; split_ifs <;> norm_num
    have hb : ∀ r, 0 ≤ b r ∧ b r ≤ 1 := fun r => by simp only [b]; split_ifs <;> norm_num
    have hper : ∀ l, (1 : ℚ) ≤ (1 - a l) + ∑ r, (a l * (1 - b r) * mult l r + b r * w l r) := by
      intro l
      have : (1 : ℚ) = (1 - a l) + ∑ r, a l * w l r := by rw [← mul_sum, hrow]; ring
      refine le_trans this.le ?_
      refine add_le_add le_rfl (sum_le_sum fun r _ => ?_)
      calc a l * w l r = a l * (1 - b r) * w l r + a l * b r * w l r := by ring
        _ ≤ a l * (1 - b r) * mult l r + 1 * b r * w l r := by
          gcongr
          · exact mul_nonneg (ha l).1 (by linarith [(hb r).2])
          · exact hw1 l r
          · exact hw0 l r
          · exact (ha l).2
        _ = _ := by ring
    calc (Fintype.card L : ℚ) = ∑ _l : L, (1 : ℚ) := by simp
      _ ≤ ∑ l, ((1 - a l) + ∑ r, (a l * (1 - b r) * mult l r + b r * w l r)) := sum_le_sum
          fun l _ => hper l
      _ = _ := by
        rw [sum_add_distrib]
        simp only [sum_add_distrib, add_assoc]
        congr 2
        rw [sum_comm]
        refine sum_congr rfl fun r _ => ?_
        rw [← mul_sum, hcol]
  exact_mod_cast key

/-- **Integral rounding** (the flow step of Baranyai's proof). Let `w` be a fractional assignment
of each `l ∈ L` to the `r ∈ R`: `0 ≤ w l r ≤ mult l r`, each row sums to `1` and column `r` sums to
the natural number `need r`. Then some `σ : L → R` with `mult l (σ l) > 0` hits each `r` exactly
`need r` times. -/
theorem exists_round (mult : L → R → ℕ) (need : R → ℕ) (w : L → R → ℚ)
    (hw0 : ∀ l r, 0 ≤ w l r) (hw1 : ∀ l r, w l r ≤ mult l r) (hrow : ∀ l, ∑ r, w l r = 1)
    (hcol : ∀ r, ∑ l, w l r = need r) :
    ∃ σ : L → R, (∀ l, 0 < mult l (σ l)) ∧ ∀ r, #(univ.filter fun l => σ l = r) = need r := by
  classical
  have hst : (none : Node L R) ≠ some none := by simp
  obtain ⟨⟨f, hf, S, hs, ht, heq⟩, -⟩ := max_flow_min_cut (cap mult need) hst
  have hcut := card_le_cutCap mult need w hw0 hw1 hrow hcol hs ht
  have hz : ∀ u v, cap mult need u v = 0 → f u v = 0 := fun u v h => by
    have := hf.1 u v; omega
  have z1 : ∀ x, f x none = 0 := fun x => hz _ _ (by rcases x with _ | _ | _ | _ <;> rfl)
  have z2 : ∀ y, f (some none) y = 0 := fun y => hz _ _ rfl
  have z3 : ∀ l l', f (some (some (Sum.inl l))) (some (some (Sum.inl l'))) = 0 :=
    fun _ _ => hz _ _ rfl
  have z4 : ∀ r l, f (some (some (Sum.inr r))) (some (some (Sum.inl l))) = 0 :=
    fun _ _ => hz _ _ rfl
  have z5 : ∀ r r', f (some (some (Sum.inr r))) (some (some (Sum.inr r'))) = 0 :=
    fun _ _ => hz _ _ rfl
  have z6 : ∀ l, f (some (some (Sum.inl l))) (some none) = 0 := fun _ => hz _ _ rfl
  have z7 : ∀ r, f none (some (some (Sum.inr r))) = 0 := fun _ => hz _ _ rfl
  have hsrc : ∑ v, cap mult need none v = Fintype.card L := by
    rw [sum_node]; simp [cap]
  have hval : (Fintype.card L : ℤ) ≤ ∑ v, (f none v : ℤ) := by
    have h0 : (0 : ℤ) ≤ ∑ v, (f v none : ℤ) := by positivity
    have : natValue f none = ∑ v, (f none v : ℤ) - ∑ v, (f v none : ℤ) := rfl
    linarith
  have hle : ∀ v ∈ univ, f none v ≤ cap mult need none v := fun v _ => hf.1 none v
  have hsum : ∑ v, f none v = ∑ v, cap mult need none v := by
    have h1 := sum_le_sum hle
    rw [hsrc] at h1 ⊢
    have : (Fintype.card L : ℤ) ≤ ((∑ v, f none v : ℕ) : ℤ) := by push_cast; exact hval
    omega
  have hsat : ∀ v, f none v = cap mult need none v :=
    fun v => (sum_eq_sum_iff_of_le hle).1 hsum v (mem_univ v)
  have hrowf : ∀ l, ∑ r, f (some (some (Sum.inl l))) (some (some (Sum.inr r))) = 1 := by
    intro l
    have h := hf.2 (some (some (Sum.inl l))) (by simp) (by simp)
    rw [sum_node, sum_node] at h
    simp only [z1, z2, z3, z4, z6, hsat, zero_add, add_zero, sum_const_zero] at h
    simpa [cap] using h
  have hex : ∀ l, ∃ r, 0 < f (some (some (Sum.inl l))) (some (some (Sum.inr r))) := by
    intro l
    by_contra hne
    push Not at hne
    have := hrowf l
    rw [sum_eq_zero fun r _ => Nat.le_zero.mp (hne r)] at this
    exact zero_ne_one this
  choose σ hσ using hex
  have hfl : ∀ l r, f (some (some (Sum.inl l))) (some (some (Sum.inr r))) =
      if σ l = r then 1 else 0 := by
    intro l r
    have h := hrowf l
    rw [← add_sum_erase _ _ (mem_univ (σ l))] at h
    have h1 := hσ l
    have hrest : ∑ x ∈ univ.erase (σ l), f (some (some (Sum.inl l))) (some (some (Sum.inr x)))
        = 0 := by omega
    split_ifs with hr
    · subst hr; omega
    · exact (sum_eq_zero_iff.mp hrest) r (mem_erase.mpr ⟨Ne.symm hr, mem_univ r⟩)
  refine ⟨σ, fun l => ?_, ?_⟩
  · have := hf.1 (some (some (Sum.inl l))) (some (some (Sum.inr (σ l))))
    have h2 := hσ l
    simp only [cap] at this
    omega
  have hcount : ∀ r, #(univ.filter fun l => σ l = r) ≤ need r := by
    intro r
    have h := hf.2 (some (some (Sum.inr r))) (by simp) (by simp)
    rw [sum_node, sum_node] at h
    simp only [z1, z2, z4, z5, z7, zero_add, add_zero, sum_const_zero] at h
    simp only [hfl] at h
    rw [card_filter, ← h]
    have := hf.1 (some (some (Sum.inr r))) (some none)
    simpa [cap] using this
  have htot : ∑ r, #(univ.filter fun l => σ l = r) = ∑ r, need r := by
    rw [← card_eq_sum_card_fiberwise (fun l _ => mem_univ (σ l)), card_univ]
    have : (∑ r, (need r : ℚ)) = Fintype.card L := by
      simp_rw [← hcol]
      rw [sum_comm]
      simp [hrow]
    exact_mod_cast this.symm
  exact fun r => (sum_eq_sum_iff_of_le fun r _ => hcount r).1 htot r (mem_univ r)

end Rounding

section Main

variable {n k M m : ℕ}

/-- The number of times the set `S` should occur among the partial matchings at stage `i`. -/
def cnt (n k i : ℕ) (S : Finset (Fin n)) : ℕ :=
  if (∀ x ∈ S, x.val < i) ∧ #S ≤ k then (n - i).choose (k - #S) else 0

/-- Stage `i`: `M` partial matchings, each a partition of `[i] = {0, …, i − 1}` into `m` labelled
(possibly empty) parts, in which each `S` occurs `cnt n k i S` times in all. -/
def Inv (n k i : ℕ) (A : Fin M → Fin m → Finset (Fin n)) : Prop :=
  (∀ j s, ∀ x ∈ A j s, x.val < i) ∧ (∀ j (x : Fin n), x.val < i → ∃! s, x ∈ A j s) ∧
    ∀ S, #(univ.filter fun p : Fin M × Fin m => A p.1 p.2 = S) = cnt n k i S

theorem card_filter_prod (P : Fin M × Fin m → Prop) [DecidablePred P] :
    #(univ.filter P) = ∑ j, #(univ.filter fun s => P (j, s)) := by
  simp only [card_filter, Fintype.sum_prod_type]

theorem card_val_lt {i : ℕ} (hi : i ≤ n) : #(univ.filter fun x : Fin n => x.val < i) = i := by
  rw [← card_map Fin.valEmbedding]
  convert card_range i
  ext y
  simp only [mem_map, mem_filter, mem_univ, true_and, Fin.valEmbedding_apply, mem_range]
  constructor
  · rintro ⟨x, hx, rfl⟩; exact hx
  · intro hy; exact ⟨⟨y, by omega⟩, hy, rfl⟩

/-- The start: `M m = C(n, k)` empty parts. -/
theorem inv_zero (hMm : M * m = n.choose k) :
    Inv (M := M) (m := m) n k 0 fun _ _ => ∅ := by
  refine ⟨fun _ _ x hx => absurd hx (Finset.notMem_empty x), fun _ _ hx => absurd hx (by omega),
    fun S => ?_⟩
  by_cases hS : S = ∅
  · subst hS
    simp [cnt, hMm]
  · have h1 : (univ.filter fun p : Fin M × Fin m => (∅ : Finset (Fin n)) = S) = ∅ := by
      ext p; simp [Ne.symm hS]
    have h2 : ¬ ∀ x ∈ S, x.val < 0 := by
      obtain ⟨x, hx⟩ := nonempty_iff_ne_empty.mpr hS
      exact fun h => absurd (h x hx) (by omega)
    simp only [h1, cnt, h2, false_and, ↓reduceIte, card_empty]

/-- The demand of stage `i` on the part `S`: how many of its occurrences receive the point `i`. -/
def need (n k i : ℕ) (S : Finset (Fin n)) : ℕ :=
  if (∀ x ∈ S, x.val < i) ∧ #S < k then (n - i - 1).choose (k - #S - 1) else 0

theorem need_erase {i : ℕ} (hi : i < n) {S : Finset (Fin n)} (hS : (⟨i, hi⟩ : Fin n) ∈ S) :
    need n k i (S.erase ⟨i, hi⟩) = cnt n k (i + 1) S := by
  have hc : (∀ x ∈ S.erase ⟨i, hi⟩, x.val < i) ↔ ∀ x ∈ S, x.val < i + 1 := by
    constructor
    · intro h x hx
      by_cases hxe : x = ⟨i, hi⟩
      · subst hxe
        simp
      · have := h x (mem_erase.mpr ⟨hxe, hx⟩); omega
    · intro h x hx
      obtain ⟨hne, hx⟩ := mem_erase.mp hx
      have h1 := h x hx
      have h2 : x.val ≠ i := fun e => hne (Fin.ext e)
      omega
  have hcard := card_erase_of_mem hS
  have hpos : 1 ≤ #S := card_pos.mpr ⟨_, hS⟩
  unfold need cnt
  by_cases h : (∀ x ∈ S, x.val < i + 1) ∧ #S ≤ k
  · rw [if_pos ⟨hc.mpr h.1, by omega⟩, if_pos h, hcard]
    congr 1
    omega
  · rw [if_neg, if_neg h]
    rintro ⟨h1, h2⟩
    exact h ⟨hc.mp h1, by omega⟩

theorem cnt_eq {i : ℕ} (hi : i < n) {S : Finset (Fin n)} (hS : (⟨i, hi⟩ : Fin n) ∉ S) :
    cnt n k i S = cnt n k (i + 1) S + need n k i S := by
  have hc : (∀ x ∈ S, x.val < i + 1) ↔ ∀ x ∈ S, x.val < i := by
    constructor
    · intro h x hx
      have h1 := h x hx
      have h2 : x.val ≠ i := fun e => hS (by rw [show x = ⟨i, hi⟩ from Fin.ext e] at hx; exact hx)
      omega
    · intro h x hx; have := h x hx; omega
  unfold need cnt
  simp only [hc]
  by_cases h : ∀ x ∈ S, x.val < i
  · rcases lt_trichotomy #S k with hlt | heq | hgt
    · simp only [eq_true h, hlt.le, hlt, and_self, ↓reduceIte]
      obtain ⟨a, ha⟩ : ∃ a, n - i = a + 1 := ⟨n - i - 1, by omega⟩
      obtain ⟨b, hb⟩ : ∃ b, k - #S = b + 1 := ⟨k - #S - 1, by omega⟩
      rw [show n - (i + 1) = a by omega, show n - i - 1 = a by omega,
        show k - #S - 1 = b by omega, ha, hb, Nat.choose_succ_succ', add_comm]
    · have : ¬ #S < k := by omega
      simp only [eq_true h, and_false, true_and, ↓reduceIte, heq, Nat.sub_self,
        Nat.choose_zero_right, lt_self_iff_false, le_refl, add_zero]
    · have h1 : ¬ #S < k := by omega
      have h2 : ¬ #S ≤ k := by omega
      simp only [h1, h2, and_false, ↓reduceIte]
  · simp only [h, false_and, ↓reduceIte]

/-- **The induction step.** Stage `i < n` extends to stage `i + 1`: each partial matching gives the
point `i` to one of its parts, chosen by integral rounding of the uniform fractional choice. -/
theorem inv_succ {i : ℕ} (hi : i < n) (hmk : m * k = n) {A : Fin M → Fin m → Finset (Fin n)}
    (hA : Inv n k i A) : ∃ A' : Fin M → Fin m → Finset (Fin n), Inv n k (i + 1) A' := by
  classical
  obtain ⟨h1, h2, h3⟩ := hA
  have hsmall : ∀ j s, #(A j s) ≤ k ∧ k - #(A j s) ≤ n - i := by
    intro j s
    have hpos : 0 < cnt n k i (A j s) := by
      rw [← h3]
      exact card_pos.mpr ⟨(j, s), by simp⟩
    unfold cnt at hpos
    split_ifs at hpos with hc
    · refine ⟨hc.2, ?_⟩
      by_contra hlt
      rw [Nat.choose_eq_zero_of_lt (by omega)] at hpos
      omega
    · omega
  set mult : Fin M → Finset (Fin n) → ℕ := fun j S => #(univ.filter fun s => A j s = S)
  set w : Fin M → Finset (Fin n) → ℚ := fun j S => mult j S * (((k : ℚ) - #S) / ((n : ℚ) - i))
  have hni : (0 : ℚ) < (n : ℚ) - i := by
    have : (i : ℚ) < n := by exact_mod_cast hi
    linarith
  have hmult : ∀ j S, mult j S = 0 ∨ (#S ≤ k ∧ k - #S ≤ n - i) := by
    intro j S
    by_cases h : mult j S = 0
    · exact Or.inl h
    · obtain ⟨s, hs⟩ := card_pos.mp (Nat.pos_of_ne_zero h)
      rw [mem_filter] at hs
      exact Or.inr (hs.2 ▸ hsmall j s)
  have hw0 : ∀ j S, 0 ≤ w j S := by
    intro j S
    rcases hmult j S with h | ⟨hk, -⟩
    · simp [w, h]
    · have : (#S : ℚ) ≤ k := by exact_mod_cast hk
      exact mul_nonneg (by positivity) (div_nonneg (by linarith) hni.le)
  have hw1 : ∀ j S, w j S ≤ mult j S := by
    intro j S
    rcases hmult j S with h | ⟨hk, hk'⟩
    · simp [w, h]
    · have : (k : ℚ) - #S ≤ (n : ℚ) - i := by
        have : ((k - #S : ℕ) : ℚ) ≤ ((n - i : ℕ) : ℚ) := by exact_mod_cast hk'
        rwa [Nat.cast_sub hk, Nat.cast_sub hi.le] at this
      have : ((k : ℚ) - #S) / ((n : ℚ) - i) ≤ 1 := by rwa [div_le_one hni]
      calc w j S ≤ mult j S * 1 := mul_le_mul_of_nonneg_left this (by positivity)
        _ = mult j S := mul_one _
  have hfib : ∀ j (g : Finset (Fin n) → ℚ), ∑ S, (mult j S : ℚ) * g S = ∑ s, g (A j s) := by
    intro j g
    rw [← sum_fiberwise univ (A j) (fun s => g (A j s))]
    refine sum_congr rfl fun S _ => ?_
    rw [sum_congr rfl (g := fun _ => g S) (fun s hs => by rw [(mem_filter.mp hs).2]), sum_const,
      nsmul_eq_mul]
  have hcardA : ∀ j, ∑ s, #(A j s) = i := by
    intro j
    rw [← card_biUnion]
    · convert card_val_lt hi.le
      ext x
      simp only [mem_biUnion, mem_univ, true_and, mem_filter]
      constructor
      · rintro ⟨s, hs⟩; exact h1 j s x hs
      · intro hx; obtain ⟨s, hs, -⟩ := h2 j x hx; exact ⟨s, hs⟩
    · intro s _ s' _ hss'
      rw [Function.onFun, disjoint_left]
      intro x hx hx'
      obtain ⟨s0, -, hu⟩ := h2 j x (h1 j s x hx)
      exact hss' ((hu s hx).trans (hu s' hx').symm)
  have hrow : ∀ j, ∑ S, w j S = 1 := by
    intro j
    have hdiv : ∑ s, ((k : ℚ) - #(A j s)) / ((n : ℚ) - i) =
        (∑ s, ((k : ℚ) - #(A j s))) / ((n : ℚ) - i) := by
      simp_rw [div_eq_mul_inv]
      rw [sum_mul]
    rw [hfib j (fun S => ((k : ℚ) - #S) / ((n : ℚ) - i)), hdiv, sum_sub_distrib,
      div_eq_one_iff_eq hni.ne']
    have hs : (∑ s, (#(A j s) : ℚ)) = i := by exact_mod_cast hcardA j
    have hm : (m : ℚ) * k = n := by exact_mod_cast hmk
    rw [hs]
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    linarith
  have hcol : ∀ S, ∑ j, w j S = need n k i S := by
    intro S
    simp only [w]
    rw [← sum_mul]
    have hc : (∑ j, (mult j S : ℚ)) = cnt n k i S := by
      rw [← h3 S, card_filter_prod]; push_cast; rfl
    rw [hc, mul_div_assoc', div_eq_iff hni.ne']
    unfold cnt need
    by_cases hS : ∀ x ∈ S, x.val < i
    · rcases lt_trichotomy #S k with hlt | heq | hgt
      · simp only [eq_true hS, hlt.le, hlt, and_self, ↓reduceIte]
        obtain ⟨a, ha⟩ : ∃ a, n - i = a + 1 := ⟨n - i - 1, by omega⟩
        obtain ⟨b, hb⟩ : ∃ b, k - #S = b + 1 := ⟨k - #S - 1, by omega⟩
        have hk' : (k : ℚ) - #S = b + 1 := by
          have : ((k - #S : ℕ) : ℚ) = b + 1 := by rw [hb]; push_cast; ring
          rwa [Nat.cast_sub hlt.le] at this
        have hn' : (n : ℚ) - i = a + 1 := by
          have : ((n - i : ℕ) : ℚ) = a + 1 := by rw [ha]; push_cast; ring
          rwa [Nat.cast_sub hi.le] at this
        rw [hk', hn', show n - i - 1 = a by omega, show k - #S - 1 = b by omega, ha, hb]
        have e : (((a + 1) * a.choose b : ℕ) : ℚ) = (((a + 1).choose (b + 1) * (b + 1) : ℕ) : ℚ) :=
          congrArg _ (Nat.add_one_mul_choose_eq a b)
        push_cast at e
        linear_combination -e
      · have : ¬ #S < k := by omega
        simp only [eq_true hS, true_and, heq, le_refl, lt_self_iff_false, ↓reduceIte, sub_self,
          mul_zero, Nat.cast_zero, zero_mul]
      · have h1' : ¬ #S < k := by omega
        have h2' : ¬ #S ≤ k := by omega
        simp only [h1', h2', and_false, ↓reduceIte, Nat.cast_zero, zero_mul]
    · simp only [eq_false hS, false_and, ↓reduceIte, Nat.cast_zero, zero_mul]
  obtain ⟨σ, hσ1, hσ2⟩ := exists_round mult (need n k i) w hw0 hw1 hrow hcol
  have hslot : ∀ j, ∃ s, A j s = σ j := fun j => by
    obtain ⟨s, hs⟩ := card_pos.mp (hσ1 j)
    exact ⟨s, (mem_filter.mp hs).2⟩
  choose t ht using hslot
  set xi : Fin n := ⟨i, hi⟩ with hxi_def
  have hxi : ∀ j s, xi ∉ A j s := fun j s h => by
    have := h1 j s xi h
    simp [xi] at this
  set A' : Fin M → Fin m → Finset (Fin n) :=
    fun j s => if s = t j then insert xi (A j s) else A j s
  have hmem : ∀ j s x, x ∈ A' j s ↔ (s = t j ∧ x = xi) ∨ x ∈ A j s := by
    intro j s x
    simp only [A']
    split_ifs with h <;> simp [h]
  refine ⟨A', fun j s x hx => ?_, fun j x hx => ?_, fun S => ?_⟩
  · rcases (hmem j s x).mp hx with ⟨-, rfl⟩ | h
    · simp [xi]
    · have := h1 j s x h
      omega
  · by_cases hxv : x.val < i
    · obtain ⟨s0, hs0, hu⟩ := h2 j x hxv
      have hne : x ≠ xi := fun h => by
        rw [h] at hxv
        simp [xi] at hxv
      refine ⟨s0, (hmem j s0 x).mpr (Or.inr hs0), fun s hs => hu s ?_⟩
      rcases (hmem j s x).mp hs with ⟨-, h⟩ | h
      · exact absurd h hne
      · exact h
    · have hx' : x = xi := Fin.ext (by simp only [xi]; omega)
      refine ⟨t j, (hmem j (t j) x).mpr (Or.inl ⟨rfl, hx'⟩), fun s hs => ?_⟩
      rcases (hmem j s x).mp hs with ⟨h, -⟩ | h
      · exact h
      · exact absurd (hx' ▸ h) (hxi j s)
  · rw [card_filter_prod]
    by_cases hS : xi ∈ S
    · have hiff : ∀ j s, A' j s = S ↔ s = t j ∧ σ j = S.erase xi := by
        intro j s
        by_cases hst : s = t j
        · simp only [A', hst, ↓reduceIte, true_and, ← ht j]
          constructor
          · rintro rfl
            exact (erase_insert (hxi j (t j))).symm
          · intro h
            rw [h, insert_erase hS]
        · simp only [A', hst, ↓reduceIte, false_and, iff_false]
          rintro rfl
          exact hxi j s hS
      have hj : ∀ j, #(univ.filter fun s => A' j s = S) = if σ j = S.erase xi then 1 else 0 := by
        intro j
        rw [card_filter]
        simp only [hiff, ite_and]
        rw [sum_ite_eq']
        simp
      simp only [hj]
      rw [← card_filter, hσ2, hxi_def, need_erase hi hS]
    · have hiff : ∀ j s, A' j s = S ↔ s ≠ t j ∧ A j s = S := by
        intro j s
        by_cases hst : s = t j
        · simp only [A', hst, ↓reduceIte, ne_eq, not_true_eq_false, false_and, iff_false]
          rintro rfl
          exact hS (mem_insert_self _ _)
        · simp only [A', hst, ↓reduceIte, ne_eq, not_false_eq_true, true_and]
      have hj : ∀ j, #(univ.filter fun s => A j s = S) =
          #(univ.filter fun s => A' j s = S) + if σ j = S then 1 else 0 := by
        intro j
        rw [card_filter, card_filter, ← ht j]
        simp only [hiff]
        rw [show (if A j (t j) = S then 1 else 0) =
            ∑ s, if s = t j then (if A j s = S then 1 else 0) else 0 by
          rw [sum_ite_eq']; simp, ← sum_add_distrib]
        refine sum_congr rfl fun s _ => ?_
        by_cases hst : s = t j <;> simp [hst]
      have htot := h3 S
      rw [card_filter_prod] at htot
      simp only [hj, sum_add_distrib] at htot
      rw [← card_filter, hσ2, cnt_eq hi hS] at htot
      simp only
      omega

/-- Every stage `i ≤ n` is reached. -/
theorem exists_inv (hmk : m * k = n) (hMm : M * m = n.choose k) :
    ∀ i ≤ n, ∃ A : Fin M → Fin m → Finset (Fin n), Inv n k i A
  | 0, _ => ⟨_, inv_zero hMm⟩
  | i + 1, hi => by
    obtain ⟨A, hA⟩ := exists_inv hmk hMm i (by omega)
    exact inv_succ (by omega) hmk hA

/-- `C(km − 1, k − 1) · m = C(km, k)`: the number of matchings times their size is the number of
`k`-sets. -/
theorem choose_mul_eq {k m : ℕ} (hk : 0 < k) :
    (k * m - 1).choose (k - 1) * m = (k * m).choose k := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp only [mul_zero, Nat.choose_eq_zero_of_lt hk]
  · have hkm : 0 < k * m := Nat.mul_pos hk hm
    have e := Nat.add_one_mul_choose_eq (k * m - 1) (k - 1)
    rw [show k * m - 1 + 1 = k * m by omega, show k - 1 + 1 = k by omega] at e
    refine Nat.eq_of_mul_eq_mul_left hk ?_
    rw [mul_comm k ((k * m).choose k), ← e]
    ring

/-- **Baranyai's theorem** (1975). If `k ∣ n` (`k ≥ 1`), the `k`-subsets of an `n`-set can be
coloured with `C(n − 1, k − 1)` colours so that each colour class is a perfect matching: every
point lies in exactly one `k`-set of each colour. -/
theorem baranyai {n k : ℕ} (hk : 0 < k) (hkn : k ∣ n) :
    ∃ c : Finset (Fin n) → ℕ, (∀ S, #S = k → c S < (n - 1).choose (k - 1)) ∧
      ∀ j < (n - 1).choose (k - 1), ∀ x : Fin n,
        ∃! S : Finset (Fin n), #S = k ∧ c S = j ∧ x ∈ S := by
  classical
  obtain ⟨m, rfl⟩ := hkn
  set M := (k * m - 1).choose (k - 1) with hM
  obtain ⟨A, h1, h2, h3⟩ := exists_inv (M := M) (mul_comm m k) (choose_mul_eq hk) (k * m) le_rfl
  have hcnt : ∀ S : Finset (Fin (k * m)), cnt (k * m) k (k * m) S = if #S = k then 1 else 0 := by
    intro S
    have hall : ∀ x ∈ S, x.val < k * m := fun x _ => x.2
    unfold cnt
    by_cases h : #S = k
    · simp [h]
    · by_cases h' : #S ≤ k
      · rw [if_pos ⟨hall, h'⟩, if_neg h, Nat.sub_self, Nat.choose_eq_zero_of_lt (by omega)]
      · rw [if_neg (fun h'' => h' h''.2), if_neg h]
  have hpart : ∀ j s, #(A j s) = k := by
    intro j s
    have hpos : 0 < #(univ.filter fun p : Fin M × Fin m => A p.1 p.2 = A j s) :=
      card_pos.mpr ⟨(j, s), by simp⟩
    rw [h3, hcnt] at hpos
    by_contra h
    simp [h] at hpos
  have hpre : ∀ S : Finset (Fin (k * m)), #S = k →
      ∃ p : Fin M × Fin m, A p.1 p.2 = S ∧ ∀ q : Fin M × Fin m, A q.1 q.2 = S → q = p := by
    intro S hS
    have h := h3 S
    rw [hcnt, if_pos hS] at h
    obtain ⟨p, hp⟩ := card_eq_one.mp h
    have hmemp : ∀ q, A q.1 q.2 = S ↔ q = p := fun q => by
      have := congrArg (q ∈ ·) hp
      simpa using this
    exact ⟨p, (hmemp p).mpr rfl, fun q hq => (hmemp q).mp hq⟩
  let c : Finset (Fin (k * m)) → ℕ := fun S =>
    if h : ∃ p : Fin M × Fin m, A p.1 p.2 = S then (h.choose.1 : ℕ) else 0
  have hc : ∀ j s, c (A j s) = j := by
    intro j s
    have hex : ∃ p : Fin M × Fin m, A p.1 p.2 = A j s := ⟨(j, s), rfl⟩
    obtain ⟨p, -, hu⟩ := hpre (A j s) (hpart j s)
    have e1 := hu _ hex.choose_spec
    have e2 := hu (j, s) rfl
    simp only [c, dif_pos hex, e1, ← e2]
  refine ⟨c, fun S hS => ?_, fun j hj x => ?_⟩
  · obtain ⟨p, hp, -⟩ := hpre S hS
    rw [← hp, hc]
    exact p.1.2
  · obtain ⟨s, hs, hu⟩ := h2 ⟨j, hj⟩ x x.2
    refine ⟨A ⟨j, hj⟩ s, ⟨hpart _ _, hc _ _, hs⟩, ?_⟩
    rintro S ⟨hS, hcS, hxS⟩
    obtain ⟨p, hp, -⟩ := hpre S hS
    rw [← hp, hc] at hcS
    have hp1 : p.1 = ⟨j, hj⟩ := Fin.ext hcS
    rw [← hp] at hxS ⊢
    rw [hp1] at hxS ⊢
    rw [hu p.2 hxS]

/-- A family of `k`-sets covering every point of `[n]` exactly once has `n = k · |T|`, so `k ∣ n`. -/
theorem dvd_of_matching {n k : ℕ} (T : Finset (Finset (Fin n))) (hT : ∀ S ∈ T, #S = k)
    (hcov : ∀ x : Fin n, ∃! S, S ∈ T ∧ x ∈ S) : k ∣ n := by
  classical
  have h : T.biUnion id = univ := by
    ext x
    simp only [mem_biUnion, id, mem_univ, iff_true]
    obtain ⟨S, ⟨hS, hx⟩, -⟩ := hcov x
    exact ⟨S, hS, hx⟩
  have hcard := card_biUnion (s := T) (t := id) (by
    intro S hS S' hS' hne
    rw [Function.onFun, disjoint_left]
    intro x hx hx'
    obtain ⟨U, -, hu⟩ := hcov x
    exact hne ((hu S ⟨hS, hx⟩).trans (hu S' ⟨hS', hx'⟩).symm))
  rw [h, card_univ, Fintype.card_fin] at hcard
  simp only [id] at hcard
  rw [sum_congr rfl (fun S hS => hT S hS), sum_const,
    smul_eq_mul] at hcard
  exact ⟨#T, hcard.trans (mul_comm _ _)⟩

/-- **Baranyai's theorem, both directions**: for `1 ≤ k ≤ n`, the `k`-subsets of `[n]` split into
`C(n − 1, k − 1)` perfect matchings exactly when `k ∣ n`. -/
theorem baranyai_iff {n k : ℕ} (hk : 0 < k) (hkn : k ≤ n) :
    (∃ c : Finset (Fin n) → ℕ, (∀ S, #S = k → c S < (n - 1).choose (k - 1)) ∧
      ∀ j < (n - 1).choose (k - 1), ∀ x : Fin n,
        ∃! S : Finset (Fin n), #S = k ∧ c S = j ∧ x ∈ S) ↔ k ∣ n := by
  classical
  refine ⟨fun ⟨c, _, hc⟩ => ?_, baranyai hk⟩
  have hM : 0 < (n - 1).choose (k - 1) := Nat.choose_pos (by omega)
  refine dvd_of_matching (univ.filter fun S => #S = k ∧ c S = 0) (fun S hS => (mem_filter.mp hS).2.1)
    fun x => ?_
  obtain ⟨S, hS, hu⟩ := hc 0 hM x
  refine ⟨S, ⟨mem_filter.mpr ⟨mem_univ _, hS.1, hS.2.1⟩, hS.2.2⟩, fun S' hS' => ?_⟩
  obtain ⟨-, h1, h2⟩ := mem_filter.mp hS'.1
  exact hu S' ⟨h1, h2, hS'.2⟩

/-- Example: the 20 triples of a 6-set split into 10 perfect matchings (pairs of complementary
triples). -/
theorem six_three_example :
    ∃ c : Finset (Fin 6) → ℕ, (∀ S, #S = 3 → c S < 10) ∧
      ∀ j < 10, ∀ x : Fin 6, ∃! S : Finset (Fin 6), #S = 3 ∧ c S = j ∧ x ∈ S := by
  have h : (6 - 1).choose (3 - 1) = 10 := by decide
  have := baranyai (n := 6) (k := 3) (by decide) (by decide)
  rwa [h] at this

/-- Control: the divisibility hypothesis is needed. The pairs of a 3-set do not split into
`C(2, 1) = 2` perfect matchings, since `2 ∤ 3`. -/
theorem three_two_control :
    ¬ ∃ c : Finset (Fin 3) → ℕ, (∀ S, #S = 2 → c S < 2) ∧
      ∀ j < 2, ∀ x : Fin 3, ∃! S : Finset (Fin 3), #S = 2 ∧ c S = j ∧ x ∈ S := by
  have h : (3 - 1).choose (2 - 1) = 2 := by decide
  have := baranyai_iff (n := 3) (k := 2) (by decide) (by decide)
  rw [h] at this
  rw [this]
  decide

end Main

end GraphClassics.Baranyai
