import Mathlib.Combinatorics.Additive.CauchyDavenport
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.ZMod.Basic

/-!
# Pollard's theorem

For finite sets `A, B` in `ZMod p` (`p` prime) and `1 ≤ t ≤ min |A| |B|`, let `N_i(A, B)` be the number
of `x` with at least `i` representations `x = a + b`, `a ∈ A`, `b ∈ B`. Then
`∑_{i=1}^t N_i(A, B) ≥ t * min p (|A| + |B| - t)` (Pollard, 1974). The case `t = 1` is Cauchy–Davenport.

Proof: strong induction on `|B|`. The key step is the split
`r_{A,B} = r_{A∩B, A∪B} + r_{A\B, B\A}` of the representation function (a Dyson-type transform),
which gives `S_t(A,B) ≥ S_u(A∩B, A∪B) + S_{t-u}(A\B, B\A)` for `u ≤ t`, where
`S_t(A,B) = ∑_x min t (r_{A,B}(x)) = ∑_{i=1}^t N_i(A,B)`. Cauchy–Davenport (Mathlib) supplies the
translate of `A` that meets `B` without containing it.
-/

open Finset
open scoped Pointwise

namespace GraphClassics.Pollard

section General

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- The number of `a ∈ A` with `x - a ∈ B`, i.e. the number of representations `x = a + b`. -/
def rep (A B : Finset G) (x : G) : ℕ := (A.filter fun a => x - a ∈ B).card

/-- `rep` counts the pairs `(a, b) ∈ A × B` with `a + b = x`. -/
lemma rep_eq_card_pairs (A B : Finset G) (x : G) :
    rep A B x = ((A ×ˢ B).filter fun q => q.1 + q.2 = x).card := by
  unfold rep
  refine card_nbij' (fun a => (a, x - a)) (fun q => q.1) ?_ ?_ ?_ ?_
  · intro a ha
    simp only [coe_filter, Set.mem_ofPred_eq, mem_product] at ha ⊢
    exact ⟨⟨ha.1, ha.2⟩, add_sub_cancel a x⟩
  · intro q hq
    simp only [coe_filter, Set.mem_ofPred_eq, mem_product] at hq ⊢
    refine ⟨hq.1.1, ?_⟩
    rw [← hq.2, add_sub_cancel_left]
    exact hq.1.2
  · intro a _
    rfl
  · intro q hq
    simp only [coe_filter, Set.mem_ofPred_eq, mem_product] at hq
    ext
    · rfl
    · simp only
      rw [← hq.2, add_sub_cancel_left]

lemma rep_comm (A B : Finset G) (x : G) : rep A B x = rep B A x := by
  unfold rep
  refine card_nbij' (fun a => x - a) (fun a => x - a) ?_ ?_ ?_ ?_ <;> intro a ha <;>
    simp_all [sub_sub_cancel]

lemma rep_union_left {X Y : Finset G} (h : Disjoint X Y) (Z : Finset G) (x : G) :
    rep (X ∪ Y) Z x = rep X Z x + rep Y Z x := by
  unfold rep
  rw [filter_union, card_union_of_disjoint (disjoint_filter_filter h)]

lemma rep_union_right (X : Finset G) {Y Z : Finset G} (h : Disjoint Y Z) (x : G) :
    rep X (Y ∪ Z) x = rep X Y x + rep X Z x := by
  rw [rep_comm, rep_union_left h, rep_comm Y, rep_comm Z]

lemma rep_le_card_left (A B : Finset G) (x : G) : rep A B x ≤ A.card := card_filter_le _ _

lemma rep_le_card_right (A B : Finset G) (x : G) : rep A B x ≤ B.card := by
  rw [rep_comm]; exact rep_le_card_left _ _ _

/-- The Dyson-type split of the representation function. -/
lemma rep_split (A B : Finset G) (x : G) :
    rep A B x = rep (A ∩ B) (A ∪ B) x + rep (A \ B) (B \ A) x := by
  have hA : A = (A ∩ B) ∪ (A \ B) := by
    ext y; simp only [mem_union, mem_inter, mem_sdiff]; tauto
  have hB : B = (A ∩ B) ∪ (B \ A) := by
    ext y; simp only [mem_union, mem_inter, mem_sdiff]; tauto
  have hAB : A ∪ B = B ∪ (A \ B) := by
    ext y; simp only [mem_union, mem_sdiff]; tauto
  have d1 : Disjoint (A ∩ B) (A \ B) := disjoint_left.2 fun y h1 h2 =>
    (mem_sdiff.1 h2).2 (mem_inter.1 h1).2
  have d2 : Disjoint (A ∩ B) (B \ A) := disjoint_left.2 fun y h1 h2 =>
    (mem_sdiff.1 h2).2 (mem_inter.1 h1).1
  have d3 : Disjoint B (A \ B) := disjoint_left.2 fun y h1 h2 => (mem_sdiff.1 h2).2 h1
  have e1 : rep A B x = rep (A ∩ B) B x + rep (A \ B) B x := by
    have h := rep_union_left d1 B x
    rwa [← hA] at h
  have e2 : rep (A \ B) B x = rep (A \ B) (A ∩ B) x + rep (A \ B) (B \ A) x := by
    have h := rep_union_right (A \ B) d2 x
    rwa [← hB] at h
  have e3 : rep (A ∩ B) (A ∪ B) x = rep (A ∩ B) B x + rep (A ∩ B) (A \ B) x := by
    have h := rep_union_right (A ∩ B) d3 x
    rwa [← hAB] at h
  have e4 : rep (A \ B) (A ∩ B) x = rep (A ∩ B) (A \ B) x := rep_comm _ _ _
  omega

lemma rep_image_add (A B : Finset G) (e x : G) :
    rep (A.image (· + e)) B x = rep A B (x - e) := by
  unfold rep
  rw [filter_image, card_image_of_injective _ (add_left_injective e)]
  congr 1
  apply filter_congr
  intro a _
  rw [sub_add_eq_sub_sub, sub_right_comm]

variable [Fintype G]

lemma sum_rep (A B : Finset G) : ∑ x, rep A B x = A.card * B.card := by
  simp only [rep, card_filter]
  rw [sum_comm]
  have h : ∀ a ∈ A, ∑ x : G, (if x - a ∈ B then 1 else 0) = B.card := by
    intro a _
    rw [Fintype.sum_equiv (Equiv.subRight a) (fun x => if x - a ∈ B then 1 else 0)
      (fun y => if y ∈ B then 1 else 0) (fun x => rfl)]
    simp
  rw [sum_congr rfl h, sum_const, smul_eq_mul]

/-- `S t A B = ∑_x min t (r_{A,B}(x))`. -/
def S (t : ℕ) (A B : Finset G) : ℕ := ∑ x, min t (rep A B x)

/-- The number of `x` with at least `i` representations. -/
def N (i : ℕ) (A B : Finset G) : ℕ := (univ.filter fun x => i ≤ rep A B x).card

lemma sum_N (t : ℕ) (A B : Finset G) : ∑ i ∈ Icc 1 t, N i A B = S t A B := by
  simp only [N, S, card_filter]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [← card_filter]
  have : (Icc 1 t).filter (fun i => i ≤ rep A B x) = Icc 1 (min t (rep A B x)) := by
    ext i; simp only [mem_filter, mem_Icc, le_min_iff]; omega
  rw [this, Nat.card_Icc, Nat.add_sub_cancel]

lemma S_comm (t : ℕ) (A B : Finset G) : S t A B = S t B A := by
  simp only [S, rep_comm A B]

lemma S_image_add (t : ℕ) (A B : Finset G) (e : G) : S t (A.image (· + e)) B = S t A B := by
  simp only [S, rep_image_add]
  exact Fintype.sum_equiv (Equiv.subRight e) _ _ (fun x => rfl)

lemma S_of_card_right_le {t : ℕ} (A B : Finset G) (h : B.card ≤ t) : S t A B = A.card * B.card := by
  rw [S, ← sum_rep]
  exact sum_congr rfl fun x _ => min_eq_right ((rep_le_card_right A B x).trans h)

lemma S_of_card_left_le {t : ℕ} (A B : Finset G) (h : A.card ≤ t) : S t A B = A.card * B.card := by
  rw [S_comm, S_of_card_right_le B A h, mul_comm]

lemma S_split {t u : ℕ} (hu : u ≤ t) (A B : Finset G) :
    S u (A ∩ B) (A ∪ B) + S (t - u) (A \ B) (B \ A) ≤ S t A B := by
  simp only [S]
  rw [← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  rw [rep_split A B x]
  simp only [Nat.min_def]
  split_ifs <;> omega

/-- If `|A| + |B| ≥ |G| + t`, every element has at least `t` representations. -/
lemma le_rep_of_card {t : ℕ} (A B : Finset G) (h : Fintype.card G + t ≤ A.card + B.card) (x : G) :
    t ≤ rep A B x := by
  have hC : (B.image fun b => x - b).card = B.card :=
    card_image_of_injective _ (sub_right_injective)
  have hEq : A.filter (fun a => x - a ∈ B) = A ∩ B.image (fun b => x - b) := by
    ext a
    simp only [mem_filter, mem_inter, mem_image]
    constructor
    · rintro ⟨ha, hb⟩
      exact ⟨ha, x - a, hb, sub_sub_cancel x a⟩
    · rintro ⟨ha, b, hb, rfl⟩
      exact ⟨ha, by rw [sub_sub_cancel]; exact hb⟩
  have hU := card_union_add_card_inter A (B.image fun b => x - b)
  have hle : (A ∪ B.image fun b => x - b).card ≤ Fintype.card G := card_le_univ _
  unfold rep
  rw [hEq]
  omega

lemma S_full {t : ℕ} (A B : Finset G) (h : Fintype.card G + t ≤ A.card + B.card) :
    S t A B = t * Fintype.card G := by
  rw [S]
  rw [sum_congr rfl fun x _ => min_eq_left (le_rep_of_card A B h x)]
  rw [sum_const, card_univ, smul_eq_mul, mul_comm]

end General

section ZModP

variable {p : ℕ} [hp : Fact p.Prime]

/-- Some translate of `A` meets `B` without containing it (uses Cauchy–Davenport). -/
lemma exists_translate (A B : Finset (ZMod p)) (hA : A.Nonempty) (hB : 2 ≤ B.card)
    (hAp : A.card < p) :
    ∃ e : ZMod p, (A.image (· + e) ∩ B).Nonempty ∧ ¬ B ⊆ A.image (· + e) := by
  by_contra hcon
  simp only [not_exists, not_and, not_not] at hcon
  have hBne : B.Nonempty := card_pos.1 (by omega)
  obtain ⟨b₀, hb₀⟩ := hBne
  set B' := B.image (· - b₀) with hB'
  have hB'card : B'.card = B.card := card_image_of_injective _ (sub_left_injective)
  have hsub : A + B' ⊆ A := by
    intro y hy
    obtain ⟨a, ha, d, hd, rfl⟩ := mem_add.1 hy
    obtain ⟨b, hb, rfl⟩ := mem_image.1 hd
    have hne : (A.image (· + (b₀ - a)) ∩ B).Nonempty :=
      ⟨b₀, mem_inter.2 ⟨mem_image.2 ⟨a, ha, by abel⟩, hb₀⟩⟩
    obtain ⟨a₂, ha₂, h₂⟩ := mem_image.1 (hcon (b₀ - a) hne hb)
    have : a + (b - b₀) = a₂ := by rw [← h₂]; abel
    simpa only [this] using ha₂
  have hB'ne : B'.Nonempty := card_pos.1 (by omega)
  have hcd := ZMod.cauchy_davenport hp.out hA hB'ne
  have := card_le_card hsub
  rw [hB'card] at hcd
  rcases min_le_iff.1 (hcd.trans this) with h | h <;> omega

/-- `S_t(A, B) ≥ t * min p (|A| + |B| - t)` for `t ≤ |A|, |B|`, by induction on `|B|`. -/
theorem le_S : ∀ (n : ℕ) (A B : Finset (ZMod p)) (t : ℕ), B.card ≤ n → t ≤ A.card →
    t ≤ B.card → t * min p (A.card + B.card - t) ≤ S t A B := by
  intro n
  induction n with
  | zero =>
    intro A B t hn _ hB
    have : t = 0 := by omega
    simp [this]
  | succ n ih =>
    intro A B t hn hA hB
    have hcardG : Fintype.card (ZMod p) = p := ZMod.card p
    -- the sumset covers everything
    by_cases hbig : p ≤ A.card + B.card - t
    · have hS := S_full (t := t) A B (by rw [hcardG]; omega)
      rw [hS, hcardG]
      exact Nat.mul_le_mul_left _ (min_le_left _ _)
    rw [not_le] at hbig
    -- `|B| = t`
    by_cases hBt : B.card ≤ t
    · rw [S_of_card_right_le A B hBt, min_eq_right hbig.le]
      have : B.card = t := le_antisymm hBt hB
      rw [this, Nat.add_sub_cancel, mul_comm]
    rw [not_le] at hBt
    -- `t = 0`
    rcases Nat.eq_zero_or_pos t with ht0 | ht0
    · simp [ht0]
    have hAne : A.Nonempty := card_pos.1 (by omega)
    obtain ⟨e, hne, hnsub⟩ := exists_translate A B hAne (by omega) (by omega)
    have hA'card : (A.image (· + e)).card = A.card := card_image_of_injective _ (add_left_injective e)
    rw [← S_image_add t A B e, ← hA'card]
    rw [← hA'card] at hA hbig
    clear hA'card
    generalize A.image (· + e) = A' at hne hnsub hA hbig ⊢
    -- sizes
    set v := (A' ∩ B).card with hv
    have hv1 : 1 ≤ v := card_pos.2 hne
    have hvB : v < B.card := by
      refine card_lt_card ⟨inter_subset_right, fun h => hnsub ?_⟩
      exact fun y hy => (mem_inter.1 (h hy)).1
    have hUI := card_union_add_card_inter A' B
    have hAd := card_sdiff_add_card_inter A' B
    have hBd := card_sdiff_add_card_inter B A'
    rw [inter_comm B A'] at hBd
    rcases le_or_gt t v with htv | htv
    · -- `t ≤ |A' ∩ B|`: drop the second part
      have hsplit := S_split (le_refl t) A' B
      have hih := ih (A' ∪ B) (A' ∩ B) t (by omega) (by
        have := card_le_card (subset_union_left (s₁ := A') (s₂ := B)); omega) htv
      rw [S_comm] at hih
      rw [hUI] at hih
      omega
    · -- `|A' ∩ B| < t`: the first part is exact, induct on the second
      have hsplit := S_split htv.le A' B
      have h1 : S v (A' ∩ B) (A' ∪ B) = v * (A' ∪ B).card :=
        S_of_card_left_le _ _ (le_refl _)
      have hih := ih (A' \ B) (B \ A') (t - v) (by omega) (by omega) (by omega)
      have hm1 : min p ((A' \ B).card + (B \ A').card - (t - v)) =
          (A' \ B).card + (B \ A').card - (t - v) := min_eq_right (by omega)
      have hm2 : min p (A'.card + B.card - t) = A'.card + B.card - t := min_eq_right hbig.le
      rw [hm1] at hih
      rw [hm2]
      -- arithmetic: v (a + b - v) + (t - v)(a + b - v - t) = t (a + b - t)
      have key : t * (A'.card + B.card - t) =
          v * (A' ∪ B).card + (t - v) * ((A' \ B).card + (B \ A').card - (t - v)) := by
        have e1 : (A' ∪ B).card = A'.card + B.card - v := by omega
        have e2 : (A' \ B).card + (B \ A').card - (t - v) = A'.card + B.card - v - t := by omega
        rw [e1, e2]
        obtain ⟨w, hw⟩ : ∃ w, A'.card + B.card = t + v + w := ⟨A'.card + B.card - t - v, by omega⟩
        rw [hw, show t + v + w - t = v + w by omega, show t + v + w - v = t + w by omega,
          show t + w - t = w by omega]
        obtain ⟨d, hd⟩ : ∃ d, t = v + d := ⟨t - v, by omega⟩
        rw [hd, show v + d - v = d by omega]
        ring
      rw [key, ← h1]
      omega

/-- **Pollard's theorem.** For `A, B ⊆ ℤ/pℤ` and `t ≤ |A|, |B|`,
`∑_{i=1}^t N_i(A,B) ≥ t * min(p, |A| + |B| - t)`, where `N_i(A,B)` is the number of elements with
at least `i` representations `a + b`. -/
theorem pollard (A B : Finset (ZMod p)) (t : ℕ) (hA : t ≤ A.card) (hB : t ≤ B.card) :
    t * min p (A.card + B.card - t) ≤ ∑ i ∈ Icc 1 t, N i A B := by
  rw [sum_N]
  exact le_S B.card A B t le_rfl hA hB

/-- The same statement with `N_i` written out over pairs `(a, b) ∈ A × B`. -/
theorem pollard_pairs (A B : Finset (ZMod p)) (t : ℕ) (hA : t ≤ A.card) (hB : t ≤ B.card) :
    t * min p (A.card + B.card - t) ≤
      ∑ i ∈ Icc 1 t, (univ.filter fun x : ZMod p =>
        i ≤ ((A ×ˢ B).filter fun q => q.1 + q.2 = x).card).card := by
  simpa only [N, rep_eq_card_pairs] using pollard A B t hA hB

end ZModP

/-- Control: in `ℤ/5ℤ` the bound is attained by `A = B = {0, 1}`, `t = 2` (so it cannot be raised by one
there), and it fails for `A = {0, 1, 2}`, `B = {0}`, `t = 2`, where `t ≤ |B|` is violated. -/
theorem control :
    ∑ i ∈ Icc 1 2, N i ({0, 1} : Finset (ZMod 5)) {0, 1} = 2 * min 5 (2 + 2 - 2) ∧
      ∑ i ∈ Icc 1 2, N i ({0, 1, 2} : Finset (ZMod 5)) {0} < 2 * min 5 (3 + 1 - 2) := by
  constructor <;> decide

end GraphClassics.Pollard
