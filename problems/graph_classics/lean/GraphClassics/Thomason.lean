import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.ZMod.Basic
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Data.Fintype.Perm

/-!
# Smith's theorem and Thomason's lollipop argument

Smith's theorem (published by Tutte, 1946): in a cubic graph, every edge lies on an even number of
Hamiltonian cycles. Thomason (1978) proved it for every graph in which all degrees are odd.

A Hamiltonian cycle `u v … w u` through the edge `uv`, read from `u` towards `v`, is a bijection
`σ : Fin n ≃ V` with `σ 0 = u`, `σ 1 = v`, consecutive vertices adjacent, and `σ (n − 1)` adjacent
to `u`; each Hamiltonian cycle through `uv` (as a set of edges) gives exactly one such `σ`. So
the statements count these bijections:

* `GraphClassics.Thomason.even_card_hamiltonian_of_odd`: if every degree is odd and `n ≥ 3`, the
  number of such `σ` is even;
* `GraphClassics.Thomason.even_card_hamiltonian_of_cubic`: Smith's theorem, the cubic case.

## Proof (Thomason's lollipop)

Let `P` be the Hamiltonian paths `σ` starting `u, v`, and `w = σ (n − 1)` the end. For a
neighbour `σ i` of `w` with `1 ≤ i ≤ n − 3`, reversing the block after position `i` gives a new
path in `P` (a Pósa rotation), ending at `σ (i + 1)`; rotating it again at `i` gives back `σ`.
So the rotations form a graph on `P` whose vertex `σ` has degree `deg w − 1 − [w ~ u]`: the
neighbour `σ (n − 2)` of `w` and the neighbour `u = σ 0` are excluded. With `deg w` odd this
degree is congruent to `[w ~ u]` mod 2, and the handshake lemma for the rotation graph makes the
number of paths with `w ~ u`, the Hamiltonian cycles, even.
-/

open Finset

namespace GraphClassics.Thomason

/-- Reverse the positions after `i` in `Fin n`. -/
def rev (n i : ℕ) (j : Fin n) : Fin n :=
  if h : j.1 ≤ i then j else ⟨n + i - j.1, by have := j.2; omega⟩

lemma rev_of_le {n i : ℕ} {j : Fin n} (h : j.1 ≤ i) : rev n i j = j := by
  simp [rev, h]

lemma rev_val_of_lt {n i : ℕ} {j : Fin n} (h : i < j.1) : (rev n i j).1 = n + i - j.1 := by
  simp [rev, show ¬ j.1 ≤ i by omega]

lemma rev_rev (n i : ℕ) (j : Fin n) : rev n i (rev n i j) = j := by
  by_cases h : j.1 ≤ i
  · rw [rev_of_le h, rev_of_le h]
  · have hj := j.2
    have h1 : i < (rev n i j).1 := by rw [rev_val_of_lt (by omega)]; omega
    ext
    rw [rev_val_of_lt h1, rev_val_of_lt (by omega)]
    omega

/-- The reversal as a permutation. -/
def revPerm (n i : ℕ) : Equiv.Perm (Fin n) :=
  Function.Involutive.toPerm _ (rev_rev n i)

set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The Pósa rotation of `σ` at `i`: the positions after `i` are reversed. -/
def rot {n : ℕ} (σ : Fin n ≃ V) (i : ℕ) : Fin n ≃ V := (revPerm n i).trans σ

lemma rot_apply {n : ℕ} (σ : Fin n ≃ V) (i : ℕ) (j : Fin n) : rot σ i j = σ (rev n i j) := rfl

lemma rot_rot {n : ℕ} (σ : Fin n ≃ V) (i : ℕ) : rot (rot σ i) i = σ := by
  ext j
  simp [rot_apply, rev_rev]

/-- In a parity count, a predicate on `Fin n` that holds at most at the single position `c`. -/
lemma card_filter_val_eq {n : ℕ} (q : Fin n → Prop) [DecidablePred q] (c : ℕ) (hc : c < n) :
    #{i : Fin n | q i ∧ i.1 = c} = if q ⟨c, hc⟩ then 1 else 0 := by
  split_ifs with h
  · rw [card_eq_one]
    refine ⟨⟨c, hc⟩, ?_⟩
    ext i
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    constructor
    · rintro ⟨-, hi⟩
      exact Fin.ext hi
    · rintro rfl
      exact ⟨h, rfl⟩
  · rw [card_eq_zero, filter_eq_empty_iff]
    rintro i - ⟨hq, hi⟩
    exact h (by rwa [show (⟨c, hc⟩ : Fin n) = i from Fin.ext hi.symm])

/-- **Thomason (1978)**: if every vertex has odd degree and there are at least three vertices,
then for any vertices `u`, `v` the number of Hamiltonian cycles `u v … w u`, listed as bijections
`σ : Fin n ≃ V` starting `u, v`, is even. -/
theorem even_card_hamiltonian_of_odd (hodd : ∀ x, Odd (G.degree x))
    (hn : 3 ≤ Fintype.card V) (u v : V) :
    Even #{σ : Fin (Fintype.card V) ≃ V | (σ.symm u).1 = 0 ∧ (σ.symm v).1 = 1 ∧
      (∀ i j : Fin (Fintype.card V), j.1 = i.1 + 1 → G.Adj (σ i) (σ j)) ∧
      ∀ j : Fin (Fintype.card V), j.1 = Fintype.card V - 1 → G.Adj (σ j) u} := by
  classical
  set n := Fintype.card V with hn_def
  set L : Fin n := ⟨n - 1, by omega⟩ with hL
  let HP : (Fin n ≃ V) → Prop := fun σ => (σ.symm u).1 = 0 ∧ (σ.symm v).1 = 1 ∧
    ∀ i j : Fin n, j.1 = i.1 + 1 → G.Adj (σ i) (σ j)
  set P := (univ : Finset (Fin n ≃ V)).filter HP with hP
  have hC : ((univ : Finset (Fin n ≃ V)).filter fun σ => (σ.symm u).1 = 0 ∧ (σ.symm v).1 = 1 ∧
      (∀ i j : Fin n, j.1 = i.1 + 1 → G.Adj (σ i) (σ j)) ∧
      ∀ j : Fin n, j.1 = n - 1 → G.Adj (σ j) u) = P.filter (fun σ => G.Adj (σ L) u) := by
    ext σ
    simp only [hP, HP, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨h1, h2, h3, h4⟩
      exact ⟨⟨h1, h2, h3⟩, h4 L rfl⟩
    · rintro ⟨⟨h1, h2, h3⟩, h4⟩
      exact ⟨h1, h2, h3, fun j hj => by rwa [show j = L from Fin.ext hj]⟩
  rw [hC]
  -- basic facts about paths in `P`
  have h0 : ∀ σ ∈ P, σ ⟨0, by omega⟩ = u := by
    intro σ hσ
    have := (mem_filter.1 hσ).2.1
    rw [← Equiv.eq_symm_apply]
    exact Fin.ext this.symm
  have hpath : ∀ σ ∈ P, ∀ i j : Fin n, j.1 = i.1 + 1 → G.Adj (σ i) (σ j) :=
    fun σ hσ => (mem_filter.1 hσ).2.2.2
  -- the admissible rotation points
  let I : (Fin n ≃ V) → Finset (Fin n) := fun σ =>
    univ.filter fun i => 1 ≤ i.1 ∧ i.1 + 2 < n ∧ G.Adj (σ i) (σ L)
  have hrotL : ∀ (σ : Fin n ≃ V) (i : Fin n) (hi : i.1 + 2 < n),
      rot σ i.1 L = σ ⟨i.1 + 1, by omega⟩ := by
    intro σ i hi
    rw [rot_apply]
    congr 1
    ext
    rw [rev_val_of_lt (show i.1 < L.1 from show i.1 < n - 1 by omega)]
    show n + i.1 - (n - 1) = i.1 + 1
    omega
  have hrot_mem : ∀ σ ∈ P, ∀ i ∈ I σ, rot σ i.1 ∈ P := by
    intro σ hσ i hi
    obtain ⟨hi1, hi2, hiw⟩ := (mem_filter.1 hi).2
    have hσ' := (mem_filter.1 hσ).2
    simp only [hP, HP, mem_filter, mem_univ, true_and]
    refine ⟨?_, ?_, ?_⟩
    · change ((revPerm n i.1).symm (σ.symm u)).1 = 0
      have : (revPerm n i.1).symm = revPerm n i.1 := by
        ext j
        simp [revPerm, Function.Involutive.toPerm]
      rw [this]
      change (rev n i.1 (σ.symm u)).1 = 0
      rw [rev_of_le (by omega)]
      exact hσ'.1
    · change ((revPerm n i.1).symm (σ.symm v)).1 = 1
      have : (revPerm n i.1).symm = revPerm n i.1 := by
        ext j
        simp [revPerm, Function.Involutive.toPerm]
      rw [this]
      change (rev n i.1 (σ.symm v)).1 = 1
      rw [rev_of_le (by omega)]
      exact hσ'.2.1
    · intro a b hab
      rw [rot_apply, rot_apply]
      have hb := b.2
      rcases Nat.lt_or_ge a.1 i.1 with ha | ha
      · rw [rev_of_le (show a.1 ≤ i.1 by omega), rev_of_le (show b.1 ≤ i.1 by omega)]
        exact hσ'.2.2 a b hab
      rcases Nat.eq_or_lt_of_le ha with ha | ha
      · rw [rev_of_le (show a.1 ≤ i.1 by omega)]
        have : rev n i.1 b = L := by
          ext
          rw [rev_val_of_lt (by omega)]
          simp [hL]
          omega
        rw [this, show a = i from Fin.ext ha.symm]
        exact hiw
      · have h1 := rev_val_of_lt (n := n) (i := i.1) (j := a) ha
        have h2 := rev_val_of_lt (n := n) (i := i.1) (j := b) (by omega)
        exact (hσ'.2.2 (rev n i.1 b) (rev n i.1 a) (by omega)).symm
  have hI_symm : ∀ σ ∈ P, ∀ i ∈ I σ, i ∈ I (rot σ i.1) := by
    intro σ hσ i hi
    obtain ⟨hi1, hi2, -⟩ := (mem_filter.1 hi).2
    refine mem_filter.2 ⟨mem_univ _, hi1, hi2, ?_⟩
    rw [hrotL σ i hi2, rot_apply, rev_of_le le_rfl]
    exact hpath σ hσ i _ rfl
  have hrot_ne : ∀ σ : Fin n ≃ V, ∀ i ∈ I σ, rot σ i.1 ≠ σ := by
    intro σ i hi h
    obtain ⟨-, hi2, -⟩ := (mem_filter.1 hi).2
    have h' : (rot σ i.1) L = σ L := congrArg (fun τ : Fin n ≃ V => τ L) h
    rw [hrotL σ i hi2] at h'
    have h'' : i.1 + 1 = n - 1 := Fin.ext_iff.1 (σ.injective h')
    omega
  have hrot_inj : ∀ σ : Fin n ≃ V, Set.InjOn (fun i : Fin n => rot σ i.1) (I σ) := by
    intro σ i hi i' hi' h
    obtain ⟨-, hi2, -⟩ := (mem_filter.1 hi).2
    obtain ⟨-, hi2', -⟩ := (mem_filter.1 hi').2
    have h' : (rot σ i.1) L = (rot σ i'.1) L := congrArg (fun τ : Fin n ≃ V => τ L) h
    rw [hrotL σ i hi2, hrotL σ i' hi2'] at h'
    have h'' : i.1 + 1 = i'.1 + 1 := Fin.ext_iff.1 (σ.injective h')
    exact Fin.ext (by omega)
  -- the rotation relation
  let R : (Fin n ≃ V) → (Fin n ≃ V) → Prop := fun σ τ => ∃ i ∈ I σ, τ = rot σ i.1
  have hdegR : ∀ σ ∈ P, P.filter (R σ) = (I σ).image (fun i => rot σ i.1) := by
    intro σ hσ
    ext τ
    simp only [mem_filter, mem_image, R]
    constructor
    · rintro ⟨-, i, hi, rfl⟩
      exact ⟨i, hi, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨hrot_mem σ hσ i hi, i, hi, rfl⟩
  -- the degree of `σ` in the rotation graph
  have hcount : ∀ σ ∈ P, #(I σ) + (if G.Adj (σ L) u then 1 else 0) + 1 = G.degree (σ L) := by
    intro σ hσ
    have hdeg : #{i : Fin n | G.Adj (σ i) (σ L)} = G.degree (σ L) := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      refine card_bij (fun i _ => σ i) (fun i hi => ?_) (fun _ _ _ _ h => σ.injective h)
        (fun x hx => ?_)
      · rw [SimpleGraph.mem_neighborFinset]
        exact (mem_filter.1 hi).2.symm
      · refine ⟨σ.symm x, ?_, by simp⟩
        rw [mem_filter]
        refine ⟨mem_univ _, ?_⟩
        rw [Equiv.apply_symm_apply]
        exact ((SimpleGraph.mem_neighborFinset _ _ _).1 hx).symm
    rw [← hdeg]
    set A := (univ : Finset (Fin n)).filter fun i => G.Adj (σ i) (σ L)
    have e1 := card_filter_add_card_filter_not (s := A) (fun i : Fin n => i.1 = 0)
    have e2 := card_filter_add_card_filter_not (s := A.filter fun i : Fin n => ¬ i.1 = 0)
      (fun i : Fin n => i.1 = n - 2)
    have e3 := card_filter_add_card_filter_not
      (s := (A.filter fun i : Fin n => ¬ i.1 = 0).filter fun i : Fin n => ¬ i.1 = n - 2)
      (fun i : Fin n => i.1 = n - 1)
    have c1 : #(A.filter fun i : Fin n => i.1 = 0) = if G.Adj (σ L) u then 1 else 0 := by
      rw [filter_filter, card_filter_val_eq (fun i => G.Adj (σ i) (σ L)) 0 (by omega)]
      rw [h0 σ hσ]
      simp only [G.adj_comm u]
    have c2 : #((A.filter fun i : Fin n => ¬ i.1 = 0).filter fun i : Fin n => i.1 = n - 2) = 1 := by
      rw [filter_filter, filter_filter]
      have := card_filter_val_eq (fun i : Fin n => G.Adj (σ i) (σ L) ∧ ¬ i.1 = 0) (n - 2)
        (by omega)
      rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨hpath σ hσ ⟨n - 2, by omega⟩ L
        (show n - 1 = n - 2 + 1 by omega), show ¬ n - 2 = 0 by omega⟩)] at this
      rw [← this]
      congr 1
      ext i
      simp [and_assoc]
    have c3 : #(((A.filter fun i : Fin n => ¬ i.1 = 0).filter fun i : Fin n => ¬ i.1 = n - 2).filter
        fun i : Fin n => i.1 = n - 1) = 0 := by
      rw [card_eq_zero, filter_eq_empty_iff]
      intro i hi hi1
      simp only [A, mem_filter, mem_univ, true_and] at hi
      have : i = L := Fin.ext hi1
      rw [this] at hi
      exact G.loopless.irrefl _ hi.1.1
    have c4 : (((A.filter fun i : Fin n => ¬ i.1 = 0).filter fun i : Fin n => ¬ i.1 = n - 2).filter
        fun i : Fin n => ¬ i.1 = n - 1) = I σ := by
      ext i
      simp only [A, I, mem_filter, mem_univ, true_and]
      have := i.2
      constructor
      · rintro ⟨⟨⟨h, h1⟩, h2⟩, h3⟩
        exact ⟨by omega, by omega, h⟩
      · rintro ⟨h1, h2, h⟩
        exact ⟨⟨⟨h, by omega⟩, by omega⟩, by omega⟩
    rw [c4, c3] at e3
    rw [c2, ← e3] at e2
    rw [c1, ← e2] at e1
    omega
  -- handshake in the rotation graph
  have hpairs : Even #((P ×ˢ P).filter fun p => R p.1 p.2) := by
    rw [← ZMod.natCast_eq_zero_iff_even, card_eq_sum_ones, Nat.cast_sum, Nat.cast_one]
    refine sum_involution (fun p _ => p.swap) (fun _ _ => by decide) (fun p hp _ => ?_)
      (fun p hp => ?_) (fun _ _ => Prod.swap_swap _)
    · simp only [mem_filter, mem_product] at hp
      obtain ⟨-, i, hi, h⟩ := hp
      intro hs
      have : p.1 = p.2 := (congrArg Prod.snd hs)
      exact hrot_ne p.1 i hi (h.symm.trans this.symm)
    · simp only [mem_filter, mem_product] at hp ⊢
      obtain ⟨⟨h1, h2⟩, i, hi, h⟩ := hp
      refine ⟨⟨h2, h1⟩, i, ?_, ?_⟩
      · show i ∈ I p.2
        rw [h]
        exact hI_symm p.1 h1 i hi
      · show p.1 = rot p.2 i.1
        rw [h, rot_rot]
  have hsum : #((P ×ˢ P).filter fun p => R p.1 p.2) = ∑ σ ∈ P, #(I σ) := by
    rw [card_filter, sum_product]
    refine sum_congr rfl fun σ hσ => ?_
    rw [← card_filter, hdegR σ hσ, card_image_of_injOn (hrot_inj σ)]
  -- conclude mod 2
  rw [← ZMod.natCast_eq_zero_iff_even] at hpairs ⊢
  rw [hsum, Nat.cast_sum] at hpairs
  rw [card_filter, Nat.cast_sum]
  refine Eq.trans ?_ hpairs
  refine sum_congr rfl fun σ hσ => ?_
  have h1 := hcount σ hσ
  obtain ⟨k, hk⟩ := hodd (σ L)
  have h2 : (#(I σ) : ZMod 2) + ((if G.Adj (σ L) u then 1 else 0 : ℕ) : ZMod 2) = 0 := by
    have : #(I σ) + (if G.Adj (σ L) u then 1 else 0) = 2 * k := by omega
    rw [← Nat.cast_add, this, Nat.cast_mul, show ((2 : ℕ) : ZMod 2) = 0 from rfl, zero_mul]
  split_ifs at h2 ⊢ with ha
  · have : (#(I σ) : ZMod 2) = -((1 : ℕ) : ZMod 2) := eq_neg_of_add_eq_zero_left h2
    rw [this]
    decide
  · rw [Nat.cast_zero, add_zero] at h2
    rw [h2, Nat.cast_zero]

/-- **Smith's theorem**: in a cubic graph on at least three vertices, every edge `uv` lies on an
even number of Hamiltonian cycles (each listed once, as a bijection `Fin n ≃ V` starting `u, v`). -/
theorem even_card_hamiltonian_of_cubic (h3 : G.IsRegularOfDegree 3) (hn : 3 ≤ Fintype.card V)
    (u v : V) :
    Even #{σ : Fin (Fintype.card V) ≃ V | (σ.symm u).1 = 0 ∧ (σ.symm v).1 = 1 ∧
      (∀ i j : Fin (Fintype.card V), j.1 = i.1 + 1 → G.Adj (σ i) (σ j)) ∧
      ∀ j : Fin (Fintype.card V), j.1 = Fintype.card V - 1 → G.Adj (σ j) u} :=
  even_card_hamiltonian_of_odd G (fun x => by rw [h3 x]; decide) hn u v

/- Sanity check of the statement, by `decide`: the edge `01` of `K₄` lies on two Hamiltonian
cycles, `0 1 2 3` and `0 1 3 2`, so the count is `2`, not `0`. -/
example : #{σ : Fin 4 ≃ Fin 4 | (σ.symm 0).1 = 0 ∧ (σ.symm 1).1 = 1 ∧
    (∀ i j : Fin 4, j.1 = i.1 + 1 → (⊤ : SimpleGraph (Fin 4)).Adj (σ i) (σ j)) ∧
    ∀ j : Fin 4, j.1 = 4 - 1 → (⊤ : SimpleGraph (Fin 4)).Adj (σ j) 0} = 2 := by
  decide

end GraphClassics.Thomason
