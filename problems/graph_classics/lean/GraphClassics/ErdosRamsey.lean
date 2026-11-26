import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Data.Sym.Card
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

/-!
# Erdős's lower bound for diagonal Ramsey numbers

* `exists_cliqueFree_compl_cliqueFree_of_two_mul_choose_lt`: if `2 C(n, k) < 2 ^ C(k, 2)`, some
  graph on `n` vertices has no `k`-clique and no independent set of size `k` (Erdős 1947).
* `exists_cliqueFree_compl_cliqueFree_of_sq_le`: for `k ≥ 3` and `n² ≤ 2^k` there is such a
  graph; that is, `R(k, k) > 2^(k/2)`.

## Proof

Count edge sets. Those containing all `C(k, 2)` pairs of a fixed `k`-set number
`2^(N - C(k,2))`, where `N` is the number of possible pairs, and so do those avoiding them. If
every edge set had a `k`-clique or a `k`-independent set, then
`2^N ≤ C(n, k) · 2 · 2^(N - C(k,2))`, contradicting the hypothesis.
-/

namespace GraphClassics.ErdosRamsey

open Finset SimpleGraph

variable {β : Type*} [Fintype β] [DecidableEq β]

lemma card_filter_disjoint (A : Finset β) :
    #(univ.filter fun T : Finset β => Disjoint A T) = 2 ^ (Fintype.card β - #A) := by
  have : (univ.filter fun T : Finset β => Disjoint A T) = Aᶜ.powerset := by
    ext T
    simp [Finset.subset_compl_iff_disjoint_left]
  rw [this, card_powerset, card_compl]

lemma card_filter_superset (A : Finset β) :
    #(univ.filter fun T : Finset β => A ⊆ T) = 2 ^ (Fintype.card β - #A) := by
  have : (univ.filter fun T : Finset β => A ⊆ T) =
      (univ.filter fun T : Finset β => Disjoint A T).image compl := by
    ext T
    simp only [mem_filter, mem_univ, true_and, mem_image]
    constructor
    · intro h
      exact ⟨Tᶜ, by rwa [disjoint_compl_right_iff], compl_compl T⟩
    · rintro ⟨U, hU, rfl⟩
      rwa [← disjoint_compl_right_iff, compl_compl]
  rw [this, card_image_of_injective _ compl_injective, card_filter_disjoint]

/-- The pairs of distinct elements of `S`. -/
def pairs {α : Type*} [DecidableEq α] (S : Finset α) : Finset (Sym2 α) :=
  S.offDiag.image Sym2.mk.uncurry

lemma mk_mem_pairs {α : Type*} [DecidableEq α] {S : Finset α} {a b : α} (ha : a ∈ S) (hb : b ∈ S)
    (hab : a ≠ b) : s(a, b) ∈ pairs S :=
  mem_image.mpr ⟨(a, b), mem_offDiag.mpr ⟨ha, hb, hab⟩, rfl⟩

lemma exists_of_mem_pairs {α : Type*} [DecidableEq α] {S : Finset α} {e : Sym2 α}
    (he : e ∈ pairs S) : ∃ a b, a ∈ S ∧ b ∈ S ∧ a ≠ b ∧ e = s(a, b) := by
  obtain ⟨⟨a, b⟩, hab, rfl⟩ := mem_image.mp he
  obtain ⟨ha, hb, hne⟩ := mem_offDiag.mp hab
  exact ⟨a, b, ha, hb, hne, rfl⟩

end GraphClassics.ErdosRamsey

open GraphClassics.ErdosRamsey Finset SimpleGraph in
/-- **Erdős's lower bound**: if `2 C(n, k) < 2 ^ C(k, 2)`, some graph on `n` vertices has neither
a `k`-clique nor an independent set of size `k`, so `R(k, k) > n`. -/
theorem exists_cliqueFree_compl_cliqueFree_of_two_mul_choose_lt (n k : ℕ)
    (h : 2 * n.choose k < 2 ^ k.choose 2) :
    ∃ G : SimpleGraph (Fin n), G.CliqueFree k ∧ Gᶜ.CliqueFree k := by
  classical
  by_contra hall
  push Not at hall
  set N := Fintype.card (Sym2 (Fin n))
  set F := (univ : Finset (Fin n)).powersetCard k
  -- every edge set contains or avoids all pairs of some `k`-set
  have hcover : (univ : Finset (Finset (Sym2 (Fin n)))) ⊆ F.biUnion fun S =>
      (univ.filter fun T => pairs S ⊆ T) ∪ (univ.filter fun T => Disjoint (pairs S) T) := by
    intro T _
    let G : SimpleGraph (Fin n) := fromEdgeSet (T : Set (Sym2 (Fin n)))
    by_cases hG : G.CliqueFree k
    · have hc := hall G hG
      simp only [CliqueFree, not_forall, not_not] at hc
      obtain ⟨S, hS⟩ := hc
      refine mem_biUnion.mpr ⟨S, mem_powersetCard.mpr ⟨subset_univ _, hS.2⟩, ?_⟩
      refine mem_union_right _ (mem_filter.mpr ⟨mem_univ _, ?_⟩)
      rw [Finset.disjoint_left]
      intro e he heT
      obtain ⟨a, b, ha, hb, hab, rfl⟩ := exists_of_mem_pairs he
      have := hS.1 ha hb hab
      rw [compl_adj] at this
      exact this.2 ((fromEdgeSet_adj _).mpr ⟨heT, hab⟩)
    · simp only [CliqueFree, not_forall, not_not] at hG
      obtain ⟨S, hS⟩ := hG
      refine mem_biUnion.mpr ⟨S, mem_powersetCard.mpr ⟨subset_univ _, hS.2⟩, ?_⟩
      refine mem_union_left _ (mem_filter.mpr ⟨mem_univ _, ?_⟩)
      intro e he
      obtain ⟨a, b, ha, hb, hab, rfl⟩ := exists_of_mem_pairs he
      exact ((fromEdgeSet_adj _).mp (hS.1 ha hb hab)).1
  have hpairs : ∀ S ∈ F, #(pairs S) = k.choose 2 := fun S hS => by
    rw [pairs, Sym2.card_image_offDiag, (mem_powersetCard.mp hS).2]
  have hle := card_le_card hcover
  rw [card_univ, Fintype.card_finset] at hle
  have hsum := hle.trans (card_biUnion_le.trans (sum_le_sum fun S _ => card_union_le _ _))
  rw [sum_congr rfl fun S hS => by rw [card_filter_superset, card_filter_disjoint, hpairs S hS],
    sum_const, card_powersetCard, card_univ, Fintype.card_fin, smul_eq_mul] at hsum
  -- arithmetic
  have hpos : 0 < n.choose k := by
    by_contra h0
    push Not at h0
    rw [Nat.le_zero.mp h0, zero_mul] at hsum
    exact absurd hsum (Nat.not_le.mpr (Nat.two_pow_pos _))
  obtain ⟨S, hS⟩ : F.Nonempty := by
    rw [← card_pos, card_powersetCard, card_univ, Fintype.card_fin]; exact hpos
  have hkN : k.choose 2 ≤ N := by rw [← hpairs S hS]; exact card_le_univ _
  have key : 2 ^ N = 2 ^ k.choose 2 * 2 ^ (N - k.choose 2) := by
    rw [← pow_add, Nat.add_sub_cancel' hkN]
  have hpow : 0 < 2 ^ (N - k.choose 2) := Nat.two_pow_pos _
  have : n.choose k * (2 ^ (N - k.choose 2) + 2 ^ (N - k.choose 2)) =
      (2 * n.choose k) * 2 ^ (N - k.choose 2) := by ring
  rw [this, key] at hsum
  exact absurd (Nat.le_of_mul_le_mul_right hsum hpow) (Nat.not_le.mpr h)

lemma GraphClassics.ErdosRamsey.sq_factorial_gt (k : ℕ) (hk : 3 ≤ k) :
    2 ^ (k + 2) < k.factorial ^ 2 := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    rw [Nat.factorial_succ, mul_pow, pow_succ]
    have h4 : 4 ≤ (k + 1) ^ 2 := Nat.pow_le_pow_left (show 2 ≤ k + 1 by omega) 2
    have hp : 0 < 2 ^ (k + 2) := Nat.two_pow_pos _
    calc 2 ^ (k + 2) * 2 < 2 ^ (k + 2) * 4 := by omega
      _ ≤ k.factorial ^ 2 * 4 := Nat.mul_le_mul_right 4 ih.le
      _ ≤ k.factorial ^ 2 * (k + 1) ^ 2 := Nat.mul_le_mul_left _ h4
      _ = (k + 1) ^ 2 * k.factorial ^ 2 := by ring

open GraphClassics.ErdosRamsey in
/-- **Erdős's lower bound**, explicit form: for `k ≥ 3` and `n² ≤ 2^k` some graph on `n` vertices
has neither a `k`-clique nor an independent set of size `k`; that is, `R(k, k) > 2^(k/2)`. -/
theorem exists_cliqueFree_compl_cliqueFree_of_sq_le (n k : ℕ) (hk : 3 ≤ k) (hn : n ^ 2 ≤ 2 ^ k) :
    ∃ G : SimpleGraph (Fin n), G.CliqueFree k ∧ Gᶜ.CliqueFree k := by
  apply exists_cliqueFree_compl_cliqueFree_of_two_mul_choose_lt
  -- `(2 C(n,k))² k!² ≤ 4 n^(2k) ≤ 4 · 2^(k²) < 2^(k(k-1)) k!²`
  have h1 : n.choose k * k.factorial ≤ n ^ k := by
    rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
    exact Nat.descFactorial_le_pow n k
  have h2 : n ^ (2 * k) ≤ 2 ^ (k * k) := by
    rw [pow_mul, pow_mul]
    exact Nat.pow_le_pow_left hn k
  have h3 := sq_factorial_gt k hk
  have hc : 2 * k.choose 2 = k * (k - 1) := by
    rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self k).two_dvd]
  have hkk : k * k + 2 = k * (k - 1) + (k + 2) := by
    cases k with
    | zero => omega
    | succ k => simp only [Nat.add_sub_cancel]; ring
  have key : (2 * n.choose k) ^ 2 * k.factorial ^ 2 < (2 ^ k.choose 2) ^ 2 * k.factorial ^ 2 := by
    calc (2 * n.choose k) ^ 2 * k.factorial ^ 2 = 4 * (n.choose k * k.factorial) ^ 2 := by ring
      _ ≤ 4 * (n ^ k) ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h1 2)
      _ = 4 * n ^ (2 * k) := by ring
      _ ≤ 4 * 2 ^ (k * k) := Nat.mul_le_mul_left _ h2
      _ = 2 ^ (k * (k - 1)) * 2 ^ (k + 2) := by rw [← pow_add, ← hkk, pow_add]; ring
      _ < 2 ^ (k * (k - 1)) * k.factorial ^ 2 :=
          Nat.mul_lt_mul_of_pos_left h3 (Nat.two_pow_pos _)
      _ = (2 ^ k.choose 2) ^ 2 * k.factorial ^ 2 := by rw [← pow_mul, mul_comm _ 2, hc]
  have := lt_of_mul_lt_mul_right key (Nat.zero_le _)
  exact lt_of_pow_lt_pow_left₀ 2 (Nat.zero_le _) this
