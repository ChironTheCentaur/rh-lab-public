import GraphClassics.Szele
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Ring

/-!
# Tournaments without large transitive subtournaments

If `n (n - 1) ⋯ (n - k + 1) < 2^C(k, 2)`, some tournament on `n` vertices has no transitive
subtournament on `k` vertices (Erdős and Moser 1964):
`GraphClassics.Szele.exists_tournament_not_transitive`. With the lower bound in `TransitiveSub.lean` this pins the largest transitive
subtournament guaranteed in every `n`-tournament between `log₂ n + 1` and about `2 log₂ n + 1`.

A transitive subtournament on `k` vertices is an embedding `f : Fin k ↪ V` with `R (f i) (f j)`
for all `i < j`.

## Proof

Orient pairs by the bits `o` as in `Szele.lean`. A fixed embedding `f` is transitive exactly when
the `C(k, 2)` distinct bits at its pairs take prescribed values, so for at most a `2^(-C(k, 2))`
fraction of all `o`. There are `n (n - 1) ⋯ (n - k + 1)` embeddings, so if that is less than
`2^C(k, 2)`, some `o` makes none of them transitive.
-/

open Finset

namespace GraphClassics.Szele

variable {m k : ℕ}

/-- The keys of the ordered pairs of `f`. -/
def pairKeys (f : Fin k ↪ Fin (m + 1)) : Finset (Fin (m + 1) × Fin (m + 1)) :=
  ((univ : Finset (Fin k × Fin k)).filter fun p => p.1 < p.2).image fun p => key (f p.1) (f p.2)

lemma card_pairKeys (f : Fin k ↪ Fin (m + 1)) : #(pairKeys f) = k.choose 2 := by
  rw [pairKeys, card_image_of_injOn, Fintype.card_product_filter_lt, Fintype.card_fin]
  rintro ⟨i, j⟩ hij ⟨i', j'⟩ hij' he
  simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hij hij'
  rcases key_eq he with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · simp only at h1 h2
    rw [f.injective h1, f.injective h2]
  · have := f.injective h1
    have := f.injective h2
    subst_vars
    exact absurd (hij.trans hij') (lt_irrefl _)

/-- The bit an embedding needs at a key: `true` when the earlier vertex is the smaller one. -/
noncomputable def pairNeed (f : Fin k ↪ Fin (m + 1)) (a : Fin (m + 1) × Fin (m + 1)) : Bool := by
  classical
  exact decide (∃ i j : Fin k, i < j ∧ f i = a.1 ∧ f j = a.2)

lemma pairNeed_key (f : Fin k ↪ Fin (m + 1)) {i j : Fin k} (hij : i < j) :
    pairNeed f (key (f i) (f j)) = decide (f i < f j) := by
  classical
  unfold pairNeed key
  have hne : f i ≠ f j := fun h => hij.ne (f.injective h)
  rcases lt_or_gt_of_ne hne with h | h
  · rw [min_eq_left h.le, max_eq_right h.le]
    simp only [h, decide_true, decide_eq_true_eq]
    exact ⟨i, j, hij, rfl, rfl⟩
  · rw [min_eq_right h.le, max_eq_left h.le]
    simp only [h.not_gt, decide_false, decide_eq_false_iff_not, not_exists, not_and]
    intro i' j' hij' h1 h2
    rw [f.injective h1, f.injective h2] at hij'
    exact absurd (hij.trans hij') (lt_irrefl _)

lemma isTransitive_iff (f : Fin k ↪ Fin (m + 1)) (o : Fin (m + 1) × Fin (m + 1) → Bool) :
    (∀ i j, i < j → T o (f i) (f j)) ↔ ∀ a ∈ pairKeys f, o a = pairNeed f a := by
  constructor
  · intro h a ha
    obtain ⟨⟨i, j⟩, hij, rfl⟩ := mem_image.1 ha
    have hij : i < j := by simpa using hij
    rw [pairNeed_key f hij]
    exact (h i j hij).2
  · intro h i j hij
    refine ⟨fun he => hij.ne (f.injective he), ?_⟩
    rw [h _ (mem_image.2 ⟨(i, j), by simpa using hij, rfl⟩), pairNeed_key f hij]

/-- **Erdős–Moser upper bound.** If `(m + 1)(m)⋯(m - k + 2) < 2^C(k, 2)`, some tournament on
`m + 1` vertices has no transitive subtournament on `k` vertices. -/
theorem exists_tournament_not_transitive (h : (m + 1).descFactorial k < 2 ^ k.choose 2) :
    ∃ R : Fin (m + 1) → Fin (m + 1) → Prop, (∀ x, ¬ R x x) ∧
      (∀ x y, x ≠ y → R x y ∨ R y x) ∧ (∀ x y, R x y → ¬ R y x) ∧
      ¬ ∃ f : Fin k ↪ Fin (m + 1), ∀ i j, i < j → R (f i) (f j) := by
  classical
  set N := Fintype.card (Fin (m + 1) × Fin (m + 1))
  -- the embedding given by an ordering of a `k`-set
  let emb : (S : Finset (Fin (m + 1))) → (Fin k ≃ S) → (Fin k ↪ Fin (m + 1)) := fun S e =>
    ⟨fun i => (e i).1, fun i j h => e.injective (Subtype.ext h)⟩
  set bad := (powersetCard k (univ : Finset (Fin (m + 1)))).biUnion fun S =>
    (univ : Finset (Fin k ≃ S)).biUnion fun e =>
      univ.filter fun o : Fin (m + 1) × Fin (m + 1) → Bool =>
        ∀ i j, i < j → T o (emb S e i) (emb S e j)
  have hper : ∀ f : Fin k ↪ Fin (m + 1),
      #(univ.filter fun o : Fin (m + 1) × Fin (m + 1) → Bool =>
        ∀ i j, i < j → T o (f i) (f j)) * 2 ^ k.choose 2 = 2 ^ N := by
    intro f
    simp_rw [isTransitive_iff]
    have := card_filter_mul_two_pow (pairKeys f) (pairNeed f)
    rwa [card_pairKeys] at this
  have hcardS : ∀ S ∈ powersetCard k (univ : Finset (Fin (m + 1))),
      Fintype.card (Fin k ≃ S) = k.factorial := by
    intro S hS
    have hc : Fintype.card (Fin k) = Fintype.card S := by
      rw [Fintype.card_fin, Fintype.card_coe, (mem_powersetCard.1 hS).2]
    rw [Fintype.card_equiv (Fintype.equivOfCardEq hc), Fintype.card_fin]
  have hbad : #bad * 2 ^ k.choose 2 ≤ (m + 1).descFactorial k * 2 ^ N := by
    calc #bad * 2 ^ k.choose 2
        ≤ (∑ S ∈ powersetCard k (univ : Finset (Fin (m + 1))), ∑ e : Fin k ≃ S,
            #(univ.filter fun o : Fin (m + 1) × Fin (m + 1) → Bool =>
              ∀ i j, i < j → T o (emb S e i) (emb S e j))) * 2 ^ k.choose 2 :=
          Nat.mul_le_mul_right _ (card_biUnion_le.trans (sum_le_sum fun S _ => card_biUnion_le))
      _ = ∑ S ∈ powersetCard k (univ : Finset (Fin (m + 1))), ∑ _e : Fin k ≃ S, 2 ^ N := by
          rw [sum_mul]
          refine sum_congr rfl fun S _ => ?_
          rw [sum_mul]
          exact sum_congr rfl fun e _ => hper (emb S e)
      _ = (m + 1).descFactorial k * 2 ^ N := by
          rw [sum_congr rfl fun S hS => by rw [sum_const, card_univ, hcardS S hS], sum_const,
            card_powersetCard, card_univ, Fintype.card_fin,
            Nat.descFactorial_eq_factorial_mul_choose]
          change (m + 1).choose k * (k.factorial * 2 ^ N) = _
          ring
  have hlt : #bad < #(univ : Finset (Fin (m + 1) × Fin (m + 1) → Bool)) := by
    rw [card_univ, Fintype.card_fun, Fintype.card_bool]
    by_contra hge
    push Not at hge
    have h1 : 2 ^ N * 2 ^ k.choose 2 ≤ (m + 1).descFactorial k * 2 ^ N :=
      (Nat.mul_le_mul_right _ hge).trans hbad
    rw [mul_comm] at h1
    exact absurd (Nat.le_of_mul_le_mul_right h1 (Nat.two_pow_pos _)) (by omega)
  obtain ⟨o, -, ho⟩ := exists_mem_notMem_of_card_lt_card hlt
  refine ⟨T o, fun x hx => hx.1 rfl, T_tot o, T_asym o, ?_⟩
  rintro ⟨f, hf⟩
  -- the ordering of the image of `f` given by `f` itself
  set S := univ.map f
  have hSk : S ∈ powersetCard k (univ : Finset (Fin (m + 1))) := by
    rw [mem_powersetCard, card_map, card_univ, Fintype.card_fin]
    exact ⟨subset_univ _, rfl⟩
  let e : Fin k ≃ S := Equiv.ofBijective (fun i => ⟨f i, mem_map_of_mem f (mem_univ i)⟩)
    ⟨fun i j h => f.injective (congrArg Subtype.val h), fun ⟨y, hy⟩ => by
      obtain ⟨i, -, rfl⟩ := mem_map.1 hy
      exact ⟨i, rfl⟩⟩
  exact ho (mem_biUnion.2 ⟨S, hSk, mem_biUnion.2 ⟨e, mem_univ _, mem_filter.2 ⟨mem_univ _, hf⟩⟩⟩)

end GraphClassics.Szele
