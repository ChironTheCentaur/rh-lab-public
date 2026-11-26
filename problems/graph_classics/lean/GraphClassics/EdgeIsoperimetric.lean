import GraphClassics.Hypercube
import Mathlib.Data.Nat.Digits.Lemmas

/-!
# The edge-isoperimetric inequality of the hypercube

Let `s(i)` be the number of ones in the binary expansion of `i` and `h(m) = s(0) + ⋯ + s(m − 1)`.

* `GraphClassics.EdgeIsoperimetric.card_adjPairs_le` (Harper 1964, Bernstein 1967, Hart 1976): any
  `m` vertices of the hypercube `Q_n` span at most `h(m)` edges (stated for ordered adjacent pairs,
  `2 h(m)`), with `Q_n` the graph `GraphClassics.Hypercube.hypercube n` on binary words;
* `GraphClassics.EdgeIsoperimetric.two_mul_h_two_pow`: `2 h(2^k) = k · 2^k`, so `2^k` vertices span at
  most `k · 2^(k − 1)` edges, the number in a `k`-dimensional subcube
  (`card_adjPairs_le_of_card_eq_two_pow`);
* `GraphClassics.EdgeIsoperimetric.h_add_le`: the inequality `h(a) + h(b) + min(a, b) ≤ h(a + b)`
  that drives it.

## Proof

`h` satisfies `h(m) = h(⌊m/2⌋) + h(⌈m/2⌉) + ⌊m/2⌋`, since `s(2j) = s(j)` and `s(2j + 1) = s(j) + 1`.
For `a ≤ b`, halve both and apply induction to the two pairs of halves whose sums are `⌊(a+b)/2⌋`
and `⌈(a+b)/2⌉` (pairing the small half of `a` with the large half of `b` when both are odd).
For the cube, split a vertex set `S` of `Q_{n+1}` by the first letter into `S₀` and `S₁`, viewed in
`Q_n`. Edges inside `S` lie inside `S₀`, inside `S₁`, or join `0w` to `1w` with `w ∈ S₀ ∩ S₁`, so
there are at most `h(|S₀|) + h(|S₁|) + min(|S₀|, |S₁|) ≤ h(|S|)` of them.
-/

namespace GraphClassics.EdgeIsoperimetric

open Finset GraphClassics.Hypercube

/-- The binary digit sum `s(i)`. -/
def s (i : ℕ) : ℕ := (Nat.digits 2 i).sum

/-- `h(m) = s(0) + ⋯ + s(m − 1)`. -/
def h (m : ℕ) : ℕ := ∑ i ∈ range m, s i

theorem s_eq (n : ℕ) : s n = n % 2 + s (n / 2) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [s]
  · simp only [s]
    rw [Nat.digits_def' (by norm_num) hn, List.sum_cons]

theorem s_two_mul (j : ℕ) : s (2 * j) = s j := by
  rw [s_eq, show 2 * j / 2 = j by omega, show 2 * j % 2 = 0 by omega, zero_add]

theorem s_two_mul_add_one (j : ℕ) : s (2 * j + 1) = s j + 1 := by
  rw [s_eq, show (2 * j + 1) / 2 = j by omega, show (2 * j + 1) % 2 = 1 by omega, add_comm]

theorem h_succ (m : ℕ) : h (m + 1) = h m + s m := sum_range_succ _ _

theorem h_two_mul (m : ℕ) : h (2 * m) = 2 * h m + m := by
  induction m with
  | zero => simp [h]
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, h_succ, h_succ, ih, h_succ, s_two_mul,
      s_two_mul_add_one]
    ring

theorem h_two_mul_add_one (m : ℕ) : h (2 * m + 1) = h m + h (m + 1) + m := by
  rw [h_succ, h_two_mul, s_two_mul, h_succ]
  ring

/-- `h(m) = h(⌊m/2⌋) + h(⌈m/2⌉) + ⌊m/2⌋`. -/
theorem h_rec (m : ℕ) : h m = h (m / 2) + h ((m + 1) / 2) + m / 2 := by
  rcases Nat.even_or_odd' m with ⟨j, rfl | rfl⟩
  · rw [h_two_mul, show 2 * j / 2 = j by omega, show (2 * j + 1) / 2 = j by omega]
    ring
  · rw [h_two_mul_add_one, show (2 * j + 1) / 2 = j by omega,
      show (2 * j + 1 + 1) / 2 = j + 1 by omega]

/-- **The key inequality** `h(a) + h(b) + a ≤ h(a + b)` for `a ≤ b`. -/
theorem h_add_le_of_le : ∀ (N a b : ℕ), a + b ≤ N → a ≤ b → h a + h b + a ≤ h (a + b) := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro a b hN hab
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · simp [h]
    by_cases hb : a = b
    · subst hb
      rw [show a + a = 2 * a by ring, h_two_mul]
      omega
    have hlt : a < b := lt_of_le_of_ne hab hb
    have hA := h_rec a
    have hB := h_rec b
    have hC := h_rec (a + b)
    by_cases hodd : a % 2 = 1 ∧ b % 2 = 1
    · -- both odd: pair the small half of `a` with the large half of `b`
      have i1 := ih (a / 2 + (b + 1) / 2) (by omega) (a / 2) ((b + 1) / 2) le_rfl (by omega)
      have i2 := ih ((a + 1) / 2 + b / 2) (by omega) ((a + 1) / 2) (b / 2) le_rfl (by omega)
      rw [show a / 2 + (b + 1) / 2 = (a + b) / 2 by omega] at i1
      rw [show (a + 1) / 2 + b / 2 = (a + b) / 2 by omega] at i2
      rw [show (a + b + 1) / 2 = (a + b) / 2 by omega] at hC
      omega
    · have i1 := ih (a / 2 + b / 2) (by omega) (a / 2) (b / 2) le_rfl (by omega)
      have i2 := ih ((a + 1) / 2 + (b + 1) / 2) (by omega) ((a + 1) / 2) ((b + 1) / 2) le_rfl
        (by omega)
      rw [show a / 2 + b / 2 = (a + b) / 2 by omega] at i1
      rw [show (a + 1) / 2 + (b + 1) / 2 = (a + b + 1) / 2 by omega] at i2
      omega

/-- `h(a) + h(b) + min(a, b) ≤ h(a + b)`. -/
theorem h_add_le (a b : ℕ) : h a + h b + min a b ≤ h (a + b) := by
  rcases le_total a b with hab | hab
  · rw [min_eq_left hab]
    exact h_add_le_of_le _ a b le_rfl hab
  · rw [min_eq_right hab, add_comm a b, add_comm (h a)]
    exact h_add_le_of_le _ b a le_rfl hab

/-- `2 h(2^k) = k · 2^k`. -/
theorem two_mul_h_two_pow (k : ℕ) : 2 * h (2 ^ k) = k * 2 ^ k := by
  induction k with
  | zero => simp [h, s]
  | succ k ih =>
    rw [pow_succ, mul_comm (2 ^ k) 2, h_two_mul]
    rw [mul_add, ih]
    ring

/-- Ordered pairs of adjacent vertices of `Q_n` inside `S` (twice the number of edges `S` spans). -/
def adjPairs {n : ℕ} (S : Finset (Fin n → Bool)) : Finset ((Fin n → Bool) × (Fin n → Bool)) :=
  (S ×ˢ S).filter fun p => (hypercube n).Adj p.1 p.2

theorem diff_eq_zero {n : ℕ} {x y : Fin n → Bool} (h0 : diff x y = 0) : x = y := by
  funext i
  by_contra hne
  have : i ∈ (univ.filter fun i => x i ≠ y i) := by simp [hne]
  simp only [diff] at h0
  rw [card_eq_zero] at h0
  rw [h0] at this
  simp at this

theorem diff_succ {n : ℕ} (x y : Fin (n + 1) → Bool) :
    diff x y = (if x 0 ≠ y 0 then 1 else 0) + diff (Fin.tail x) (Fin.tail y) := by
  conv_lhs => rw [← Fin.cons_self_tail x, ← Fin.cons_self_tail y]
  exact diff_cons _ _ _ _

/-- The words `v` of length `n` with `b v ∈ S`. -/
def half {n : ℕ} (S : Finset (Fin (n + 1) → Bool)) (b : Bool) : Finset (Fin n → Bool) :=
  univ.filter fun v => (Fin.cons b v : Fin (n + 1) → Bool) ∈ S

/-- **The edge-isoperimetric inequality** (Harper, Bernstein, Hart): `m` vertices of `Q_n` span at
most `h(m)` edges, i.e. at most `2 h(m)` ordered adjacent pairs. -/
theorem card_adjPairs_le : ∀ (n : ℕ) (S : Finset (Fin n → Bool)), #(adjPairs S) ≤ 2 * h #S
  | 0, S => by
    have : adjPairs S = ∅ := by
      ext p
      simp only [adjPairs, mem_filter, notMem_empty, iff_false, not_and]
      intro _ hp
      have : p.1 = p.2 := funext fun i => i.elim0
      rw [this] at hp
      exact (hypercube 0).loopless.irrefl _ hp
    rw [this, card_empty]
    exact Nat.zero_le _
  | n + 1, S => by
    classical
    -- `|S| = |S₀| + |S₁|`
    have hcard : ∀ b : Bool, #(S.filter fun x => x 0 = b) = #(half S b) := by
      intro b
      refine card_bij' (fun x _ => Fin.tail x) (fun v _ => Fin.cons b v) ?_ ?_ ?_ ?_
      · intro x hx
        rw [half, mem_filter]
        rw [mem_filter] at hx
        refine ⟨mem_univ _, ?_⟩
        rw [← hx.2, Fin.cons_self_tail]
        exact hx.1
      · intro v hv
        rw [half, mem_filter] at hv
        rw [mem_filter]
        exact ⟨hv.2, by simp⟩
      · intro x hx
        rw [mem_filter] at hx
        rw [← hx.2, Fin.cons_self_tail]
      · intro v _
        simp
    have hS : #S = #(half S false) + #(half S true) := by
      rw [← hcard false, ← hcard true]
      rw [← card_filter_add_card_filter_not (s := S) (fun x : Fin (n + 1) → Bool => x 0 = false)]
      congr 2
      ext x
      simp
    -- splitting the adjacent pairs
    set E := adjPairs S
    have hsub : E ⊆ (E.filter fun p => p.1 0 = false ∧ p.2 0 = false) ∪
        (E.filter fun p => p.1 0 = true ∧ p.2 0 = true) ∪ (E.filter fun p => p.1 0 ≠ p.2 0) := by
      intro p hp
      simp only [mem_union, mem_filter]
      cases h1 : p.1 0 <;> cases h2 : p.2 0 <;> simp [hp]
    have hadj : ∀ p ∈ E, diff p.1 p.2 = 1 := fun p hp => (mem_filter.mp hp).2
    have hmem : ∀ p ∈ E, p.1 ∈ S ∧ p.2 ∈ S := fun p hp => mem_product.mp (mem_filter.mp hp).1
    have hsame : ∀ b : Bool, #(E.filter fun p => p.1 0 = b ∧ p.2 0 = b) ≤
        #(adjPairs (half S b)) := by
      intro b
      refine card_le_card_of_injOn (fun p => (Fin.tail p.1, Fin.tail p.2)) ?_ ?_
      · intro p hp
        rw [coe_filter] at hp
        obtain ⟨hpE, h1, h2⟩ := hp
        simp only [adjPairs, half, coe_filter, Set.mem_ofPred_eq, mem_product, mem_filter, mem_univ,
          true_and]
        refine ⟨⟨?_, ?_⟩, ?_⟩
        · rw [← h1, Fin.cons_self_tail]; exact (hmem p hpE).1
        · rw [← h2, Fin.cons_self_tail]; exact (hmem p hpE).2
        · show diff _ _ = 1
          have := hadj p hpE
          rw [diff_succ, h1, h2] at this
          simpa using this
      · intro p hp q hq hpq
        rw [coe_filter] at hp hq
        simp only [Prod.mk.injEq] at hpq
        have e1 : p.1 = q.1 := by
          rw [← Fin.cons_self_tail p.1, ← Fin.cons_self_tail q.1, hp.2.1, hq.2.1, hpq.1]
        have e2 : p.2 = q.2 := by
          rw [← Fin.cons_self_tail p.2, ← Fin.cons_self_tail q.2, hp.2.2, hq.2.2, hpq.2]
        exact Prod.ext e1 e2
    have hcross : #(E.filter fun p => p.1 0 ≠ p.2 0) ≤ #((univ : Finset Bool) ×ˢ (half S false ∩ half S true)) := by
      refine card_le_card_of_injOn (fun p => (p.1 0, Fin.tail p.1)) ?_ ?_
      · intro p hp
        rw [coe_filter] at hp
        obtain ⟨hpE, hne⟩ := hp
        have hd := hadj p hpE
        rw [diff_succ, ite_eq_left hne] at hd
        have ht : Fin.tail p.1 = Fin.tail p.2 := diff_eq_zero (by omega)
        have hx1 : p.1 = Fin.cons (p.1 0) (Fin.tail p.1) := (Fin.cons_self_tail p.1).symm
        have hx2 : p.2 = Fin.cons (p.2 0) (Fin.tail p.1) := by
          rw [ht]; exact (Fin.cons_self_tail p.2).symm
        simp only [coe_product, coe_univ, Set.mem_prod, Set.mem_univ, true_and, coe_inter,
          Set.mem_inter_iff, half, coe_filter, Set.mem_ofPred_eq, mem_univ, true_and]
        have m1 := (hmem p hpE).1
        have m2 := (hmem p hpE).2
        rw [hx1] at m1
        rw [hx2] at m2
        cases h1 : p.1 0 <;> cases h2 : p.2 0
        · exact absurd (h1.trans h2.symm) hne
        · rw [h1] at m1; rw [h2] at m2; exact ⟨m1, m2⟩
        · rw [h1] at m1; rw [h2] at m2; exact ⟨m2, m1⟩
        · exact absurd (h1.trans h2.symm) hne
      · intro p hp q hq hpq
        rw [coe_filter] at hp hq
        simp only [Prod.mk.injEq] at hpq
        have e1 : p.1 = q.1 := by
          rw [← Fin.cons_self_tail p.1, ← Fin.cons_self_tail q.1, hpq.1, hpq.2]
        have tail_eq : ∀ r ∈ E, r.1 0 ≠ r.2 0 → Fin.tail r.1 = Fin.tail r.2 := by
          intro r hr hne
          have hd := hadj r hr
          rw [diff_succ, ite_eq_left hne] at hd
          exact diff_eq_zero (by omega)
        have b_eq : ∀ r ∈ E, r.1 0 ≠ r.2 0 → r.2 0 = !r.1 0 := by
          intro r _ hne
          cases h1 : r.1 0 <;> cases h2 : r.2 0 <;> simp_all
        have e2 : p.2 = q.2 := by
          rw [← Fin.cons_self_tail p.2, ← Fin.cons_self_tail q.2, ← tail_eq p hp.1 hp.2,
            ← tail_eq q hq.1 hq.2, b_eq p hp.1 hp.2, b_eq q hq.1 hq.2, e1]
        exact Prod.ext e1 e2
    have h0 := hsame false
    have h1 := hsame true
    have ih0 := card_adjPairs_le n (half S false)
    have ih1 := card_adjPairs_le n (half S true)
    have hint : #(half S false ∩ half S true) ≤ min #(half S false) #(half S true) :=
      le_min (card_le_card inter_subset_left) (card_le_card inter_subset_right)
    have hkey := h_add_le #(half S false) #(half S true)
    have hu := card_le_card hsub
    have hu2 := card_union_le ((E.filter fun p => p.1 0 = false ∧ p.2 0 = false) ∪
        (E.filter fun p => p.1 0 = true ∧ p.2 0 = true)) (E.filter fun p => p.1 0 ≠ p.2 0)
    have hu3 := card_union_le (E.filter fun p => p.1 0 = false ∧ p.2 0 = false)
        (E.filter fun p => p.1 0 = true ∧ p.2 0 = true)
    rw [card_product, card_univ, Fintype.card_bool] at hcross
    rw [hS]
    omega

/-- A set of `2^k` vertices of `Q_n` spans at most `k · 2^(k − 1)` edges (`k · 2^k` ordered
pairs), as many as a `k`-dimensional subcube. -/
theorem card_adjPairs_le_of_card_eq_two_pow {n k : ℕ} (S : Finset (Fin n → Bool))
    (hS : #S = 2 ^ k) : #(adjPairs S) ≤ k * 2 ^ k := by
  rw [← two_mul_h_two_pow, ← hS]
  exact card_adjPairs_le n S

/-- Control: the bound is attained by the whole square `Q_2` (4 vertices, 4 edges, `h(4) = 4`). -/
theorem card_adjPairs_univ_two : #(adjPairs (univ : Finset (Fin 2 → Bool))) = 2 * h 4 := by
  have : h 4 = 4 := by
    have := two_mul_h_two_pow 2
    norm_num at this
    omega
  rw [this]
  decide

/-- Control: `h(3) = 2`, so three vertices of a cube span at most two edges. -/
theorem h_three : h 3 = 2 := by
  rw [show 3 = 2 * 1 + 1 by rfl, h_two_mul_add_one, show 1 + 1 = 2 * 1 by rfl, h_two_mul]
  simp [h, s]

end GraphClassics.EdgeIsoperimetric
