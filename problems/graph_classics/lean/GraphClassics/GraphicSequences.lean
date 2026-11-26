import GraphClassics.HavelHakimi
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Zify
import Mathlib.Tactic.Positivity

/-!
# The Erdős–Gallai theorem on degree sequences

A nonincreasing sequence `d₀ ≥ d₁ ≥ ⋯ ≥ d_{n-1}` of natural numbers is the degree sequence of a
simple graph on `n` vertices if and only if its sum is even and for every `k`
`d₀ + ⋯ + d_{k-1} ≤ k (k - 1) + ∑_{i ≥ k} min (dᵢ, k)` (Erdős–Gallai 1960):
`GraphClassics.GraphicSeq.erdos_gallai`. The inequality holds in every graph for every vertex set
`S` in place of the first `k` vertices (`GraphClassics.GraphicSeq.sum_degree_le`).

## Proof

Necessity: a vertex of `S` has at most `|S| - 1` neighbours in `S`, and a vertex outside `S` has
at most `min (deg, |S|)` neighbours in `S`.

Sufficiency is Choudum's induction (1986) on the sum. Let `w` be the last vertex with `d w > 0`
and `t` the last vertex before `w` with `d t = d₀`. Lowering `d t` and `d w` by one keeps the
sequence nonincreasing, and keeps the inequalities: the only prefixes that need an argument are
those inside the block of the `d₀`-vertices, where the parity of the sum (when `d₀ ≤ k`) or the
inequality for the whole block `{0, …, t}` (when `d w ≤ k < d₀`) supplies the missing slack. A
realization of the lowered sequence in which `t` and `w` are adjacent is switched (Havel–Hakimi's
switching lemma, with a vertex `x < w` not adjacent to `t`) to one in which they are not, and the
edge `tw` is added.
-/

set_option linter.unusedSectionVars false

open Finset

namespace GraphClassics.GraphicSeq

open GraphClassics.HavelHakimi

section Necessity

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **The Erdős–Gallai inequality for any vertex set.** -/
theorem sum_degree_le (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    ∑ v ∈ S, G.degree v ≤ #S * (#S - 1) + ∑ v ∈ Sᶜ, min (G.degree v) #S := by
  have hsplit : ∀ v, G.degree v = #(S.filter (G.Adj v)) + #(Sᶜ.filter (G.Adj v)) := by
    intro v
    rw [deg_eq, ← card_union_of_disjoint (disjoint_filter_filter disjoint_compl_right)]
    congr 1
    ext u
    by_cases hu : u ∈ S <;> simp [hu]
  have hin : ∀ v ∈ S, #(S.filter (G.Adj v)) ≤ #S - 1 := by
    intro v hv
    rw [← card_erase_of_mem hv]
    refine card_le_card fun u hu => ?_
    rw [mem_filter] at hu
    exact mem_erase.2 ⟨fun h => by subst h; exact G.irrefl hu.2, hu.1⟩
  have hdc : ∑ v ∈ S, #(Sᶜ.filter (G.Adj v)) = ∑ u ∈ Sᶜ, #(S.filter (fun v => G.Adj v u)) :=
    sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (r := G.Adj)
  have hout : ∀ u, #(S.filter (fun v => G.Adj v u)) ≤ min (G.degree u) #S := by
    intro u
    refine le_min ?_ (card_filter_le _ _)
    rw [deg_eq]
    refine card_le_card fun v hv => ?_
    rw [mem_filter] at hv ⊢
    exact ⟨mem_univ _, hv.2.symm⟩
  calc ∑ v ∈ S, G.degree v
      = ∑ v ∈ S, #(S.filter (G.Adj v)) + ∑ v ∈ S, #(Sᶜ.filter (G.Adj v)) := by
        rw [← sum_add_distrib]; exact sum_congr rfl fun v _ => hsplit v
    _ ≤ ∑ _v ∈ S, (#S - 1) + ∑ u ∈ Sᶜ, min (G.degree u) #S := by
        rw [hdc]; exact add_le_add (sum_le_sum hin) (sum_le_sum fun u _ => hout u)
    _ = _ := by rw [sum_const, smul_eq_mul]

/-- Joining two non-adjacent vertices `t ≠ w` raises their degrees by one. -/
lemma exists_add_edge (H : SimpleGraph V) [DecidableRel H.Adj] (d : V → ℕ)
    (hH : ∀ v, H.degree v = d v) {t w : V} (htw : t ≠ w) (hn : ¬ H.Adj t w) :
    ∃ (G : SimpleGraph V) (_ : DecidableRel G.Adj), ∀ v,
      G.degree v = d v + (if v = t then 1 else 0) + (if v = w then 1 else 0) := by
  let G : SimpleGraph V :=
    { Adj := fun p q => H.Adj p q ∨ (p = t ∧ q = w) ∨ (p = w ∧ q = t)
      symm := ⟨fun p q h => by
        rcases h with h | h | h
        · exact Or.inl h.symm
        · exact Or.inr (Or.inr ⟨h.2, h.1⟩)
        · exact Or.inr (Or.inl ⟨h.2, h.1⟩)⟩
      loopless := ⟨fun p h => by
        rcases h with h | h | h
        · exact H.irrefl h
        · exact htw (h.1.symm.trans h.2)
        · exact htw (h.2.symm.trans h.1)⟩ }
  have hdec : DecidableRel G.Adj := fun p q => by
    show Decidable (H.Adj p q ∨ (p = t ∧ q = w) ∨ (p = w ∧ q = t)); infer_instance
  refine ⟨G, hdec, fun v => ?_⟩
  rw [deg_eq, ← hH v, deg_eq]
  by_cases hvt : v = t
  · subst hvt
    have e : univ.filter (G.Adj v) = insert w (univ.filter (H.Adj v)) := by
      ext u
      simp only [mem_filter, mem_univ, true_and, mem_insert]
      change (H.Adj v u ∨ (v = v ∧ u = w) ∨ (v = w ∧ u = v)) ↔ _
      constructor
      · rintro (h | ⟨-, h⟩ | ⟨h, -⟩)
        · exact Or.inr h
        · exact Or.inl h
        · exact absurd h htw
      · rintro (h | h)
        · exact Or.inr (Or.inl ⟨rfl, h⟩)
        · exact Or.inl h
    rw [e, card_insert_of_notMem (by rw [mem_filter]; exact fun h => hn h.2)]
    simp [htw]
  · by_cases hvw : v = w
    · subst hvw
      have e : univ.filter (G.Adj v) = insert t (univ.filter (H.Adj v)) := by
        ext u
        simp only [mem_filter, mem_univ, true_and, mem_insert]
        change (H.Adj v u ∨ (v = t ∧ u = v) ∨ (v = v ∧ u = t)) ↔ _
        constructor
        · rintro (h | ⟨h, -⟩ | ⟨-, h⟩)
          · exact Or.inr h
          · exact absurd h hvt
          · exact Or.inl h
        · rintro (h | h)
          · exact Or.inr (Or.inr ⟨rfl, h⟩)
          · exact Or.inl h
      rw [e, card_insert_of_notMem (by rw [mem_filter]; exact fun h => hn h.2.symm)]
      simp [hvt]
    · have e : univ.filter (G.Adj v) = univ.filter (H.Adj v) := by
        ext u
        simp only [mem_filter, mem_univ, true_and]
        change (H.Adj v u ∨ (v = t ∧ u = w) ∨ (v = w ∧ u = t)) ↔ _
        constructor
        · rintro (h | ⟨h, -⟩ | ⟨h, -⟩)
          · exact h
          · exact absurd h hvt
          · exact absurd h hvw
        · exact Or.inl
      rw [e]
      simp [hvt, hvw]

end Necessity

/-- The Erdős–Gallai inequalities for the prefixes of `d : Fin n → ℕ`. -/
def EG {n : ℕ} (d : Fin n → ℕ) : Prop :=
  ∀ k : ℕ, ∑ i ∈ univ.filter (fun i : Fin n => i.val < k), d i ≤
    k * (k - 1) + ∑ i ∈ univ.filter (fun i : Fin n => k ≤ i.val), min (d i) k

lemma card_filter_lt (n k : ℕ) : #(univ.filter fun i : Fin n => i.val < k) = min k n := by
  rw [← card_range (min k n), ← card_map Fin.valEmbedding]
  congr 1
  ext m
  simp only [mem_map, mem_filter, mem_univ, true_and, Fin.valEmbedding_apply, mem_range]
  constructor
  · rintro ⟨i, hi, rfl⟩
    have := i.isLt
    omega
  · intro hm
    exact ⟨⟨m, by omega⟩, by simp; omega, rfl⟩

/-- The prefix inequalities hold for the degrees of any graph on `Fin n`. -/
lemma eg_of_graph {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : EG (fun v => G.degree v) := by
  intro k
  set S := univ.filter (fun i : Fin n => i.val < k)
  have hc : Sᶜ = univ.filter (fun i : Fin n => k ≤ i.val) := by
    ext i; simp [S]
  have hS : #S ≤ k := by rw [card_filter_lt]; exact min_le_left _ _
  have := sum_degree_le G S
  rw [hc] at this
  refine this.trans (add_le_add ?_ (sum_le_sum fun i _ => min_le_min_left _ hS))
  exact Nat.mul_le_mul hS (Nat.sub_le_sub_right hS 1)

lemma arith (k b Δ M H : ℤ) (hkb : k < b) (hk : 0 ≤ k)
    (h1 : b * Δ ≤ b * (b - 1) + M + (b - k) * H) (h2 : k * H + 1 ≤ M) :
    k * Δ + 1 ≤ k * (b - 1) + M := by
  by_contra hc
  push Not at hc
  have h3 : Δ ≤ b - 1 + H := by
    by_contra h4
    push Not at h4
    nlinarith
  nlinarith

/-- Lowering the last vertex `t` of the top block before `w` and the vertex `w` by one keeps the
Erdős–Gallai inequalities. -/
lemma eg_lower {n : ℕ} (d d' : Fin n → ℕ) (t w : Fin n) (Δ : ℕ) (htw : t < w)
    (hblock : ∀ i, i ≤ t → d i = Δ) (hΔ : ∀ i, d i ≤ Δ) (hw : 0 < d w)
    (hdd : ∀ i, d i = d' i + (if i = t then 1 else 0) + (if i = w then 1 else 0))
    (he : Even (∑ i, d i)) (heg : EG d) : EG d' := by
  intro k
  have htw' : t.val < w.val := htw
  have hdt : d t = Δ := hblock t le_rfl
  have htn := t.isLt
  have hA : ∑ i ∈ univ.filter (fun i : Fin n => i.val < k), d i =
      ∑ i ∈ univ.filter (fun i : Fin n => i.val < k), d' i + (if t.val < k then 1 else 0) +
        (if w.val < k then 1 else 0) := by
    rw [sum_congr rfl fun i _ => hdd i, sum_add_distrib, sum_add_distrib, sum_ite_eq', sum_ite_eq']
    simp only [mem_filter, mem_univ, true_and]
  have key : ∀ i, min (d i) k ≤ min (d' i) k + (if i = t then (if d t ≤ k then 1 else 0) else 0) +
      (if i = w then (if d w ≤ k then 1 else 0) else 0) := by
    intro i
    have h := hdd i
    obtain rfl | h1 := eq_or_ne i t
    · simp only [htw.ne, ↓reduceIte] at h ⊢
      split_ifs <;> omega
    · obtain rfl | h2 := eq_or_ne i w
      · simp only [h1, ↓reduceIte] at h ⊢
        split_ifs <;> omega
      · simp only [h1, h2, ↓reduceIte] at h ⊢
        omega
  have hB : ∑ i ∈ univ.filter (fun i : Fin n => k ≤ i.val), min (d i) k ≤
      ∑ i ∈ univ.filter (fun i : Fin n => k ≤ i.val), min (d' i) k +
        (if k ≤ t.val then (if d t ≤ k then 1 else 0) else 0) +
        (if k ≤ w.val then (if d w ≤ k then 1 else 0) else 0) := by
    refine (sum_le_sum fun i _ => key i).trans (le_of_eq ?_)
    rw [sum_add_distrib, sum_add_distrib, sum_ite_eq', sum_ite_eq']
    simp only [mem_filter, mem_univ, true_and]
  have hk := heg k
  by_cases hkt : k ≤ t.val
  · have hkw : k ≤ w.val := by omega
    have hnt : ¬ t.val < k := by omega
    have hnw : ¬ w.val < k := by omega
    simp only [hkt, hkw, hnt, hnw, ↓reduceIte] at hA hB
    have hAk : ∑ i ∈ univ.filter (fun i : Fin n => i.val < k), d i = k * Δ := by
      rw [sum_congr rfl fun i hi => hblock i (show i.val ≤ t.val by
        have := (mem_filter.1 hi).2; omega), sum_const, smul_eq_mul, card_filter_lt,
        min_eq_left (by omega : k ≤ n)]
    rcases le_or_gt Δ k with hΔk | hkΔ
    · have hdtk : d t ≤ k := hdt ▸ hΔk
      have hdwk : d w ≤ k := (hΔ w).trans hΔk
      simp only [hdtk, hdwk, ↓reduceIte] at hB
      have hBC : ∑ i ∈ univ.filter (fun i : Fin n => k ≤ i.val), min (d i) k =
          ∑ i ∈ univ.filter (fun i : Fin n => k ≤ i.val), d i :=
        sum_congr rfl fun i _ => min_eq_left ((hΔ i).trans hΔk)
      have hC : d t + d w ≤ ∑ i ∈ univ.filter (fun i : Fin n => k ≤ i.val), d i := by
        rw [← sum_pair htw.ne]
        refine sum_le_sum_of_subset fun i hi => ?_
        rw [mem_insert, mem_singleton] at hi
        rcases hi with rfl | rfl <;> simp only [mem_filter, mem_univ, true_and] <;> omega
      have htot : ∑ i, d i = ∑ i ∈ univ.filter (fun i : Fin n => i.val < k), d i +
          ∑ i ∈ univ.filter (fun i : Fin n => k ≤ i.val), d i := by
        rw [← sum_filter_add_sum_filter_not univ (fun i : Fin n => i.val < k)]
        congr 2
        ext i
        simp
      have hpar := Nat.even_iff.1 he
      rw [htot] at hpar
      have hΔpos : 0 < Δ := lt_of_lt_of_le hw (hΔ w)
      rcases lt_or_eq_of_le hΔk with hlt | heq
      · have h1 : k * Δ ≤ k * (k - 1) := Nat.mul_le_mul_left k (by omega)
        omega
      · have h2 : (k * k + k) % 2 = 0 := by
          have := Nat.even_mul_succ_self k
          rw [Nat.mul_succ] at this
          exact Nat.even_iff.1 this
        have h3 : k * (k - 1) + k = k * k := by
          rw [← Nat.mul_add_one, Nat.sub_add_cancel (by omega)]
        have h4 : k * Δ = k * k := by rw [heq]
        omega
    · have hdtk : ¬ d t ≤ k := by omega
      simp only [hdtk, ↓reduceIte] at hB
      by_cases hdwk : d w ≤ k
      · simp only [hdwk, ↓reduceIte] at hB
        have hbn : t.val + 1 ≤ n := htn
        have hkb : k < t.val + 1 := by omega
        have hEb := heg (t.val + 1)
        have hAb : ∑ i ∈ univ.filter (fun i : Fin n => i.val < t.val + 1), d i =
            (t.val + 1) * Δ := by
          rw [sum_congr rfl fun i hi => hblock i (show i.val ≤ t.val by
            have := (mem_filter.1 hi).2; omega), sum_const, smul_eq_mul, card_filter_lt,
            min_eq_left hbn]
        have hup : ∑ i ∈ univ.filter (fun i : Fin n => t.val + 1 ≤ i.val), min (d i) (t.val + 1) ≤
            ∑ i ∈ univ.filter (fun i : Fin n => t.val + 1 ≤ i.val), min (d i) k +
              (t.val + 1 - k) * #((univ.filter (fun i : Fin n => t.val + 1 ≤ i.val)).filter
                (fun i => k < d i)) := by
          calc _ ≤ ∑ i ∈ univ.filter (fun i : Fin n => t.val + 1 ≤ i.val),
                (min (d i) k + if k < d i then t.val + 1 - k else 0) :=
                sum_le_sum fun i _ => by split_ifs <;> omega
            _ = _ := by rw [sum_add_distrib, ← sum_filter, sum_const, smul_eq_mul, mul_comm]
        have hwG2 : w ∈ univ.filter (fun i : Fin n => t.val + 1 ≤ i.val) := by
          simp only [mem_filter, mem_univ, true_and]; omega
        have hlow : k * #((univ.filter (fun i : Fin n => t.val + 1 ≤ i.val)).filter
              (fun i => k < d i)) + 1 ≤
            ∑ i ∈ univ.filter (fun i : Fin n => t.val + 1 ≤ i.val), min (d i) k := by
          rw [mul_comm, ← smul_eq_mul, ← sum_const, sum_filter,
            ← add_sum_erase _ _ hwG2, ← add_sum_erase _ _ hwG2]
          have h3 : ∑ i ∈ (univ.filter (fun i : Fin n => t.val + 1 ≤ i.val)).erase w,
              (if k < d i then k else 0) ≤
              ∑ i ∈ (univ.filter (fun i : Fin n => t.val + 1 ≤ i.val)).erase w, min (d i) k :=
            sum_le_sum fun i _ => by split_ifs <;> omega
          have h4 : ¬ k < d w := by omega
          simp only [h4, ↓reduceIte]
          omega
        have hc : t.val + 1 - k ≤ #((univ.filter (fun i : Fin n => k ≤ i.val)).filter
            (fun i : Fin n => i.val < t.val + 1)) := by
          have h1 : #(univ.filter fun i : Fin n => i.val < t.val + 1) ≤
              #(univ.filter fun i : Fin n => i.val < k) +
                #((univ.filter (fun i : Fin n => k ≤ i.val)).filter
                  (fun i : Fin n => i.val < t.val + 1)) := by
            refine (card_le_card ?_).trans (card_union_le _ _)
            intro i hi
            simp only [mem_filter, mem_univ, true_and, mem_union] at hi ⊢
            omega
          rw [card_filter_lt, card_filter_lt, min_eq_left hbn, min_eq_left (by omega : k ≤ n)] at h1
          omega
        have hBk : k * (t.val + 1 - k) +
            ∑ i ∈ univ.filter (fun i : Fin n => t.val + 1 ≤ i.val), min (d i) k ≤
            ∑ i ∈ univ.filter (fun i : Fin n => k ≤ i.val), min (d i) k := by
          rw [← sum_filter_add_sum_filter_not (univ.filter (fun i : Fin n => k ≤ i.val))
            (fun i : Fin n => i.val < t.val + 1)]
          have e2 : (univ.filter (fun i : Fin n => k ≤ i.val)).filter
              (fun i : Fin n => ¬ i.val < t.val + 1) =
              univ.filter (fun i : Fin n => t.val + 1 ≤ i.val) := by
            ext i
            simp only [mem_filter, mem_univ, true_and]
            omega
          have e1 : ∑ i ∈ (univ.filter (fun i : Fin n => k ≤ i.val)).filter
              (fun i : Fin n => i.val < t.val + 1), min (d i) k =
              #((univ.filter (fun i : Fin n => k ≤ i.val)).filter
                (fun i : Fin n => i.val < t.val + 1)) * k := by
            rw [sum_congr rfl fun i hi => ?_, sum_const, smul_eq_mul]
            rw [hblock i (show i.val ≤ t.val by
              have := (mem_filter.1 hi).2; omega)]
            omega
          rw [e2, e1]
          have := Nat.mul_le_mul_right k hc
          rw [mul_comm k]
          omega
        have h6 : k * (k - 1) + k * (t.val + 1 - k) = k * (t.val + 1 - 1) := by
          rw [← Nat.mul_add]; congr 1; omega
        generalize hM : ∑ i ∈ univ.filter (fun i : Fin n => t.val + 1 ≤ i.val), min (d i) k = M
          at hup hlow hBk
        generalize hH : #((univ.filter (fun i : Fin n => t.val + 1 ≤ i.val)).filter
          (fun i => k < d i)) = H at hup hlow
        generalize hb : t.val + 1 = b at *
        have h1n : b * Δ ≤ b * (b - 1) + M + (b - k) * H := by omega
        have hb1 : 1 ≤ b := by omega
        have hkey : (k : ℤ) * Δ + 1 ≤ k * ((b : ℤ) - 1) + M := by
          have h1z := h1n
          zify [hb1, hkb.le] at h1z
          exact arith k b Δ M H (by exact_mod_cast hkb) (by positivity) h1z
            (by exact_mod_cast hlow)
        have hkeyn : k * Δ + 1 ≤ k * (b - 1) + M := by
          zify [hb1]
          exact hkey
        omega
      · simp only [hdwk, ↓reduceIte] at hB
        omega
  · push Not at hkt
    have hnt : ¬ k ≤ t.val := by omega
    simp only [hkt, hnt, ↓reduceIte] at hA hB
    by_cases hwk : w.val < k
    · have hnw : ¬ k ≤ w.val := by omega
      simp only [hwk, hnw, ↓reduceIte] at hA hB
      omega
    · have hkw : k ≤ w.val := by omega
      simp only [hwk, hkw, ↓reduceIte] at hA hB
      split_ifs at hB <;> omega

/-- **Sufficiency**, by induction on the sum. -/
theorem exists_of_eg {n : ℕ} : ∀ s (d : Fin n → ℕ), ∑ i, d i = s → Antitone d → Even s → EG d →
    ∃ (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj), ∀ v, G.degree v = d v := by
  intro s
  induction s using Nat.strong_induction_on with
  | _ s ih =>
  intro d hs hd he heg
  by_cases hpos : ∃ i, 0 < d i
  swap
  · push Not at hpos
    refine ⟨⊥, inferInstance, fun v => ?_⟩
    rw [deg_eq]
    have := hpos v
    simp
    omega
  obtain ⟨i1, hi1⟩ := hpos
  have hn : 0 < n := Fin.pos i1
  set i0 : Fin n := ⟨0, hn⟩ with hi0
  have hΔ : ∀ i, d i ≤ d i0 := fun i => hd (show i0.val ≤ i.val from Nat.zero_le _)
  -- `w`: the last vertex with `d w > 0`
  have hP : (univ.filter fun i => 0 < d i).Nonempty := ⟨i1, by simp [hi1]⟩
  set w := (univ.filter fun i => 0 < d i).max' hP with hwdef
  have hw : 0 < d w := (mem_filter.1 ((univ.filter fun i => 0 < d i).max'_mem hP)).2
  have hwmax : ∀ i, 0 < d i → i ≤ w := fun i hi =>
    (univ.filter fun i => 0 < d i).le_max' i (by simp [hi])
  have hzero : ∀ i, w < i → d i = 0 := fun i hi => by
    by_contra h
    exact absurd (hwmax i (by omega)) (not_le.2 hi)
  -- `d i0 ≤ w`, from the inequality for `k = 1`
  have hΔw : d i0 ≤ w.val := by
    have h1 := heg 1
    have hl : ∑ i ∈ univ.filter (fun i : Fin n => i.val < 1), d i = d i0 := by
      rw [show univ.filter (fun i : Fin n => i.val < 1) = {i0} by
        ext i; simp [hi0, Fin.ext_iff]]
      simp
    have hr : ∑ i ∈ univ.filter (fun i : Fin n => 1 ≤ i.val), min (d i) 1 ≤ w.val := by
      calc _ ≤ ∑ i ∈ univ.filter (fun i : Fin n => 1 ≤ i.val), (if i ≤ w then 1 else 0) :=
            sum_le_sum fun i _ => by
              split_ifs with h
              · exact min_le_right _ _
              · rw [hzero i (not_le.1 h)]; simp
        _ = #((univ.filter (fun i : Fin n => 1 ≤ i.val)).filter (· ≤ w)) := by
            rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
        _ ≤ #((univ.filter (fun i : Fin n => i.val < w.val + 1)).erase i0) := by
            refine card_le_card fun i hi => ?_
            simp only [mem_filter, mem_univ, true_and] at hi
            rw [mem_erase, mem_filter]
            refine ⟨fun h => ?_, mem_univ _, ?_⟩
            · rw [h] at hi; exact absurd hi.1 (by simp [hi0])
            · have := hi.2; show i.val < w.val + 1; exact Nat.lt_succ_of_le this
        _ = w.val := by
            rw [card_erase_of_mem (by simp only [mem_filter, mem_univ, true_and]; show 0 < w.val + 1; omega),
              card_filter_lt, min_eq_left w.isLt]
            omega
    rw [hl] at h1
    simp only [Nat.sub_self, mul_zero, zero_add] at h1
    omega
  have hΔpos : 0 < d i0 := lt_of_lt_of_le hw (hΔ w)
  have hw0 : i0 < w := show 0 < w.val by omega
  -- `t`: the last vertex before `w` with `d t = d i0`
  have hQ : (univ.filter fun i => i < w ∧ d i = d i0).Nonempty := ⟨i0, by simp [hw0]⟩
  set t := (univ.filter fun i => i < w ∧ d i = d i0).max' hQ with htdef
  have htQ := (mem_filter.1 ((univ.filter fun i => i < w ∧ d i = d i0).max'_mem hQ)).2
  have htw : t < w := htQ.1
  have hdt : d t = d i0 := htQ.2
  have htmax : ∀ i, i < w → d i = d i0 → i ≤ t := fun i h1 h2 =>
    (univ.filter fun i => i < w ∧ d i = d i0).le_max' i (by simp [h1, h2])
  have hblock : ∀ i, i ≤ t → d i = d i0 := fun i hi => le_antisymm (hΔ i) (hdt ▸ hd hi)
  -- the lowered sequence
  set d' : Fin n → ℕ := fun i => if i = t ∨ i = w then d i - 1 else d i with hd'def
  have hdd : ∀ i, d i = d' i + (if i = t then 1 else 0) + (if i = w then 1 else 0) := by
    intro i
    by_cases h1 : i = t
    · subst h1
      have : 0 < d t := hdt ▸ hΔpos
      simp [d', htw.ne]
      omega
    · by_cases h2 : i = w
      · subst h2
        simp [d', h1]
        omega
      · simp [d', h1, h2]
  have hsum : ∑ i, d i = ∑ i, d' i + 2 := by
    rw [sum_congr rfl fun i _ => hdd i, sum_add_distrib, sum_add_distrib, sum_ite_eq',
      sum_ite_eq']
    simp
  have hafter : ∀ j, t < j → j ≠ w → d j + 1 ≤ d i0 := by
    intro j h1 h2
    rcases lt_or_gt_of_ne h2 with h3 | h3
    · have h4 : d j ≠ d i0 := fun h => absurd (htmax j h3 h) (not_le.2 h1)
      have := hΔ j
      omega
    · rw [hzero j h3]; exact hΔpos
  have hd' : Antitone d' := by
    intro i j hij
    have hji := hd hij
    by_cases hit : i = t
    · by_cases hjt : j = t
      · rw [hit, hjt]
      have hij' : t < j := lt_of_le_of_ne (hit ▸ hij) (Ne.symm hjt)
      by_cases hjw : j = w
      · have := hΔ w
        have hdt' : d t = d i0 := hdt
        simp only [d', hit, hjw, true_or, or_true, ↓reduceIte]
        omega
      · have := hafter j hij' hjw
        simp only [d', hit, hjt, hjw, true_or, or_self, ↓reduceIte]
        omega
    · by_cases hiw : i = w
      · by_cases hjw : j = w
        · rw [hiw, hjw]
        have hwj : w < j := lt_of_le_of_ne (hiw ▸ hij) (Ne.symm hjw)
        have hjt : j ≠ t := ne_of_gt (htw.trans hwj)
        have := hzero j hwj
        subst hiw
        simp [d', hjt, hjw]
        omega
      · simp only [d', hit, hiw, or_self, ↓reduceIte]
        split_ifs <;> omega
  have heg' : EG d' := eg_lower d d' t w (d i0) htw hblock hΔ hw hdd (hs ▸ he) heg
  obtain ⟨G', inst', hG'⟩ := ih (s - 2) (by omega) d' (by omega) hd'
    (by obtain ⟨r, hr⟩ := he; exact ⟨r - 1, by omega⟩) heg'
  have hfin : ∀ (H : SimpleGraph (Fin n)) (_ : DecidableRel H.Adj), (∀ v, H.degree v = d' v) →
      ¬ H.Adj t w →
      ∃ (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj), ∀ v, G.degree v = d v := by
    intro H instH hH hn'
    obtain ⟨G, instG, hG⟩ := exists_add_edge H d' hH htw.ne hn'
    exact ⟨G, instG, fun v => by rw [hG v, hdd v]⟩
  by_cases hadj : G'.Adj t w
  swap
  · exact hfin G' inst' hG' hadj
  -- some `x < w`, `x ≠ t`, is not adjacent to `t`
  obtain ⟨x, hxw, hxt, hxa⟩ : ∃ x, x < w ∧ x ≠ t ∧ ¬ G'.Adj t x := by
    by_contra hcon
    push Not at hcon
    have hsub : ((univ.filter fun i : Fin n => i.val < w.val).erase t) ⊆
        (univ.filter (G'.Adj t)).erase w := by
      intro i hi
      rw [mem_erase, mem_filter] at hi
      rw [mem_erase, mem_filter]
      exact ⟨ne_of_lt hi.2.2, mem_univ _, hcon i hi.2.2 hi.1⟩
    have h1 := card_le_card hsub
    rw [card_erase_of_mem (by simp; exact htw), card_erase_of_mem (by simp [hadj]),
      card_filter_lt, ← deg_eq, hG' t, min_eq_left w.isLt.le] at h1
    have : d' t + 1 = d i0 := by
      have := hdd t
      simp only [htw.ne, ↓reduceIte] at this
      omega
    have hpos' : 1 ≤ d' t := by
      rw [← hG' t, deg_eq]; exact card_pos.2 ⟨w, by simp [hadj]⟩
    omega
  have hxw' : x ≠ w := ne_of_lt hxw
  have hdeg : G'.degree w ≤ G'.degree x := by
    rw [hG' w, hG' x]
    have h1 := hdd w
    have h2 := hdd x
    simp only [htw.ne', hxt, hxw', ↓reduceIte] at h1 h2
    have := hd hxw.le
    omega
  obtain ⟨z, hxz, hzw, hwz⟩ := exists_switch_nbr G' hxt hadj.symm (fun h => hxa h.symm) hdeg
  have htx : t ≠ x := hxt.symm
  have htz : t ≠ z := fun h => hxa (h ▸ hxz.symm)
  have hwx : w ≠ x := hxw'.symm
  have hzx : z ≠ x := (G'.ne_of_adj hxz).symm
  refine hfin (switch G' t w z x htx hzw.symm) inferInstance
    (fun v => (degree_switch G' htx hzw.symm htw.ne htz hwx hzx hadj hxz.symm hxa hwz v).trans
      (hG' v)) ?_
  rw [switch_adj_a G' htx hzw.symm htw.ne htz]
  rintro (⟨-, h⟩ | h)
  · exact h rfl
  · exact hwx h

/-- **The Erdős–Gallai theorem.** A nonincreasing `d : Fin n → ℕ` is the degree sequence of a
simple graph on `Fin n` iff its sum is even and
`∑_{i < k} d i ≤ k (k - 1) + ∑_{i ≥ k} min (d i) k` for every `k`. -/
theorem erdos_gallai {n : ℕ} (d : Fin n → ℕ) (hd : Antitone d) :
    (∃ (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj), ∀ v, G.degree v = d v) ↔
      Even (∑ i, d i) ∧ ∀ k : ℕ, ∑ i ∈ univ.filter (fun i : Fin n => i.val < k), d i ≤
        k * (k - 1) + ∑ i ∈ univ.filter (fun i : Fin n => k ≤ i.val), min (d i) k := by
  constructor
  · rintro ⟨G, inst, hG⟩
    have hdeg : d = fun v => G.degree v := funext fun v => (hG v).symm
    subst hdeg
    refine ⟨?_, eg_of_graph G⟩
    rw [G.sum_degrees_eq_twice_card_edges]
    exact even_two_mul _
  · rintro ⟨he, heg⟩
    exact exists_of_eg _ d rfl hd he heg

end GraphClassics.GraphicSeq
