import GraphClassics.DiracCycle

/-!
# A long cycle from a gap between the end-neighbourhoods of a path

Let `x 0, x 1, …, x m` be a path in a finite graph with no *crossing*: whenever the last vertex
`x m` is adjacent to `x j`, the first vertex `x 0` is not adjacent to `x (j + 1)`. If some
neighbour `x j` of `x m` comes before some neighbour `x i` of `x 0` (`j < i`), then there is a
cycle with at least `#{i | x 0 ~ x i} + #{j | x m ~ x j}` edges:
`GraphClassics.LongCycle.exists_isCycle_card_add_card_le_length`.

This is the first case of the longest-path argument behind the Erdős–Gallai cycle theorem
(Erdős–Gallai 1959; Dirac 1952). It needs no connectivity.

## Proof

Take `j < i` with `x m ~ x j`, `x 0 ~ x i` and `i - j` least. The cycle is
`x 0, …, x j, x m, x (m - 1), …, x i`, with `m + 2 - (i - j)` vertices. No neighbour of either end
lies strictly between `j` and `i` (minimality), and the sets `{i | x 0 ~ x i}` and
`{j + 1 | x m ~ x j}` are disjoint (no crossing). Both lie in `[1, j + 1] ∪ [i, m]`, which has as
many elements as the cycle.

The file also sets up the list toolkit used by the later pieces: `seg x s n` is the list
`x s, …, x (s + n - 1)`, and `PathL G a b l` says `l` is a path list from `a` to `b`.
-/

set_option linter.unusedSectionVars false

namespace GraphClassics.LongCycle

open Finset SimpleGraph GraphClassics.Ore

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- `x 0, …, x m` is a path of `G`. -/
def IsIdxPath (G : SimpleGraph V) (x : ℕ → V) (m : ℕ) : Prop :=
  (∀ i ≤ m, ∀ j ≤ m, x i = x j → i = j) ∧ ∀ i < m, G.Adj (x i) (x (i + 1))

/-- The list `x s, x (s + 1), …, x (s + n - 1)`. -/
def seg (x : ℕ → V) (s n : ℕ) : List V := (List.range' s n).map x

/-- `l` is a path list from `a` to `b`. -/
def PathL (G : SimpleGraph V) (a b : V) (l : List V) : Prop :=
  IsPathList G l ∧ l.head? = some a ∧ l.getLast? = some b

lemma mem_seg {x : ℕ → V} {s n : ℕ} {v : V} :
    v ∈ seg x s n ↔ ∃ i, s ≤ i ∧ i < s + n ∧ x i = v := by
  simp only [seg, List.mem_map, List.mem_range'_1]
  constructor
  · rintro ⟨i, ⟨h1, h2⟩, h3⟩; exact ⟨i, h1, h2, h3⟩
  · rintro ⟨i, h1, h2, h3⟩; exact ⟨i, ⟨h1, h2⟩, h3⟩

lemma length_seg (x : ℕ → V) (s n : ℕ) : (seg x s n).length = n := by
  simp [seg]

lemma seg_succ (x : ℕ → V) (s n : ℕ) : seg x s (n + 1) = x s :: seg x (s + 1) n := by
  simp [seg, List.range'_succ]

lemma isChain_seg {x : ℕ → V} : ∀ {s n : ℕ}, (∀ i, s ≤ i → i + 1 < s + n →
    G.Adj (x i) (x (i + 1))) → (seg x s n).IsChain G.Adj
  | _, 0, _ => by simp [seg]
  | s, n + 1, h => by
    rw [seg_succ]
    cases n with
    | zero => simp [seg]
    | succ n =>
      rw [seg_succ, List.isChain_cons_cons]
      refine ⟨h s le_rfl (by omega), ?_⟩
      rw [← seg_succ]
      exact isChain_seg fun i hi hi' => h i (by omega) (by omega)

lemma nodup_seg {x : ℕ → V} {m s n : ℕ} (hinj : ∀ i ≤ m, ∀ j ≤ m, x i = x j → i = j)
    (hn : s + n ≤ m + 1) : (seg x s n).Nodup := by
  refine List.Nodup.map_on (fun i hi j hj h => ?_) List.nodup_range'
  rw [List.mem_range'_1] at hi hj
  exact hinj i (by omega) j (by omega) h

lemma seg_head_eq (x : ℕ → V) (s n : ℕ) (hn : 0 < n) : (seg x s n).head? = some (x s) := by
  obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  simp [seg_succ]

lemma seg_getLast_eq (x : ℕ → V) (s n : ℕ) (hn : 0 < n) :
    (seg x s n).getLast? = some (x (s + n - 1)) := by
  rw [seg, List.getLast?_map, List.getLast?_range']
  split
  · omega
  · rfl

/-- A path segment of an index path. -/
lemma pathL_seg {x : ℕ → V} {m : ℕ} (hP : IsIdxPath G x m) {s t : ℕ} (hst : s ≤ t) (ht : t ≤ m) :
    PathL G (x s) (x t) (seg x s (t + 1 - s)) := by
  refine ⟨⟨nodup_seg hP.1 (by omega), isChain_seg fun i h1 h2 => hP.2 i (by omega)⟩,
    seg_head_eq x s _ (by omega), ?_⟩
  rw [seg_getLast_eq x s _ (by omega)]
  congr 2
  omega

lemma PathL.single (a : V) : PathL G a a [a] := ⟨⟨by simp, by simp⟩, rfl, rfl⟩

lemma PathL.ne_nil {a b : V} {l : List V} (h : PathL G a b l) : l ≠ [] := by
  rintro rfl
  simp [PathL] at h

lemma PathL.mem_left {a b : V} {l : List V} (h : PathL G a b l) : a ∈ l :=
  List.mem_of_mem_head? h.2.1

lemma PathL.mem_right {a b : V} {l : List V} (h : PathL G a b l) : b ∈ l :=
  List.mem_of_mem_getLast? h.2.2

lemma PathL.reverse {a b : V} {l : List V} (h : PathL G a b l) : PathL G b a l.reverse :=
  ⟨h.1.reverse, by rw [List.head?_reverse]; exact h.2.2, by rw [List.getLast?_reverse]; exact h.2.1⟩

lemma PathL.append {a b c d : V} {l r : List V} (hl : PathL G a b l) (hr : PathL G c d r)
    (hbc : G.Adj b c) (hdisj : ∀ v ∈ l, v ∉ r) : PathL G a d (l ++ r) := by
  refine ⟨⟨List.nodup_append.mpr ⟨hl.1.1, hr.1.1, fun u hu w hw e => hdisj u hu (e ▸ hw)⟩,
    List.isChain_append.mpr ⟨hl.1.2, hr.1.2, fun u hu w hw => ?_⟩⟩, ?_, ?_⟩
  · rw [hl.2.2, Option.mem_some_iff] at hu
    rw [hr.2.1, Option.mem_some_iff] at hw
    exact hu ▸ hw ▸ hbc
  · rw [List.head?_append, hl.2.1]; rfl
  · rw [List.getLast?_append, hr.2.2]; rfl

/-- Append `x (u + 1), …, x s` to a path ending at `x u` (nothing when `s = u`). -/
lemma PathL.append_seg {x : ℕ → V} {m : ℕ} (hP : IsIdxPath G x m) {a : V} {l : List V} {u s : ℕ}
    (hl : PathL G a (x u) l) (hus : u ≤ s) (hs : s ≤ m)
    (hdisj : ∀ i, u < i → i ≤ s → x i ∉ l) : PathL G a (x s) (l ++ seg x (u + 1) (s - u)) := by
  rcases hus.eq_or_lt with rfl | hlt
  · simpa [seg] using hl
  · have := hl.append (pathL_seg hP (s := u + 1) (t := s) (by omega) hs) (hP.2 u (by omega))
      (fun v hv hv' => by
        obtain ⟨i, h1, h2, rfl⟩ := mem_seg.mp hv'
        exact hdisj i (by omega) (by omega) hv)
    rwa [show s + 1 - (u + 1) = s - u by omega] at this

/-- A path list whose ends are adjacent, with at least three vertices, is a cycle list. -/
lemma PathL.isCycleList {a b : V} {l : List V} (h : PathL G a b l) (hba : G.Adj b a) :
    IsCycleList G l := by
  refine ⟨h.1, h.ne_nil, ?_⟩
  have h1 : l.getLast h.ne_nil = b := by
    rw [← Option.some_inj, ← List.getLast?_eq_some_getLast, h.2.2]
  have h2 : l.head h.ne_nil = a := by
    rw [← Option.some_inj, ← List.head?_eq_some_head, h.2.1]
  rw [h1, h2]
  exact hba

/-- The neighbours of `x 0` along the path, as indices. -/
def nbrL (G : SimpleGraph V) [DecidableRel G.Adj] (x : ℕ → V) (m : ℕ) : Finset ℕ :=
  (range (m + 1)).filter fun i => G.Adj (x 0) (x i)

/-- The neighbours of `x m` along the path, as indices. -/
def nbrR (G : SimpleGraph V) [DecidableRel G.Adj] (x : ℕ → V) (m : ℕ) : Finset ℕ :=
  (range (m + 1)).filter fun j => G.Adj (x m) (x j)

/-- The gap cycle, as a list. -/
lemma exists_cycleList_of_gap {x : ℕ → V} {m : ℕ} (hP : IsIdxPath G x m)
    (hcross : ∀ j < m, G.Adj (x m) (x j) → ¬ G.Adj (x 0) (x (j + 1)))
    {i₀ j₀ : ℕ} (hji₀ : j₀ < i₀) (him₀ : i₀ ≤ m) (hi₀ : G.Adj (x 0) (x i₀))
    (hj₀ : G.Adj (x m) (x j₀)) :
    ∃ c : List V, IsCycleList G c ∧ 3 ≤ c.length ∧ #(nbrL G x m) + #(nbrR G x m) ≤ c.length := by
  classical
  -- a pair with the least gap
  let Q : ℕ → Prop := fun d => ∃ j i, j < i ∧ i ≤ m ∧ i = j + d ∧ G.Adj (x 0) (x i) ∧
    G.Adj (x m) (x j)
  have hQ : ∃ d, Q d := ⟨i₀ - j₀, j₀, i₀, hji₀, him₀, by omega, hi₀, hj₀⟩
  obtain ⟨j, i, hji, him, hd, hi, hj⟩ := Nat.find_spec hQ
  have hmin : ∀ j' i', j' < i' → i' ≤ m → G.Adj (x 0) (x i') → G.Adj (x m) (x j') →
      i - j ≤ i' - j' := fun j' i' h1 h2 h3 h4 => by
    have := Nat.find_min' hQ ⟨j', i', h1, h2, (by omega : i' = j' + (i' - j')), h3, h4⟩
    omega
  -- the cycle `x 0, …, x j, x m, …, x i`
  have hjm : j < m := by omega
  have hL := pathL_seg hP (Nat.zero_le j) (by omega : j ≤ m)
  have hR := (pathL_seg hP (s := i) (t := m) him le_rfl).reverse
  have hc := hL.append hR hj.symm (fun v hv hv' => by
    obtain ⟨p, -, hp, rfl⟩ := mem_seg.mp hv
    obtain ⟨q, hq, hq', e⟩ := mem_seg.mp (List.mem_reverse.mp hv')
    have := hP.1 q (by omega) p (by omega) e
    omega)
  have hcyc := hc.isCycleList hi.symm
  have hlen : (seg x 0 (j + 1 - 0) ++ (seg x i (m + 1 - i)).reverse).length =
      (j + 1) + (m + 1 - i) := by
    simp [length_seg]
  -- `x 0` is not adjacent to `x m`
  have h0m : ¬ G.Adj (x 0) (x m) := by
    have := hcross (m - 1) (by omega) (by
      have := hP.2 (m - 1) (by omega)
      rw [show m - 1 + 1 = m by omega] at this
      exact this.symm)
    rwa [show m - 1 + 1 = m by omega] at this
  refine ⟨_, hcyc, ?_, ?_⟩
  · rw [hlen]
    by_contra h
    have : j = 0 ∧ i = m := by omega
    exact h0m (this.2 ▸ hi)
  rw [hlen]
  -- counting
  have hA : nbrL G x m ⊆ Icc 1 (j + 1) ∪ Icc i m := by
    intro k hk
    simp only [nbrL, mem_filter, mem_range] at hk
    have hk0 : k ≠ 0 := by rintro rfl; exact G.loopless.irrefl _ hk.2
    have : ¬ (j < k ∧ k < i) := fun h => by
      have := hmin j k h.1 (by omega) hk.2 hj
      omega
    simp only [mem_union, mem_Icc]
    omega
  have hB : (nbrR G x m).image (· + 1) ⊆ Icc 1 (j + 1) ∪ Icc i m := by
    intro k₁ hk₁
    obtain ⟨k, hk, hkk⟩ := mem_image.mp hk₁
    subst hkk
    simp only [nbrR, mem_filter, mem_range] at hk
    have hkm : k ≠ m := by rintro rfl; exact G.loopless.irrefl _ hk.2
    have : ¬ (j < k ∧ k < i) := fun h => by
      have := hmin k i h.2 him hi hk.2
      omega
    simp only [mem_union, mem_Icc]
    omega
  have hdisj : Disjoint (nbrL G x m) ((nbrR G x m).image (· + 1)) := by
    rw [Finset.disjoint_left]
    intro k hk hk₁
    obtain ⟨k', hk', hkk⟩ := mem_image.mp hk₁
    subst hkk
    simp only [nbrL, nbrR, mem_filter, mem_range] at hk hk'
    have hk'm : k' ≠ m := by rintro rfl; exact G.loopless.irrefl _ hk'.2
    exact hcross k' (by omega) hk'.2 hk.2
  have h1 := card_le_card (union_subset hA hB)
  rw [card_union_of_disjoint hdisj, card_image_of_injective _ (add_left_injective 1)] at h1
  refine h1.trans ((card_union_le _ _).trans ?_)
  simp only [Nat.card_Icc]
  omega

end GraphClassics.LongCycle

open GraphClassics.LongCycle GraphClassics.Ore Finset in
/-- **Gap cycle.** Let `x 0, …, x m` be a path with no crossing (if `x m ~ x j` then
`x 0 ≁ x (j + 1)`). If some neighbour `x j` of `x m` comes before some neighbour `x i` of `x 0`,
there is a cycle with at least `#{i | x 0 ~ x i} + #{j | x m ~ x j}` edges. -/
theorem GraphClassics.LongCycle.exists_isCycle_card_add_card_le_length {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (x : ℕ → V) (m : ℕ)
    (hinj : ∀ i ≤ m, ∀ j ≤ m, x i = x j → i = j) (hadj : ∀ i < m, G.Adj (x i) (x (i + 1)))
    (hcross : ∀ j < m, G.Adj (x m) (x j) → ¬ G.Adj (x 0) (x (j + 1)))
    {i j : ℕ} (hji : j < i) (him : i ≤ m) (hi : G.Adj (x 0) (x i)) (hj : G.Adj (x m) (x j)) :
    ∃ a, ∃ p : G.Walk a a, p.IsCycle ∧
      #{i ∈ range (m + 1) | G.Adj (x 0) (x i)} +
        #{j ∈ range (m + 1) | G.Adj (x m) (x j)} ≤ p.length := by
  obtain ⟨c, hc, h3, hlen⟩ := exists_cycleList_of_gap ⟨hinj, hadj⟩ hcross hji him hi hj
  obtain ⟨a, p, hp, hplen⟩ := GraphClassics.DiracCycle.exists_isCycle_of_cycleList hc h3
  exact ⟨a, p, hp, hplen ▸ hlen⟩
