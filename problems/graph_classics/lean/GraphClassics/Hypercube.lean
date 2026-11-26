import GraphClassics.Ore
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Pi
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Combinatorics.SimpleGraph.Bipartite

/-!
# The hypercube is Hamiltonian (the reflected Gray code)

`GraphClassics.Hypercube.hypercube n` is the `n`-cube `Q_n`: the graph on binary words
`Fin n → Bool` joining two words that differ in exactly one position.

* `GraphClassics.Hypercube.gray`: the reflected binary Gray code (Gray 1953): a list of all `2ⁿ`
  words, each once, in which consecutive words, and the last and the first, differ in exactly one
  position (`gray_nodup`, `mem_gray`, `length_gray`, `isChain_gray`, `adj_getLast_head_gray`).
* `GraphClassics.Hypercube.isHamiltonian_hypercube_iff`: `Q_n` is Hamiltonian (in Mathlib's sense
  `SimpleGraph.IsHamiltonian`) exactly when `n ≠ 1`, and
  `GraphClassics.Hypercube.exists_isHamiltonianCycle` gives a Hamiltonian cycle for `n ≥ 2`.
* `GraphClassics.Hypercube.dist_eq_diff`: the graph distance in `Q_n` is the Hamming distance;
  `connected_hypercube`, `degree_hypercube` (`Q_n` is `n`-regular) and `isBipartite_hypercube`
  (colour a word by the parity of its number of `1`s).

## Proof

`gray (n + 1)` lists `gray n` with a leading `0`, then `gray n` reversed with a leading `1`. The
junction joins `0w` and `1w` for the last word `w` of `gray n`, and the wrap-around joins `1v` and
`0v` for its first word `v`. `Q_1` is a single edge, which has no cycle.
-/

open Finset SimpleGraph

namespace GraphClassics.Hypercube

/-- The number of positions in which two words differ (the formula of Mathlib's `hammingDist`). -/
def diff {n : ℕ} (x y : Fin n → Bool) : ℕ := #{i | x i ≠ y i}

/-- The `n`-dimensional hypercube `Q_n`: words at Hamming distance one are adjacent. -/
def hypercube (n : ℕ) : SimpleGraph (Fin n → Bool) where
  Adj x y := diff x y = 1
  symm := ⟨fun x y h => by
    simp only [diff] at h ⊢
    simpa only [ne_comm] using h⟩
  loopless := ⟨fun x h => by simp [diff] at h⟩

instance (n : ℕ) : DecidableRel (hypercube n).Adj := fun x y =>
  inferInstanceAs (Decidable (diff x y = 1))

lemma diff_cons {n : ℕ} (a b : Bool) (x y : Fin n → Bool) :
    diff (Fin.cons a x : Fin (n + 1) → Bool) (Fin.cons b y) =
      (if a ≠ b then 1 else 0) + diff x y := by
  simp only [diff]
  rw [Fin.card_filter_univ_succ']
  simp

lemma adj_cons_cons {n : ℕ} (a : Bool) {x y : Fin n → Bool} (h : (hypercube n).Adj x y) :
    (hypercube (n + 1)).Adj (Fin.cons a x) (Fin.cons a y) := by
  show diff _ _ = 1
  have h' : diff x y = 1 := h
  rw [diff_cons, h']
  simp

lemma adj_cons_flip {n : ℕ} (x : Fin n → Bool) :
    (hypercube (n + 1)).Adj (Fin.cons false x) (Fin.cons true x) := by
  show diff _ _ = 1
  rw [diff_cons]
  simp [diff]

/-- The reflected binary Gray code. -/
def gray : (n : ℕ) → List (Fin n → Bool)
  | 0 => [Fin.elim0]
  | n + 1 => (gray n).map (Fin.cons false) ++ (gray n).reverse.map (Fin.cons true)

lemma length_gray (n : ℕ) : (gray n).length = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [gray, ih, pow_succ]; omega

lemma gray_ne_nil (n : ℕ) : gray n ≠ [] := by
  rw [← List.length_pos_iff, length_gray]
  exact Nat.two_pow_pos n

lemma mem_gray (n : ℕ) (x : Fin n → Bool) : x ∈ gray n := by
  induction n with
  | zero => simp [gray]; exact funext fun i => i.elim0
  | succ n ih =>
    rw [← Fin.cons_self_tail x]
    simp only [gray, List.mem_append, List.mem_map, List.mem_reverse]
    cases h : x 0
    · exact Or.inl ⟨_, ih _, rfl⟩
    · exact Or.inr ⟨_, ih _, rfl⟩

lemma gray_nodup (n : ℕ) : (gray n).Nodup := by
  induction n with
  | zero => simp [gray]
  | succ n ih =>
    simp only [gray]
    rw [List.nodup_append]
    refine ⟨ih.map (Fin.cons_right_injective _), (List.nodup_reverse.2 ih).map
      (Fin.cons_right_injective _), ?_⟩
    intro a ha b hb hab
    simp only [List.mem_map] at ha hb
    obtain ⟨x, -, rfl⟩ := ha
    obtain ⟨y, -, rfl⟩ := hb
    have := congrFun hab 0
    simp at this

lemma head_gray_succ (n : ℕ) :
    (gray (n + 1)).head (gray_ne_nil _) = Fin.cons false ((gray n).head (gray_ne_nil n)) := by
  obtain ⟨v, l, hl⟩ := List.exists_cons_of_ne_nil (gray_ne_nil n)
  simp only [gray, hl, List.map_cons, List.cons_append, List.head_cons]

lemma getLast_gray_succ (n : ℕ) :
    (gray (n + 1)).getLast (gray_ne_nil _) = Fin.cons true ((gray n).head (gray_ne_nil n)) := by
  simp only [gray]
  rw [List.getLast_append_of_ne_nil _ (by simpa using gray_ne_nil n), List.getLast_map,
    List.getLast_reverse]

/-- Consecutive words of the Gray code differ in exactly one position. -/
lemma isChain_gray (n : ℕ) : (gray n).IsChain (hypercube n).Adj := by
  induction n with
  | zero => simp [gray]
  | succ n ih =>
    simp only [gray]
    rw [List.isChain_append]
    refine ⟨List.isChain_map_of_isChain _ (fun x y h => adj_cons_cons false h) ih,
      List.isChain_map_of_isChain _ (fun x y h => adj_cons_cons true h)
        (List.isChain_reverse.2 (ih.imp fun x y h => h.symm)), ?_⟩
    intro x hx y hy
    rw [List.getLast?_map, List.getLast?_eq_some_getLast (gray_ne_nil n), Option.map_some,
      Option.mem_def, Option.some.injEq] at hx
    rw [List.head?_map, List.head?_reverse, List.getLast?_eq_some_getLast (gray_ne_nil n),
      Option.map_some, Option.mem_def, Option.some.injEq] at hy
    rw [← hx, ← hy]
    exact adj_cons_flip _

/-- The last and the first word of the Gray code differ in exactly one position (`n ≥ 1`). -/
lemma adj_getLast_head_gray (n : ℕ) :
    (hypercube (n + 1)).Adj ((gray (n + 1)).getLast (gray_ne_nil _))
      ((gray (n + 1)).head (gray_ne_nil _)) := by
  rw [head_gray_succ, getLast_gray_succ]
  exact (adj_cons_flip _).symm

/-- **The hypercube is Hamiltonian** (Gray 1953): for `n ≥ 2`, `Q_n` has a Hamiltonian cycle. -/
theorem exists_isHamiltonianCycle {n : ℕ} (hn : 2 ≤ n) :
    ∃ a, ∃ p : (hypercube n).Walk a a, p.IsHamiltonianCycle := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  refine Ore.exists_isHamiltonianCycle_of_cycleList
    ⟨⟨gray_nodup _, isChain_gray _⟩, gray_ne_nil _, adj_getLast_head_gray m⟩
    (mem_gray _) ?_
  rw [length_gray]
  calc 3 ≤ 2 ^ 2 := by decide
    _ ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right (by decide) hn

/-- **`Q_n` is Hamiltonian exactly when `n ≠ 1`**, in Mathlib's sense: `Q_0` is a single vertex,
`Q_1` a single edge, and `Q_n` for `n ≥ 2` has a Hamiltonian cycle. -/
theorem isHamiltonian_hypercube_iff (n : ℕ) : (hypercube n).IsHamiltonian ↔ n ≠ 1 := by
  constructor
  · rintro h rfl
    obtain ⟨a, p, hp⟩ := h (by simp)
    have h3 := hp.isCycle.three_le_length
    rw [hp.length_eq] at h3
    simp at h3
  · intro hn hcard
    rcases (show n = 0 ∨ 2 ≤ n by omega) with rfl | h2
    · simp at hcard
    · exact exists_isHamiltonianCycle h2

/-! ### Distance, degree and bipartiteness -/

lemma diff_self {n : ℕ} (x : Fin n → Bool) : diff x x = 0 := by simp [diff]

lemma diff_comm {n : ℕ} (x y : Fin n → Bool) : diff x y = diff y x := by
  simp only [diff, ne_comm]

lemma diff_triangle {n : ℕ} (x y z : Fin n → Bool) : diff x z ≤ diff x y + diff y z := by
  classical
  simp only [diff]
  refine (card_le_card fun i hi => ?_).trans (card_union_le _ _)
  simp only [mem_filter, mem_univ, true_and, mem_union] at hi ⊢
  by_contra h
  push Not at h
  exact hi (h.1.trans h.2)

/-- Flip the `i`-th letter. -/
def flip {n : ℕ} (x : Fin n → Bool) (i : Fin n) : Fin n → Bool := Function.update x i (!x i)

lemma diff_flip_left {n : ℕ} {x y : Fin n → Bool} {i : Fin n} (hi : x i ≠ y i) :
    diff (flip x i) y + 1 = diff x y := by
  classical
  simp only [diff]
  have : (univ.filter fun j => x j ≠ y j) = insert i (univ.filter fun j => flip x i j ≠ y j) := by
    ext j
    rw [mem_insert, mem_filter, mem_filter]
    by_cases hj : j = i
    · subst hj
      simp [hi]
    · simp [flip, hj]
  rw [this, card_insert_of_notMem]
  rw [mem_filter]
  simp only [flip, Function.update_self]
  cases h : x i <;> cases h' : y i <;> simp_all

lemma adj_flip {n : ℕ} (x : Fin n → Bool) (i : Fin n) : (hypercube n).Adj x (flip x i) := by
  have h := diff_flip_left (x := x) (y := flip x i) (i := i) (by simp [flip])
  rw [diff_self] at h
  show diff x (flip x i) = 1
  omega

/-- Every walk is at least as long as the Hamming distance of its ends. -/
lemma diff_le_length {n : ℕ} {x y : Fin n → Bool} (p : (hypercube n).Walk x y) :
    diff x y ≤ p.length := by
  induction p with
  | nil => simp [diff_self]
  | @cons a b c h p ih =>
    have h' : diff a b = 1 := h
    have := diff_triangle a b c
    rw [Walk.length_cons]
    omega

/-- A walk as long as the Hamming distance. -/
lemma exists_walk_length_eq_diff {n : ℕ} : ∀ (d : ℕ) (x y : Fin n → Bool), diff x y = d →
    ∃ p : (hypercube n).Walk x y, p.length = d := by
  intro d
  induction d with
  | zero =>
    intro x y h
    have : x = y := by
      funext i
      by_contra hi
      have : i ∈ univ.filter fun j => x j ≠ y j := by simp [hi]
      simp only [diff] at h
      rw [card_eq_zero] at h
      simp [h] at this
    subst this
    exact ⟨.nil, rfl⟩
  | succ d ih =>
    intro x y h
    obtain ⟨i, hi⟩ : ∃ i, x i ≠ y i := by
      by_contra hne
      push Not at hne
      have : x = y := funext hne
      subst this
      simp [diff_self] at h
    obtain ⟨p, hp⟩ := ih (flip x i) y (by have := diff_flip_left hi; omega)
    exact ⟨.cons (adj_flip x i) p, by simp [hp]⟩

/-- **Distance in the hypercube is Hamming distance.** -/
theorem dist_eq_diff {n : ℕ} (x y : Fin n → Bool) : (hypercube n).dist x y = diff x y := by
  obtain ⟨p, hp⟩ := exists_walk_length_eq_diff _ x y rfl
  obtain ⟨q, hq⟩ := p.reachable.exists_walk_length_eq_dist
  have h1 := dist_le p
  have h2 := diff_le_length q
  omega

/-- The hypercube is connected. -/
theorem connected_hypercube (n : ℕ) : (hypercube n).Connected := by
  refine ⟨fun x y => ?_⟩
  obtain ⟨p, -⟩ := exists_walk_length_eq_diff _ x y rfl
  exact p.reachable

lemma flip_injective {n : ℕ} (x : Fin n → Bool) : Function.Injective (flip x) := by
  intro i j h
  by_contra hij
  have := congrFun h i
  simp [flip, Function.update_of_ne hij] at this

lemma eq_flip_of_adj {n : ℕ} {x y : Fin n → Bool} (h : (hypercube n).Adj x y) :
    ∃ i, y = flip x i := by
  classical
  obtain ⟨i, hi⟩ := card_eq_one.1 (show diff x y = 1 from h)
  refine ⟨i, funext fun j => ?_⟩
  have hj : j ∈ univ.filter (fun j => x j ≠ y j) ↔ j = i := by rw [hi]; simp
  simp only [mem_filter, mem_univ, true_and] at hj
  by_cases hji : j = i
  · subst hji
    have := hj.2 rfl
    simp only [flip, Function.update_self]
    cases h1 : x j <;> cases h2 : y j <;> simp_all
  · simp only [flip, Function.update_of_ne hji]
    by_contra hne
    exact hji (hj.1 (Ne.symm hne))

/-- **`Q_n` is `n`-regular.** -/
theorem degree_hypercube {n : ℕ} (x : Fin n → Bool) : (hypercube n).degree x = n := by
  classical
  have : (hypercube n).neighborFinset x = univ.image (flip x) := by
    ext y
    simp only [mem_neighborFinset, mem_image, mem_univ, true_and]
    constructor
    · intro h
      obtain ⟨i, rfl⟩ := eq_flip_of_adj h
      exact ⟨i, rfl⟩
    · rintro ⟨i, rfl⟩
      exact adj_flip x i
  rw [← card_neighborFinset_eq_degree, this, card_image_of_injective _ (flip_injective x),
    card_univ, Fintype.card_fin]

/-- The number of `true` letters. -/
def weight {n : ℕ} (x : Fin n → Bool) : ℕ := #{i | x i = true}

lemma weight_add_weight {n : ℕ} (x y : Fin n → Bool) :
    weight x + weight y = 2 * #{i | x i = true ∧ y i = true} + diff x y := by
  simp only [weight, diff, card_filter]
  rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  cases x i <;> cases y i <;> simp

/-- **`Q_n` is bipartite**: colour each word by the parity of its weight. -/
theorem isBipartite_hypercube (n : ℕ) : (hypercube n).IsBipartite := by
  refine (Coloring.mk (fun x => decide (Even (weight x))) fun {x y} h hc => ?_).colorable.mono
    (by simp)
  have h1 : diff x y = 1 := h
  have h2 := weight_add_weight x y
  rw [h1] at h2
  have h3 : Even (weight x) ↔ Even (weight y) := by simpa using hc
  rcases Nat.even_or_odd (weight x) with hx | hx
  · have hy := h3.1 hx
    obtain ⟨a, ha⟩ := hx
    obtain ⟨b, hb⟩ := hy
    omega
  · have hy : ¬ Even (weight y) := fun hy => (Nat.not_even_iff_odd.2 hx) (h3.2 hy)
    rw [Nat.not_even_iff_odd] at hy
    obtain ⟨a, ha⟩ := hx
    obtain ⟨b, hb⟩ := hy
    omega

end GraphClassics.Hypercube
