import Mathlib.Data.Finset.Powerset
import Mathlib.Data.List.Chain
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Finset.Card

/-!
# Symmetric chain decompositions of the Boolean lattice

A *symmetric chain* in the subsets of `{0, …, n − 1}` is a list `s₀, s₁, …, s_m` in which each set is
obtained from the previous one by adding one element, and `|s₀| + |s_m| = n`.

* `GraphClassics.SymmetricChain.exists_decomposition` (de Bruijn, Tengbergen and Kruyswijk 1951):
  the subsets of `{0, …, n − 1}` can be split into symmetric chains, i.e. there is a list of
  symmetric chains in which every subset appears exactly once;
* `GraphClassics.SymmetricChain.length_eq_choose`: any such decomposition has exactly `C(n, ⌊n/2⌋)`
  chains, since every symmetric chain meets the middle layer exactly once (this gives Sperner's
  theorem again: an antichain meets each chain at most once).

## Proof

Induction on `n`. From a decomposition for `n`, each chain `s₀ ⊂ ⋯ ⊂ s_m` gives two chains for
`n + 1`: `s₀ ⊂ ⋯ ⊂ s_m ⊂ s_m ∪ {n}` and, when `m ≥ 1`, `s₀ ∪ {n} ⊂ ⋯ ⊂ s_{m−1} ∪ {n}`. Both are
symmetric for `n + 1`, and together they use each `s_i` and each `s_i ∪ {n}` once. The bookkeeping
is done with list permutations: the concatenated chains are a permutation of the list `T n` of all
subsets, built as `T (n + 1) = T n ++ (T n).map (insert n)`.
-/

namespace GraphClassics.SymmetricChain

open Finset

/-- One step of a chain: `t` is `s` with one new element. -/
def step (s t : Finset ℕ) : Prop := ∃ y, y ∉ s ∧ t = insert y s

/-- A step inside `{0, …, n − 1}`. -/
def stepIn (n : ℕ) (s t : Finset ℕ) : Prop := t ⊆ range n ∧ step s t

/-- A symmetric chain for `n`: consecutive steps, and first and last sizes adding up to `n`. -/
def IsSymChain (n : ℕ) (c : List (Finset ℕ)) : Prop :=
  c.IsChain step ∧ ∃ f l, c.head? = some f ∧ c.getLast? = some l ∧ #f + #l = n

/-- The working invariant: a symmetric chain of subsets of `{0, …, n − 1}`. -/
def Good (n : ℕ) (c : List (Finset ℕ)) : Prop :=
  c.IsChain (stepIn n) ∧ (∀ s ∈ c, s ⊆ range n) ∧
    ∃ f l, c.head? = some f ∧ c.getLast? = some l ∧ #f + #l = n

/-- All subsets of `{0, …, n − 1}`, listed recursively. -/
def T : ℕ → List (Finset ℕ)
  | 0 => [∅]
  | n + 1 => T n ++ (T n).map (insert n)

theorem mem_T (n : ℕ) (s : Finset ℕ) : s ∈ T n ↔ s ⊆ range n := by
  induction n generalizing s with
  | zero => simp [T, Finset.subset_empty]
  | succ n ih =>
    simp only [T, List.mem_append, List.mem_map, ih]
    constructor
    · rintro (h | ⟨t, ht, rfl⟩)
      · exact h.trans (range_subset_range.mpr (Nat.le_succ n))
      · intro x hx
        rcases mem_insert.mp hx with rfl | hx
        · simp
        · exact range_subset_range.mpr (Nat.le_succ n) (ht hx)
    · intro hs
      by_cases hn : n ∈ s
      · refine Or.inr ⟨s.erase n, ?_, insert_erase hn⟩
        intro x hx
        have h1 := hs (mem_of_mem_erase hx)
        have h2 := ne_of_mem_erase hx
        simp only [mem_range] at h1 ⊢
        omega
      · left
        intro x hx
        have h1 := hs hx
        have h2 : x ≠ n := fun h => hn (h ▸ hx)
        simp only [mem_range] at h1 ⊢
        omega

theorem nodup_T (n : ℕ) : (T n).Nodup := by
  induction n with
  | zero => simp [T]
  | succ n ih =>
    have hn : ∀ t ∈ T n, n ∉ t := fun t ht h => by
      have := (mem_T n t).mp ht h
      simp at this
    rw [T, List.nodup_append]
    refine ⟨ih, ?_, ?_⟩
    · refine ih.map_on fun a ha b hb hab => ?_
      rw [← erase_insert (hn a ha), hab, erase_insert (hn b hb)]
    · intro a ha b hb hab
      obtain ⟨t, _, rfl⟩ := List.mem_map.mp hb
      exact hn a ha (hab ▸ mem_insert_self n t)

theorem card_le_of_isChain : ∀ (c : List (Finset ℕ)) (h : Finset ℕ),
    (h :: c).IsChain step → ∀ s ∈ h :: c, #h ≤ #s
  | [], h, _, s, hs => by simp at hs; rw [hs]
  | b :: c, h, hc, s, hs => by
    rw [List.isChain_cons_cons] at hc
    obtain ⟨⟨y, hy, rfl⟩, hc⟩ := hc
    rcases List.mem_cons.mp hs with rfl | hs
    · exact le_rfl
    · have := card_le_of_isChain c _ hc s hs
      rw [card_insert_of_notMem hy] at this
      omega

/-- A chain meets every layer between its ends exactly once. -/
theorem countP_card_eq : ∀ (c : List (Finset ℕ)) (h l : Finset ℕ),
    (h :: c).IsChain step → (h :: c).getLast? = some l → ∀ k, #h ≤ k → k ≤ #l →
      (h :: c).countP (fun s => #s = k) = 1
  | [], h, l, _, hl, k, h1, h2 => by
    simp at hl
    subst hl
    simp [show #h = k by omega]
  | b :: c, h, l, hc, hl, k, h1, h2 => by
    have hc' := hc
    rw [List.isChain_cons_cons] at hc'
    obtain ⟨⟨y, hy, rfl⟩, hc'⟩ := hc'
    have hl' : (insert y h :: c).getLast? = some l := by
      rw [List.getLast?_cons_cons] at hl
      exact hl
    have hcard := card_insert_of_notMem hy
    rw [List.countP_cons]
    by_cases hk : #h = k
    · have h0 : (insert y h :: c).countP (fun s => #s = k) = 0 := by
        rw [List.countP_eq_zero]
        intro s hs
        have := card_le_of_isChain c _ hc' s hs
        simp only [decide_eq_true_eq]
        omega
      simp [h0, hk]
    · have := countP_card_eq c (insert y h) l hc' hl' k (by omega) h2
      simp [this, hk]

theorem countP_mid {n : ℕ} {c : List (Finset ℕ)} (hc : IsSymChain n c) :
    c.countP (fun s => #s = n / 2) = 1 := by
  obtain ⟨hch, f, l, hf, hl, hfl⟩ := hc
  obtain ⟨c', rfl⟩ : ∃ c', c = f :: c' := by
    cases c with
    | nil => simp at hf
    | cons a c' => simp at hf; exact ⟨c', by rw [hf]⟩
  have hlm : l ∈ f :: c' := List.mem_of_getLast? hl
  have := card_le_of_isChain c' f hch l hlm
  exact countP_card_eq c' f l hch hl _ (by omega) (by omega)

theorem stepIn_lift {n : ℕ} {s t : Finset ℕ} (h : stepIn n s t) :
    stepIn (n + 1) (insert n s) (insert n t) := by
  obtain ⟨ht, y, hy, rfl⟩ := h
  have hyn : y ≠ n := by
    have := ht (mem_insert_self y s)
    simp at this
    omega
  refine ⟨?_, y, ?_, Finset.insert_comm _ _ _⟩
  · intro x hx
    rcases mem_insert.mp hx with rfl | hx
    · simp
    · exact range_subset_range.mpr (Nat.le_succ n) (ht hx)
  · simp [hy, hyn]

theorem stepIn_mono {n : ℕ} {s t : Finset ℕ} (h : stepIn n s t) : stepIn (n + 1) s t :=
  ⟨h.1.trans (range_subset_range.mpr (Nat.le_succ n)), h.2⟩

theorem perm_count {l₁ l₂ : List (Finset ℕ)} (h : ∀ a, l₁.count a = l₂.count a) : l₁.Perm l₂ :=
  List.perm_iff_count.mpr h

theorem notMem_of_sub {n : ℕ} {s : Finset ℕ} (h : s ⊆ range n) : n ∉ s := fun hn => by
  have := h hn
  simp at this

theorem insert_sub {n : ℕ} {s : Finset ℕ} (h : s ⊆ range n) : insert n s ⊆ range (n + 1) := by
  intro x hx
  rcases mem_insert.mp hx with rfl | hx
  · simp
  · exact range_subset_range.mpr (Nat.le_succ n) (h hx)

/-- The induction step on a list of chains. -/
theorem extend (n : ℕ) : ∀ L : List (List (Finset ℕ)), (∀ c ∈ L, Good n c) →
    ∃ L' : List (List (Finset ℕ)), (∀ c ∈ L', Good (n + 1) c) ∧
      L'.flatten.Perm (L.flatten ++ L.flatten.map (insert n))
  | [], _ => ⟨[], by simp, by simp⟩
  | c :: L, hL => by
    obtain ⟨L'', hL'', hperm⟩ := extend n L fun c hc => hL c (List.mem_cons_of_mem _ hc)
    obtain ⟨hch, hsub, f, l, hf, hl, hfl⟩ := hL c List.mem_cons_self
    rcases List.eq_nil_or_concat c with rfl | ⟨d, x, rfl⟩
    · simp at hf
    rw [List.concat_eq_append] at hch hsub hf hl ⊢
    have hx : x ⊆ range n := hsub x (by simp)
    have hlx : l = x := by simp at hl; exact hl.symm
    subst hlx
    have hchd : d.IsChain (stepIn n) := (List.isChain_append.mp hch).1
    -- the first new chain `d ++ [l, insert n l]`
    have good1 : Good (n + 1) (d ++ [l, insert n l]) := by
      refine ⟨?_, ?_, f, insert n l, ?_, ?_, ?_⟩
      · rw [show d ++ [l, insert n l] = (d ++ [l]) ++ [insert n l] by simp]
        refine (hch.imp fun a b h => stepIn_mono h).append (List.isChain_singleton _) ?_
        intro a ha b hb
        simp at ha hb
        subst ha hb
        exact ⟨insert_sub hx, n, notMem_of_sub hx, rfl⟩
      · intro s hs
        rcases List.mem_append.mp hs with hs | hs
        · exact (hsub s (by simp [hs])).trans (range_subset_range.mpr (Nat.le_succ n))
        · simp at hs
          rcases hs with rfl | rfl
          · exact hx.trans (range_subset_range.mpr (Nat.le_succ n))
          · exact insert_sub hx
      · rw [show d ++ [l, insert n l] = (d ++ [l]) ++ [insert n l] by simp, List.head?_append, hf]
        rfl
      · simp
      · rw [card_insert_of_notMem (notMem_of_sub hx)]
        omega
    rcases d with _ | ⟨d0, ds⟩
    · refine ⟨([] ++ [l, insert n l]) :: L'', ?_, ?_⟩
      · intro c hc
        rcases List.mem_cons.mp hc with rfl | hc
        · exact good1
        · exact hL'' c hc
      · simp only [List.flatten_cons, List.nil_append, List.map_append, List.map_cons,
          List.map_nil, List.flatten_cons] at hperm ⊢
        refine List.Perm.trans ?_ ((List.Perm.append_left [l, insert n l] hperm).trans ?_)
        · exact List.Perm.refl _
        · apply perm_count
          intro a
          simp only [List.count_append, List.count_cons, List.cons_append, List.nil_append]
          omega
    · set d := d0 :: ds with hd
      have hdne : d ≠ [] := by simp [hd]
      obtain ⟨y, hy⟩ : ∃ y, d.getLast? = some y := by
        cases h : d.getLast? with
        | none => simp [hd] at h
        | some y => exact ⟨y, rfl⟩
      have hyl : stepIn n y l := by
        have := (List.isChain_append.mp hch).2.2 y hy l (by simp)
        exact this
      have hyd : y ∈ d := List.mem_of_getLast? hy
      have hysub : y ⊆ range n := hsub y (List.mem_append_left _ hyd)
      have hf0 : f = d0 := by
        rw [List.head?_append, hd] at hf
        simp at hf
        exact hf.symm
      have hfsub : f ⊆ range n := hsub f (by simp [hf0, hd])
      have good2 : Good (n + 1) (d.map (insert n)) := by
        refine ⟨?_, ?_, insert n f, insert n y, ?_, ?_, ?_⟩
        · exact List.isChain_map _ |>.mpr (hchd.imp fun a b h => stepIn_lift h)
        · intro s hs
          obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hs
          exact insert_sub (hsub t (List.mem_append_left _ ht))
        · simp [hd, hf0]
        · rw [List.getLast?_map, hy]
          rfl
        · obtain ⟨_, z, hz, rfl⟩ := hyl
          rw [card_insert_of_notMem hz] at hfl
          rw [card_insert_of_notMem (notMem_of_sub hfsub), card_insert_of_notMem (notMem_of_sub hysub)]
          omega
      refine ⟨(d ++ [l, insert n l]) :: d.map (insert n) :: L'', ?_, ?_⟩
      · intro c hc
        rcases List.mem_cons.mp hc with rfl | hc
        · exact good1
        rcases List.mem_cons.mp hc with rfl | hc
        · exact good2
        · exact hL'' c hc
      · simp only [List.flatten_cons, List.map_append] at hperm ⊢
        refine (List.Perm.append_left _ (List.Perm.append_left _ hperm)).trans ?_
        apply perm_count
        intro a
        simp only [List.count_append, List.count_cons, List.count_nil, List.map_cons,
          List.map_nil]
        omega

theorem exists_good (n : ℕ) :
    ∃ L : List (List (Finset ℕ)), (∀ c ∈ L, Good n c) ∧ L.flatten.Perm (T n) := by
  induction n with
  | zero =>
    refine ⟨[[∅]], ?_, by simp [T]⟩
    intro c hc
    simp at hc
    subst hc
    exact ⟨List.isChain_singleton _, by simp, ∅, ∅, rfl, rfl, rfl⟩
  | succ n ih =>
    obtain ⟨L, hL, hperm⟩ := ih
    obtain ⟨L', hL', hperm'⟩ := extend n L hL
    exact ⟨L', hL', hperm'.trans (hperm.append (hperm.map _))⟩

/-- **Symmetric chain decomposition** (de Bruijn–Tengbergen–Kruyswijk): the subsets of
`{0, …, n − 1}` split into symmetric chains, each subset lying in exactly one chain once. -/
theorem exists_decomposition (n : ℕ) :
    ∃ L : List (List (Finset ℕ)), (∀ c ∈ L, IsSymChain n c) ∧ L.flatten.Nodup ∧
      ∀ s, s ∈ L.flatten ↔ s ⊆ range n := by
  obtain ⟨L, hL, hperm⟩ := exists_good n
  refine ⟨L, fun c hc => ?_, hperm.nodup_iff.mpr (nodup_T n), fun s => ?_⟩
  · obtain ⟨hch, _, f, l, hf, hl, hfl⟩ := hL c hc
    exact ⟨hch.imp fun a b h => h.2, f, l, hf, hl, hfl⟩
  · rw [hperm.mem_iff, mem_T]

/-- **Number of chains**: every symmetric chain decomposition of the subsets of `{0, …, n − 1}` has
exactly `C(n, ⌊n/2⌋)` chains. -/
theorem length_eq_choose {n : ℕ} (L : List (List (Finset ℕ))) (hL : ∀ c ∈ L, IsSymChain n c)
    (hnd : L.flatten.Nodup) (hmem : ∀ s, s ∈ L.flatten ↔ s ⊆ range n) :
    L.length = n.choose (n / 2) := by
  have h1 : L.flatten.countP (fun s => #s = n / 2) = L.length := by
    rw [List.countP_flatten]
    have : L.map (List.countP fun s => #s = n / 2) = L.map fun _ => 1 :=
      List.map_congr_left fun c hc => countP_mid (hL c hc)
    rw [this, List.map_const', List.sum_replicate]
    simp
  have h2 : L.flatten.toFinset = (range n).powerset := by
    ext s
    simp [hmem]
  rw [← h1, List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (hnd.filter _),
    List.toFinset_filter, h2, ← card_range n, ← card_powersetCard]
  congr 1
  rw [powersetCard_eq_filter, card_range]
  rfl

/-- Example: the eight subsets of `{0, 1, 2}` split into exactly `C(3, 1) = 3` symmetric chains. -/
theorem three_chains : ∃ L : List (List (Finset ℕ)), (∀ c ∈ L, IsSymChain 3 c) ∧
    L.flatten.Nodup ∧ (∀ s, s ∈ L.flatten ↔ s ⊆ range 3) ∧ L.length = 3 := by
  obtain ⟨L, hL, hnd, hmem⟩ := exists_decomposition 3
  exact ⟨L, hL, hnd, hmem, length_eq_choose L hL hnd hmem⟩

/-- Control: the chain `∅ ⊂ {0}` is not symmetric for `n = 2` (sizes add up to 1). -/
theorem not_isSymChain : ¬ IsSymChain 2 [∅, {0}] := by
  rintro ⟨_, f, l, hf, hl, hfl⟩
  simp at hf hl
  subst hf hl
  simp at hfl

end GraphClassics.SymmetricChain
