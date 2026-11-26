import Mathlib.Combinatorics.Enumerative.Catalan.Basic
import Mathlib.Data.List.Permutation
import Mathlib.Data.Finset.Sigma

/-!
# Permutations avoiding `132` (or `231`) are counted by the Catalan numbers

A list of distinct naturals contains the pattern `132` if it has a subsequence `x, y, z` with
`x < z < y`, and the pattern `231` if it has one with `z < x < y`. The permutations of
`{0, …, n-1}` avoiding either pattern are counted by the Catalan number `Cₙ` (MacMahon 1915; Knuth,
*The Art of Computer Programming* Vol. 1, §2.2.1, Ex. 5, where `231`-avoiding permutations are
the stack-sortable ones).

* `GraphClassics.Avoid132.not_has132_append`: `a ++ n :: b`, with all entries below `n`, avoids
  `132` exactly when `a` and `b` avoid it and every entry of `a` exceeds every entry of `b`.
* `GraphClassics.Avoid132.card_av_succ`: the Catalan recurrence
  `|Av(n+1)| = ∑_{k ≤ n} |Av(k)| |Av(n-k)|`.
* `GraphClassics.Avoid132.card_av`: `|Av(n)| = catalan n` for `132`.
* `GraphClassics.Avoid132.card_av231`: the same for `231`, by reversal.
* `GraphClassics.Avoid132.card_av231_four`: `14` stack-sortable permutations of `[4]`.
* `GraphClassics.Avoid132.card_av_three_lt`: control: `0 2 1` contains `132`, and only `5` of the
  `3! = 6` permutations of `[3]` avoid it, so the filter is not vacuous.

## Proof

In a `132`-avoider of `{0, …, n}` write `l = a ++ n :: b`. An entry `x` of `a` below an entry `y`
of `b` would give `x, n, y`, so `a` lies above `b`: `b` is a `132`-avoider of `{0, …, k-1}` with
`k = |b|`, and `a` is one of `{k, …, n-1}`, a shift of one of `{0, …, n-k-1}`. Conversely every
such pair assembles to an avoider. This bijection gives Mathlib's recurrence `catalan_succ`.
-/

open Finset

namespace GraphClassics.Avoid132

@[inherit_doc] local infixl:50 " <+ " => List.Sublist

/-- `l` contains the pattern `132`. -/
def Has132 (l : List ℕ) : Prop := ∃ x ∈ l, ∃ y ∈ l, ∃ z ∈ l, [x, y, z] <+ l ∧ x < z ∧ z < y

instance : DecidablePred Has132 := fun l => by unfold Has132; infer_instance

theorem has132_iff {l : List ℕ} : Has132 l ↔ ∃ x y z, [x, y, z] <+ l ∧ x < z ∧ z < y := by
  constructor
  · rintro ⟨x, -, y, -, z, -, h⟩; exact ⟨x, y, z, h⟩
  · rintro ⟨x, y, z, h, h1, h2⟩
    exact ⟨x, h.subset (by simp), y, h.subset (by simp), z, h.subset (by simp), h, h1, h2⟩

/-- The `132`-avoiding permutations of `{0, …, n-1}`. -/
def av (n : ℕ) : Finset (List ℕ) :=
  (List.range n).permutations.toFinset.filter fun l => ¬ Has132 l

theorem mem_av {n : ℕ} {l : List ℕ} : l ∈ av n ↔ l.Perm (List.range n) ∧ ¬ Has132 l := by
  simp [av, List.mem_permutations]

theorem perm_range_iff {l : List ℕ} {m : ℕ} :
    l.Perm (List.range m) ↔ l.Nodup ∧ ∀ x, x ∈ l ↔ x < m := by
  constructor
  · intro h
    exact ⟨h.nodup_iff.2 List.nodup_range, fun x => by rw [h.mem_iff, List.mem_range]⟩
  · rintro ⟨hn, hm⟩
    exact (List.perm_ext_iff_of_nodup hn List.nodup_range).2 fun x => by
      rw [hm, List.mem_range]

/-- Shifting all entries up by `k` does not change `132`-containment. -/
theorem has132_map_add (l : List ℕ) (k : ℕ) : Has132 (l.map (· + k)) ↔ Has132 l := by
  rw [has132_iff, has132_iff]
  constructor
  · rintro ⟨x, y, z, h, h1, h2⟩
    have hx : x ∈ l.map (· + k) := h.subset (by simp)
    have hy : y ∈ l.map (· + k) := h.subset (by simp)
    have hz : z ∈ l.map (· + k) := h.subset (by simp)
    simp only [List.mem_map] at hx hy hz
    obtain ⟨x', -, rfl⟩ := hx
    obtain ⟨y', -, rfl⟩ := hy
    obtain ⟨z', -, rfl⟩ := hz
    refine ⟨x', y', z', ?_, by omega, by omega⟩
    have := h.map (· - k)
    simpa [List.map_map, Function.comp_def] using this
  · rintro ⟨x, y, z, h, h1, h2⟩
    exact ⟨x + k, y + k, z + k, by simpa using h.map (· + k), by omega, by omega⟩

/-- **Splitting at the maximum.** -/
theorem not_has132_append {a b : List ℕ} {n : ℕ} (ha : ∀ x ∈ a, x < n) (hb : ∀ y ∈ b, y < n)
    (hab : ∀ x ∈ a, ∀ y ∈ b, x ≠ y) :
    ¬ Has132 (a ++ n :: b) ↔ ¬ Has132 a ∧ ¬ Has132 b ∧ ∀ x ∈ a, ∀ y ∈ b, y < x := by
  simp only [has132_iff, not_exists, not_and]
  constructor
  · intro h
    refine ⟨fun x y z hs => h x y z (hs.trans (List.sublist_append_left _ _)),
      fun x y z hs => h x y z (hs.trans ((List.sublist_cons_self n b).trans
        (List.sublist_append_right _ _))), fun x hx y hy => ?_⟩
    by_contra hxy
    have hlt : x < y := lt_of_le_of_ne (not_lt.1 hxy) (hab x hx y hy)
    exact h x n y ((List.singleton_sublist.2 hx).append
      (List.cons_sublist_cons.2 (List.singleton_sublist.2 hy))) hlt (hb y hy)
  · rintro ⟨h1, h2, h3⟩ x y z hs hxz hzy
    obtain ⟨l1, l2, he, hs1, hs2⟩ := List.sublist_append_iff.1 hs
    rcases l1 with _ | ⟨u, _ | ⟨v, _ | ⟨w, _ | ⟨q, l1⟩⟩⟩⟩
    · -- all three in `n :: b`
      simp only [List.nil_append] at he
      subst he
      rcases List.sublist_cons_iff.1 hs2 with hs2 | ⟨r, hr, hs2⟩
      · exact h2 x y z hs2 hxz hzy
      · simp only [List.cons.injEq] at hr
        obtain ⟨rfl, rfl⟩ := hr
        have : z ∈ b := hs2.subset (by simp)
        have := hb z this; omega
    · -- `x ∈ a`, `y, z` in `n :: b`
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      have hx : x ∈ a := hs1.subset (by simp)
      have hz : z ∈ n :: b := hs2.subset (by simp)
      rcases List.mem_cons.1 hz with rfl | hz
      · have := hb y (by
          rcases List.sublist_cons_iff.1 hs2 with hs2 | ⟨r, hr, -⟩
          · exact hs2.subset (by simp)
          · simp at hr; omega)
        omega
      · have := h3 x hx z hz; omega
    · -- `x, y ∈ a`, `z` in `n :: b`
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at he
      obtain ⟨rfl, rfl, rfl⟩ := he
      have hx : x ∈ a := hs1.subset (by simp)
      have hy : y ∈ a := hs1.subset (by simp)
      have hz : z ∈ n :: b := hs2.subset (by simp)
      rcases List.mem_cons.1 hz with rfl | hz
      · have := ha y hy; omega
      · have := h3 x hx z hz; omega
    · -- all three in `a`
      simp only [List.cons_append, List.nil_append, List.cons.injEq]
        at he
      obtain ⟨rfl, rfl, rfl, -, rfl⟩ := he
      exact h1 x y z hs1 hxz hzy
    · simp at he

theorem append_cons_inj {n : ℕ} :
    ∀ {s s' t t' : List ℕ}, n ∉ s → n ∉ s' → s ++ n :: t = s' ++ n :: t' → s = s' ∧ t = t'
  | [], [], _, _, _, _, h => by simpa using h
  | [], c :: s', _, _, _, h', h => by
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
      exact absurd (h.1 ▸ List.mem_cons_self) h'
  | c :: s, [], _, _, h₀, _, h => by
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
      exact absurd (h.1 ▸ List.mem_cons_self) h₀
  | c :: s, c' :: s', t, t', h₀, h', h => by
      simp only [List.cons_append, List.cons.injEq] at h
      obtain ⟨rfl, h⟩ := h
      obtain ⟨h1, h2⟩ := append_cons_inj (fun hm => h₀ (List.mem_cons_of_mem _ hm))
        (fun hm => h' (List.mem_cons_of_mem _ hm)) h
      exact ⟨by rw [h1], h2⟩

/-- **The Catalan recurrence** for `132`-avoiding permutations. -/
theorem card_av_succ (n : ℕ) :
    #(av (n + 1)) = ∑ k ∈ range (n + 1), #(av k) * #(av (n - k)) := by
  simp_rw [← card_product]
  rw [← card_sigma]
  symm
  refine card_bij (fun p _ => p.2.2.map (· + p.1) ++ n :: p.2.1) ?_ ?_ ?_
  · rintro ⟨k, b, a⟩ hp
    simp only [mem_sigma, mem_range, mem_product, mem_av] at hp
    obtain ⟨hk, ⟨hb, hb'⟩, ⟨ha, ha'⟩⟩ := hp
    rw [perm_range_iff] at ha hb
    rw [mem_av, perm_range_iff]
    have hbk : ∀ y ∈ b, y < k := fun y hy => (hb.2 y).1 hy
    have hak : ∀ x ∈ a.map (· + k), k ≤ x ∧ x < n := by
      intro x hx
      obtain ⟨x', hx', rfl⟩ := List.mem_map.1 hx
      have := (ha.2 x').1 hx'; omega
    refine ⟨⟨?_, fun x => ?_⟩, ?_⟩
    · rw [List.nodup_append, List.nodup_cons]
      refine ⟨ha.1.map (add_left_injective k), ⟨fun h => by have := hbk n h; omega, hb.1⟩,
        fun x hx y hy => ?_⟩
      have := hak x hx
      rcases List.mem_cons.1 hy with rfl | hy
      · omega
      · have := hbk y hy; omega
    · simp only [List.mem_append, List.mem_cons, List.mem_map]
      constructor
      · rintro (⟨x', hx', rfl⟩ | rfl | hx)
        · have := (ha.2 x').1 hx'; omega
        · omega
        · have := hbk x hx; omega
      · intro hx
        by_cases h1 : x < k
        · exact Or.inr (Or.inr ((hb.2 x).2 h1))
        · by_cases h2 : x = n
          · exact Or.inr (Or.inl h2)
          · exact Or.inl ⟨x - k, (ha.2 _).2 (by omega), by omega⟩
    · rw [not_has132_append (fun x hx => (hak x hx).2) (fun y hy => by have := hbk y hy; omega)
        (fun x hx y hy => by have := hak x hx; have := hbk y hy; omega)]
      exact ⟨(has132_map_add a k).not.2 ha', hb', fun x hx y hy => by
        have := hak x hx; have := hbk y hy; omega⟩
  · rintro ⟨k, b, a⟩ hp ⟨k', b', a'⟩ hp' h
    simp only [mem_sigma, mem_range, mem_product, mem_av, perm_range_iff] at hp hp'
    have hn : ∀ (k : ℕ) (a : List ℕ), k < n + 1 → (∀ x, x ∈ a ↔ x < n - k) →
        n ∉ a.map (· + k) := by
      intro k a hk ha hm
      obtain ⟨x, hx, he⟩ := List.mem_map.1 hm
      have := (ha x).1 hx; omega
    obtain ⟨h1, rfl⟩ := append_cons_inj (hn k a hp.1 hp.2.2.1.2) (hn k' a' hp'.1 hp'.2.2.1.2) h
    have hkk : k = k' := by
      have e1 : b.length = k := by
        rw [← List.toFinset_card_of_nodup hp.2.1.1.1]
        rw [show b.toFinset = range k by ext x; simp [hp.2.1.1.2]]; simp
      have e2 : b.length = k' := by
        rw [← List.toFinset_card_of_nodup hp'.2.1.1.1]
        rw [show b.toFinset = range k' by ext x; simp [hp'.2.1.1.2]]; simp
      omega
    subst hkk
    have := List.map_injective_iff.2 (add_left_injective k) h1
    subst this
    rfl
  · intro l hl
    rw [mem_av, perm_range_iff] at hl
    obtain ⟨⟨hnd, hmem⟩, hav⟩ := hl
    obtain ⟨s, t, rfl⟩ := List.append_of_mem ((hmem n).2 (Nat.lt_succ_self n))
    rw [List.nodup_append, List.nodup_cons] at hnd
    obtain ⟨hs, ⟨hnt, ht⟩, hst⟩ := hnd
    have hsn : ∀ x ∈ s, x < n := fun x hx => by
      have h1 := (hmem x).1 (by simp [hx])
      have h2 := hst x hx n List.mem_cons_self
      omega
    have htn : ∀ y ∈ t, y < n := fun y hy => by
      have h1 := (hmem y).1 (by simp [hy])
      have : y ≠ n := fun e => hnt (e ▸ hy)
      omega
    rw [not_has132_append hsn htn (fun x hx y hy => hst x hx y (List.mem_cons_of_mem _ hy))]
      at hav
    obtain ⟨hs', ht', hgt⟩ := hav
    set k := t.length with hk
    have hcard : t.toFinset.card = k := List.toFinset_card_of_nodup ht
    have htk : ∀ y ∈ t, y < k := by
      intro y hy
      by_contra hky
      have hsub : range (y + 1) ⊆ t.toFinset := by
        intro z hz
        rw [mem_range] at hz
        rw [List.mem_toFinset]
        have hzl := (hmem z).2 (by have := htn y hy; omega)
        simp only [List.mem_append, List.mem_cons] at hzl
        rcases hzl with hz' | rfl | hz'
        · have := hgt z hz' y hy; omega
        · have := htn y hy; omega
        · exact hz'
      have := card_le_card hsub
      simp at this; omega
    have htr : t.toFinset = range k :=
      eq_of_subset_of_card_le (fun y hy => by
        rw [List.mem_toFinset] at hy; exact mem_range.2 (htk y hy)) (by simp [hcard])
    have hsk : ∀ x ∈ s, k ≤ x := by
      intro x hx
      by_contra h
      have : x ∈ t := by
        rw [← List.mem_toFinset, htr, mem_range]; omega
      exact hst x hx x (List.mem_cons_of_mem _ this) rfl
    have hlen : s.length + 1 + k = n + 1 := by
      have := (perm_range_iff.2 ⟨List.nodup_append.2 ⟨hs, List.nodup_cons.2 ⟨hnt, ht⟩, hst⟩,
        hmem⟩).length_eq
      simp at this; omega
    have hback : (s.map (· - k)).map (· + k) = s := by
      rw [List.map_map]
      conv_rhs => rw [← List.map_id s]
      exact List.map_congr_left fun x hx => by have := hsk x hx; simp; omega
    refine ⟨⟨k, t, s.map (· - k)⟩, ?_, by simp only; rw [hback]⟩
    simp only [mem_sigma, mem_range, mem_product, mem_av, perm_range_iff]
    refine ⟨by omega, ⟨⟨ht, fun y => ⟨htk y, fun hy => by
      rw [← List.mem_toFinset, htr, mem_range]; exact hy⟩⟩, ht'⟩, ⟨⟨?_, fun x => ?_⟩, ?_⟩⟩
    · exact hs.map_on fun x hx y hy e => by have := hsk x hx; have := hsk y hy; omega
    · simp only [List.mem_map]
      constructor
      · rintro ⟨y, hy, rfl⟩; have := hsk y hy; have := hsn y hy; omega
      · intro hx
        refine ⟨x + k, ?_, by omega⟩
        have hxl := (hmem (x + k)).2 (by omega)
        simp only [List.mem_append, List.mem_cons] at hxl
        rcases hxl with h | h | h
        · exact h
        · omega
        · have := htk _ h; omega
    · rw [← has132_map_add _ k, hback]; exact hs'

/-- **MacMahon / Knuth.** The `132`-avoiding permutations of `{0, …, n-1}` number `catalan n`. -/
theorem card_av (n : ℕ) : #(av n) = catalan n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | n
    · simp [av, Has132, Finset.filter_singleton]
    · rw [card_av_succ, catalan_succ, ← Fin.sum_univ_eq_sum_range]
      refine Fintype.sum_congr _ _ fun i => ?_
      rw [ih i (by omega), ih (n - i) (by omega)]

/-- `l` contains the pattern `231`. -/
def Has231 (l : List ℕ) : Prop := ∃ x ∈ l, ∃ y ∈ l, ∃ z ∈ l, [x, y, z] <+ l ∧ z < x ∧ x < y

instance : DecidablePred Has231 := fun l => by unfold Has231; infer_instance

theorem has231_reverse (l : List ℕ) : Has231 l.reverse ↔ Has132 l := by
  rw [has132_iff]
  constructor
  · rintro ⟨x, -, y, -, z, -, h, h1, h2⟩
    exact ⟨z, y, x, by simpa using List.reverse_sublist.2 h, h1, h2⟩
  · rintro ⟨x, y, z, h, h1, h2⟩
    have h' : [z, y, x] <+ l.reverse := by
      simpa using List.reverse_sublist.2 h
    exact ⟨z, h'.subset (by simp), y, h'.subset (by simp), x, h'.subset (by simp), h', h1, h2⟩

/-- The `231`-avoiding (stack-sortable) permutations of `{0, …, n-1}`. -/
def av231 (n : ℕ) : Finset (List ℕ) :=
  (List.range n).permutations.toFinset.filter fun l => ¬ Has231 l

/-- **Knuth.** The `231`-avoiding (stack-sortable) permutations of `{0, …, n-1}` number
`catalan n`. -/
theorem card_av231 (n : ℕ) : #(av231 n) = catalan n := by
  rw [← card_av n]
  refine card_bij (fun l _ => l.reverse) ?_ ?_ ?_
  · intro l hl
    simp only [av231, mem_filter, List.mem_toFinset, List.mem_permutations] at hl
    rw [mem_av]
    refine ⟨(List.reverse_perm l).trans hl.1, fun h => hl.2 ?_⟩
    rw [← List.reverse_reverse l, has231_reverse]; exact h
  · intro l _ l' _ h; exact List.reverse_injective h
  · intro l hl
    rw [mem_av] at hl
    refine ⟨l.reverse, ?_, List.reverse_reverse l⟩
    simp only [av231, mem_filter, List.mem_toFinset, List.mem_permutations]
    exact ⟨(List.reverse_perm l).trans hl.1, fun h => hl.2 ((has231_reverse l).1 h)⟩

/-- Example: there are `14` stack-sortable permutations of `[4]`. -/
theorem card_av231_four : #(av231 4) = 14 := by
  rw [card_av231, catalan_succ]
  simp [Fin.sum_univ_succ, catalan_zero, catalan_one, catalan_two, catalan_three]

/-- Control: `0 2 1` contains `132`, and only `5` of the `3! = 6` permutations of `[3]` avoid it,
so the filter defining `av` removes something. -/
theorem card_av_three_lt : Has132 [0, 2, 1] ∧ #(av 3) = 5 ∧ #(av 3) < Nat.factorial 3 := by
  refine ⟨by decide, by rw [card_av, catalan_three], by rw [card_av, catalan_three]; decide⟩

end GraphClassics.Avoid132
