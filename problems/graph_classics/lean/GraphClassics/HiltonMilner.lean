import GraphClassics.CrossShadow
import Mathlib.Combinatorics.SetFamily.Compression.UV
import Mathlib.Combinatorics.SetFamily.Intersecting
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# The Hilton–Milner theorem

An intersecting family of `k`-subsets of an `n`-set (`2 ≤ k`, `2k ≤ n`) whose members have no
common point has at most `C(n - 1, k - 1) - C(n - k - 1, k - 1) + 1` members (Hilton and Milner,
1967). This strengthens the Erdős–Ko–Rado bound `C(n - 1, k - 1)` (Mathlib's
`Finset.erdos_ko_rado`) for families that are not stars.

* `GraphClassics.HiltonMilner.hilton_milner`: the theorem, stated like `Finset.erdos_ko_rado`.
* `GraphClassics.HiltonMilner.card_le`: the same on `range N`.
* `GraphClassics.HiltonMilner.card_le_of_shifted`: the shifted case.
* `GraphClassics.HiltonMilner.triangle_attains`: the bound is attained (`n = 4`, `k = 2`).

## Proof

Bulavka and Woodroofe's short proof (arXiv:2411.02513). For a shifted family, the link of `0` and
the members avoiding `0` satisfy the cross-intersecting bound of `CrossShadow`. To reach a shifted
family (their Lemma 3, after Frankl and Füredi), shift with Mathlib's UV-compressions `𝓒 {i} {j}`,
which keep the size and keep the family intersecting, until either the family is shifted or a shift
would create a common point `i`. In the second case every member meets `{i, j}` and both one-sided
kinds occur; relabel `i, j` as `0, 1`, shift among the points `≥ 2`, which gives
`[0, k] \ {0}` and `[0, k] \ {1}`, add every `k`-set through `0` and `1`, and shift again: every
shift keeps all `k`-subsets of `[0, k]`, so the result is shifted with no common point. Shifts that
change the family lower the sum of all elements of all members, which drives the inductions.
-/

set_option linter.unusedSectionVars false

namespace GraphClassics.HiltonMilner

open Finset UV GraphClassics.CrossShadow
open scoped FinsetFamily

/-- The weight of a family: the sum of all elements of all members. -/
def weight (G : Finset (Finset ℕ)) : ℕ := ∑ A ∈ G, ∑ x ∈ A, x

lemma compress_single {i j : ℕ} (hij : i ≠ j) (A : Finset ℕ) :
    compress {i} {j} A = if j ∈ A ∧ i ∉ A then insert i (A.erase j) else A := by
  unfold compress
  simp only [disjoint_singleton_left, singleton_subset_iff]
  by_cases h : j ∈ A ∧ i ∉ A
  · simp only [h.1, h.2, not_false_eq_true, and_self, ↓reduceIte]
    ext x; simp only [sup_eq_union, mem_sdiff, mem_union, mem_singleton, mem_insert, mem_erase]
    constructor
    · rintro ⟨hx | rfl, hxj⟩
      · exact Or.inr ⟨hxj, hx⟩
      · exact Or.inl rfl
    · rintro (rfl | ⟨hxj, hx⟩)
      · exact ⟨Or.inr rfl, hij⟩
      · exact ⟨Or.inl hx, hxj⟩
  · have h' : ¬ (i ∉ A ∧ j ∈ A) := fun h' => h ⟨h'.2, h'.1⟩
    simp only [h, h', ↓reduceIte]

/-- A member of the shifted family is an old member or an old member with `j` replaced by `i`. -/
lemma mem_compression_cases {i j : ℕ} (hij : i ≠ j) {G : Finset (Finset ℕ)} {A : Finset ℕ}
    (hA : A ∈ 𝓒 {i} {j} G) :
    A ∈ G ∨ ∃ B ∈ G, j ∈ B ∧ i ∉ B ∧ insert i (B.erase j) ∉ G ∧ A = insert i (B.erase j) := by
  rcases mem_compression.mp hA with ⟨h, _⟩ | ⟨hAG, B, hB, rfl⟩
  · exact Or.inl h
  · right
    rw [compress_single hij] at hAG ⊢
    by_cases h : j ∈ B ∧ i ∉ B
    · simp only [h.1, h.2, not_false_eq_true, and_self, ↓reduceIte] at hAG ⊢
      exact ⟨B, hB, h.1, h.2, hAG, rfl⟩
    · simp only [h, ↓reduceIte] at hAG
      exact absurd hB hAG

/-- A member whose shift is absent leaves the family. -/
lemma notMem_compression {i j : ℕ} (hij : i ≠ j) {G : Finset (Finset ℕ)} {A : Finset ℕ}
    (hA : A ∈ G) (hj : j ∈ A) (hi : i ∉ A) (hnew : insert i (A.erase j) ∉ G) :
    A ∉ 𝓒 {i} {j} G := by
  intro h
  rcases mem_compression.mp h with ⟨_, h2⟩ | ⟨h1, _⟩
  · rw [compress_single hij] at h2
    simp only [hj, hi, not_false_eq_true, and_self, ↓reduceIte] at h2
    exact hnew h2
  · exact h1 hA

lemma mem_compression_of_shift_mem {i j : ℕ} (hij : i ≠ j) {G : Finset (Finset ℕ)}
    {A : Finset ℕ} (hA : A ∈ G) (hstay : j ∈ A → i ∉ A → insert i (A.erase j) ∈ G) :
    A ∈ 𝓒 {i} {j} G := by
  refine mem_compression.mpr (Or.inl ⟨hA, ?_⟩)
  rw [compress_single hij]
  by_cases h : j ∈ A ∧ i ∉ A
  · simp only [h.1, h.2, not_false_eq_true, and_self, ↓reduceIte]; exact hstay h.1 h.2
  · simp only [h, ↓reduceIte]; exact hA

/-- Shifting keeps members inside `range N` of size `k`. -/
lemma uniform_compression {i j N k : ℕ} (hij : i < j) (hiN : i < N) {G : Finset (Finset ℕ)}
    (hG : ∀ A ∈ G, A ⊆ range N ∧ #A = k) : ∀ A ∈ 𝓒 {i} {j} G, A ⊆ range N ∧ #A = k := by
  intro A hA
  rcases mem_compression_cases hij.ne hA with h | ⟨B, hB, hjB, hiB, _, rfl⟩
  · exact hG A h
  · refine ⟨insert_subset (mem_range.mpr hiN) ((erase_subset _ _).trans (hG B hB).1), ?_⟩
    rw [card_insert_of_notMem (fun h => hiB (mem_of_mem_erase h)), card_erase_of_mem hjB,
      (hG B hB).2]
    have : 0 < k := (hG B hB).2 ▸ card_pos.mpr ⟨j, hjB⟩
    omega

/-- Shifting keeps a family intersecting. -/
lemma inter_compression {i j : ℕ} (hij : i ≠ j) {G : Finset (Finset ℕ)}
    (hG : ∀ A ∈ G, ∀ B ∈ G, (A ∩ B).Nonempty) :
    ∀ A ∈ 𝓒 {i} {j} G, ∀ B ∈ 𝓒 {i} {j} G, (A ∩ B).Nonempty := by
  -- a moved member against a member that stays
  have key : ∀ A ∈ G, j ∈ A → i ∉ A → ∀ B ∈ 𝓒 {i} {j} G, B ∈ G →
      (insert i (A.erase j) ∩ B).Nonempty := by
    intro A hA hjA hiA B hB hBG
    obtain ⟨z, hz⟩ := hG A hA B hBG
    rw [mem_inter] at hz
    by_cases hzj : z = j
    · subst hzj
      by_cases hiB : i ∈ B
      · exact ⟨i, mem_inter.mpr ⟨mem_insert_self _ _, hiB⟩⟩
      · -- `B` stays although it could move, so its shift is a member
        have hB' : insert i (B.erase z) ∈ G := by
          rcases mem_compression.mp hB with ⟨_, h2⟩ | ⟨h1, _⟩
          · rw [compress_single hij] at h2
            simp only [hz.2, hiB, not_false_eq_true, and_self, ↓reduceIte] at h2
            exact h2
          · exact absurd hBG h1
        obtain ⟨w, hw⟩ := hG A hA _ hB'
        rw [mem_inter, mem_insert, mem_erase] at hw
        rcases hw with ⟨hwA, rfl | ⟨hwz, hwB⟩⟩
        · exact absurd hwA hiA
        · exact ⟨w, mem_inter.mpr ⟨mem_insert_of_mem (mem_erase.mpr ⟨hwz, hwA⟩), hwB⟩⟩
    · exact ⟨z, mem_inter.mpr ⟨mem_insert_of_mem (mem_erase.mpr ⟨hzj, hz.1⟩), hz.2⟩⟩
  intro A hA B hB
  rcases mem_compression_cases hij hA with hAG | ⟨A₀, hA₀, hjA, hiA, _, rfl⟩ <;>
    rcases mem_compression_cases hij hB with hBG | ⟨B₀, hB₀, hjB, hiB, _, rfl⟩
  · exact hG A hAG B hBG
  · rw [inter_comm]; exact key B₀ hB₀ hjB hiB A hA hAG
  · exact key A₀ hA₀ hjA hiA B hB hBG
  · exact ⟨i, mem_inter.mpr ⟨mem_insert_self _ _, mem_insert_self _ _⟩⟩

/-- A shift that changes the family lowers its weight. -/
lemma weight_compression_lt {i j : ℕ} (hij : i < j) {G : Finset (Finset ℕ)}
    (hne : 𝓒 {i} {j} G ≠ G) : weight (𝓒 {i} {j} G) < weight G := by
  have q : ∀ Q ∈ {A ∈ G | compress {i} {j} A ∉ G}, ∑ x ∈ compress {i} {j} Q, x < ∑ x ∈ Q, x := by
    intro Q hQ
    obtain ⟨hQG, hcQ⟩ := mem_filter.mp hQ
    rw [compress_single hij.ne] at hcQ ⊢
    by_cases h : j ∈ Q ∧ i ∉ Q
    · simp only [h.1, h.2, not_false_eq_true, and_self, ↓reduceIte]
      have := sum_insert_erase h.1 h.2
      omega
    · simp only [h, ↓reduceIte] at hcQ
      exact absurd hQG hcQ
  have uA : {A ∈ G | compress {i} {j} A ∈ G} ∪ {A ∈ G | compress {i} {j} A ∉ G} = G :=
    filter_union_filter_not_eq _ _
  have ne₂ : {A ∈ G | compress {i} {j} A ∉ G}.Nonempty := by
    rw [nonempty_iff_ne_empty]
    intro a
    apply hne
    rw [compression, filter_image, a, image_empty, union_empty]
    rwa [a, union_empty] at uA
  rw [weight, weight, compression, sum_union compress_disjoint]
  conv_rhs => rw [← uA]
  rw [sum_union (disjoint_filter_filter_not _ _ _), add_lt_add_iff_left, filter_image,
    sum_image compress_injOn]
  exact sum_lt_sum_of_nonempty ne₂ q

/-- `k`-subsets of `range N`. -/
def Unif (N k : ℕ) (G : Finset (Finset ℕ)) : Prop := ∀ A ∈ G, A ⊆ range N ∧ #A = k

/-- Pairwise intersecting. -/
def Inter (G : Finset (Finset ℕ)) : Prop := ∀ A ∈ G, ∀ B ∈ G, (A ∩ B).Nonempty

/-- No point lies in every member. -/
def NonTriv (G : Finset (Finset ℕ)) : Prop := ∀ x, ∃ A ∈ G, x ∉ A

/-- **Shift until something goes wrong.** An intersecting `k`-uniform family on `range N` with no
common point can be replaced by one of the same size that is shifted, or whose members all meet
`{i, j}` with both `i ∈ A, j ∉ A` and `j ∈ A, i ∉ A` occurring. -/
lemma exists_shifted_or_pair {N k : ℕ} :
    ∀ G : Finset (Finset ℕ), Unif N k G → Inter G → NonTriv G →
      ∃ G' : Finset (Finset ℕ), Unif N k G' ∧ Inter G' ∧ NonTriv G' ∧ #G' = #G ∧
        (Shifted 0 G' ∨ ∃ i j, i < j ∧ j < N ∧ (∀ A ∈ G', i ∈ A ∨ j ∈ A) ∧
          (∃ A ∈ G', i ∈ A ∧ j ∉ A) ∧ (∃ A ∈ G', j ∈ A ∧ i ∉ A)) := by
  suffices h : ∀ w, ∀ G : Finset (Finset ℕ), weight G = w → Unif N k G → Inter G → NonTriv G →
      ∃ G' : Finset (Finset ℕ), Unif N k G' ∧ Inter G' ∧ NonTriv G' ∧ #G' = #G ∧
        (Shifted 0 G' ∨ ∃ i j, i < j ∧ j < N ∧ (∀ A ∈ G', i ∈ A ∨ j ∈ A) ∧
          (∃ A ∈ G', i ∈ A ∧ j ∉ A) ∧ (∃ A ∈ G', j ∈ A ∧ i ∉ A)) from
    fun G => h _ G rfl
  intro w
  induction w using Nat.strong_induction_on with
  | _ w ih =>
  intro G hw hU hI hN
  by_cases hS : Shifted 0 G
  · exact ⟨G, hU, hI, hN, rfl, Or.inl hS⟩
  simp only [Shifted, not_forall] at hS
  obtain ⟨A, hA, i, j, -, hij, hjA, hiA, hnew⟩ := hS
  have hjN : j < N := mem_range.mp ((hU A hA).1 hjA)
  set G₂ := 𝓒 {i} {j} G
  have hne : G₂ ≠ G := by
    intro h
    have := notMem_compression hij.ne hA hjA hiA hnew
    exact this (by rw [show 𝓒 {i} {j} G = G from h]; exact hA)
  have hU₂ := uniform_compression hij (by omega) hU
  have hI₂ := inter_compression hij.ne hI
  by_cases hN₂ : NonTriv G₂
  · obtain ⟨G', h1, h2, h3, h4, h5⟩ := ih _ (hw ▸ weight_compression_lt hij hne) G₂ rfl hU₂ hI₂ hN₂
    exact ⟨G', h1, h2, h3, h4.trans (card_compression _ _ _), h5⟩
  simp only [NonTriv, not_forall, not_exists, not_and, not_not] at hN₂
  obtain ⟨x, hx⟩ := hN₂
  -- a member that leaves the family has `j` and not `i`, and its shift contains `x`
  have hmove : ∀ B ∈ G, B ∉ G₂ → j ∈ B ∧ i ∉ B ∧ x ∈ insert i (B.erase j) := by
    intro B hB hB₂
    have hc := compress_mem_compression (u := ({i} : Finset ℕ)) (v := {j}) hB
    have hcG : compress {i} {j} B ∉ G := fun h =>
      hB₂ (mem_compression.mpr (Or.inl ⟨hB, h⟩))
    rw [compress_single hij.ne] at hc hcG
    by_cases h : j ∈ B ∧ i ∉ B
    · simp only [h.1, h.2, not_false_eq_true, and_self, ↓reduceIte] at hc
      exact ⟨h.1, h.2, hx _ hc⟩
    · simp only [h, ↓reduceIte] at hcG
      exact absurd hB hcG
  have hxi : x = i := by
    by_contra hxi
    obtain ⟨B, hB, hxB⟩ := hN x
    by_cases hB₂ : B ∈ G₂
    · exact hxB (hx B hB₂)
    · obtain ⟨-, -, h⟩ := hmove B hB hB₂
      rcases mem_insert.mp h with h | h
      · exact hxi h
      · exact hxB (mem_of_mem_erase h)
  subst hxi
  have hpair : ∀ B ∈ G, x ∈ B ∨ j ∈ B := by
    intro B hB
    by_cases hB₂ : B ∈ G₂
    · exact Or.inl (hx B hB₂)
    · exact Or.inr (hmove B hB hB₂).1
  obtain ⟨B, hB, hjB⟩ := hN j
  exact ⟨G, hU, hI, hN, rfl, Or.inr ⟨x, j, hij, hjN, hpair,
    ⟨B, hB, (hpair B hB).resolve_right hjB, hjB⟩, ⟨A, hA, hjA, hiA⟩⟩⟩

lemma swap_lt {a b N x : ℕ} (ha : a < N) (hb : b < N) (hx : x < N) : Equiv.swap a b x < N := by
  rw [Equiv.swap_apply_def]; split_ifs <;> assumption

/-- **Relabel the pair as `{0, 1}`.** -/
lemma exists_pair_zero_one {N k : ℕ} {G : Finset (Finset ℕ)} (hU : Unif N k G) (hI : Inter G)
    {i j : ℕ} (hij : i < j) (hjN : j < N) (hpair : ∀ A ∈ G, i ∈ A ∨ j ∈ A)
    (hA : ∃ A ∈ G, i ∈ A ∧ j ∉ A) (hB : ∃ A ∈ G, j ∈ A ∧ i ∉ A) :
    ∃ G' : Finset (Finset ℕ), Unif N k G' ∧ Inter G' ∧ #G' = #G ∧ (∀ A ∈ G', 0 ∈ A ∨ 1 ∈ A) ∧
      (∃ A ∈ G', 0 ∈ A ∧ 1 ∉ A) ∧ (∃ A ∈ G', 1 ∈ A ∧ 0 ∉ A) := by
  set j' := Equiv.swap 0 i j
  let σ : Equiv.Perm ℕ := (Equiv.swap 0 i).trans (Equiv.swap 1 j')
  have hj'0 : j' ≠ 0 := by
    intro h
    have : Equiv.swap 0 i j = Equiv.swap 0 i i := by rw [Equiv.swap_apply_right]; exact h
    exact hij.ne (Equiv.injective _ this).symm
  have hσi : σ i = 0 := by
    simp only [σ, Equiv.trans_apply, Equiv.swap_apply_right]
    exact Equiv.swap_apply_of_ne_of_ne (by omega) hj'0.symm
  have hσj : σ j = 1 := by
    simp only [σ, Equiv.trans_apply]
    exact Equiv.swap_apply_right _ _
  have hσN : ∀ x < N, σ x < N := by
    intro x hx
    have h0 : 0 < N := by omega
    have hi : i < N := by omega
    have hj' : j' < N := swap_lt h0 hi hjN
    exact swap_lt (by omega) hj' (swap_lt h0 hi hx)
  let f : Finset ℕ → Finset ℕ := fun A => A.map σ.toEmbedding
  have hf : Function.Injective f := fun A B h => map_injective σ.toEmbedding h
  have hmem : ∀ A x, σ x ∈ f A ↔ x ∈ A := fun A x => mem_map' σ.toEmbedding
  refine ⟨G.image f, fun B hB => ?_, fun A hA B hB => ?_, card_image_of_injective _ hf,
    fun B hB => ?_, ?_, ?_⟩
  · obtain ⟨A, hA, rfl⟩ := mem_image.mp hB
    refine ⟨fun y hy => ?_, by rw [card_map]; exact (hU A hA).2⟩
    obtain ⟨x, hx, rfl⟩ := mem_map.mp hy
    exact mem_range.mpr (hσN x (mem_range.mp ((hU A hA).1 hx)))
  · obtain ⟨A₀, hA₀, rfl⟩ := mem_image.mp hA
    obtain ⟨B₀, hB₀, rfl⟩ := mem_image.mp hB
    obtain ⟨z, hz⟩ := hI A₀ hA₀ B₀ hB₀
    rw [mem_inter] at hz
    exact ⟨σ z, mem_inter.mpr ⟨(hmem A₀ z).mpr hz.1, (hmem B₀ z).mpr hz.2⟩⟩
  · obtain ⟨A, hA, rfl⟩ := mem_image.mp hB
    rw [← hσi, ← hσj, hmem, hmem]
    exact hpair A hA
  · obtain ⟨A, hA, h1, h2⟩ := hA
    exact ⟨f A, mem_image_of_mem _ hA, by rw [← hσi, hmem]; exact h1,
      by rw [← hσj, hmem]; exact h2⟩
  · obtain ⟨A, hA, h1, h2⟩ := hB
    exact ⟨f A, mem_image_of_mem _ hA, by rw [← hσj, hmem]; exact h1,
      by rw [← hσi, hmem]; exact h2⟩

/-- Shifts above `1` do not change membership of `0` and `1`. -/
lemma mem_compress_low {i j x : ℕ} (hij : i < j) (hi : 2 ≤ i) (hx : x < 2) (A : Finset ℕ) :
    x ∈ compress {i} {j} A ↔ x ∈ A := by
  rw [compress_single hij.ne]
  split_ifs
  · simp only [mem_insert, mem_erase]
    constructor
    · rintro (h | ⟨_, h⟩)
      · omega
      · exact h
    · intro h; exact Or.inr ⟨by omega, h⟩
  · rfl

/-- **Shift above `1`.** Shifting among the points `≥ 2` keeps a family whose members meet `{0, 1}`,
with both one-sided kinds present, and makes it shifted from `2`. -/
lemma exists_shifted_two {N k : ℕ} :
    ∀ G : Finset (Finset ℕ), Unif N k G → Inter G → (∀ A ∈ G, 0 ∈ A ∨ 1 ∈ A) →
      (∃ A ∈ G, 0 ∈ A ∧ 1 ∉ A) → (∃ A ∈ G, 1 ∈ A ∧ 0 ∉ A) →
      ∃ G' : Finset (Finset ℕ), Unif N k G' ∧ Inter G' ∧ #G' = #G ∧ (∀ A ∈ G', 0 ∈ A ∨ 1 ∈ A) ∧
        (∃ A ∈ G', 0 ∈ A ∧ 1 ∉ A) ∧ (∃ A ∈ G', 1 ∈ A ∧ 0 ∉ A) ∧ Shifted 2 G' := by
  suffices h : ∀ w, ∀ G : Finset (Finset ℕ), weight G = w → Unif N k G → Inter G →
      (∀ A ∈ G, 0 ∈ A ∨ 1 ∈ A) → (∃ A ∈ G, 0 ∈ A ∧ 1 ∉ A) → (∃ A ∈ G, 1 ∈ A ∧ 0 ∉ A) →
      ∃ G' : Finset (Finset ℕ), Unif N k G' ∧ Inter G' ∧ #G' = #G ∧ (∀ A ∈ G', 0 ∈ A ∨ 1 ∈ A) ∧
        (∃ A ∈ G', 0 ∈ A ∧ 1 ∉ A) ∧ (∃ A ∈ G', 1 ∈ A ∧ 0 ∉ A) ∧ Shifted 2 G' from
    fun G => h _ G rfl
  intro w
  induction w using Nat.strong_induction_on with
  | _ w ih =>
  intro G hw hU hI h01 hA hB
  by_cases hS : Shifted 2 G
  · exact ⟨G, hU, hI, rfl, h01, hA, hB, hS⟩
  simp only [Shifted, not_forall] at hS
  obtain ⟨A, hAG, i, j, hi2, hij, hjA, hiA, hnew⟩ := hS
  have hjN : j < N := mem_range.mp ((hU A hAG).1 hjA)
  have hne : 𝓒 {i} {j} G ≠ G := by
    intro h
    have := notMem_compression hij.ne hAG hjA hiA hnew
    exact this (by rw [h]; exact hAG)
  have hlow : ∀ x < 2, ∀ B ∈ 𝓒 {i} {j} G, ∃ B₀ ∈ G, (x ∈ B ↔ x ∈ B₀) ∧
      ((1 - x) ∈ B ↔ (1 - x) ∈ B₀) := by
    intro x hx B hB
    rcases mem_compression_cases hij.ne hB with h | ⟨B₀, hB₀, hjB, hiB, -, rfl⟩
    · exact ⟨B, h, Iff.rfl, Iff.rfl⟩
    · have h1 := mem_compress_low hij hi2 hx B₀
      have h2 := mem_compress_low hij hi2 (show 1 - x < 2 by omega) B₀
      rw [compress_single hij.ne] at h1 h2
      simp only [hjB, hiB, not_false_eq_true, and_self, ↓reduceIte] at h1 h2
      exact ⟨B₀, hB₀, h1, h2⟩
  have hwit : ∀ x < 2, (∃ A ∈ G, x ∈ A ∧ (1 - x) ∉ A) →
      ∃ A ∈ 𝓒 {i} {j} G, x ∈ A ∧ (1 - x) ∉ A := by
    rintro x hx ⟨A, hA, h1, h2⟩
    refine ⟨_, compress_mem_compression hA, ?_, ?_⟩
    · rw [mem_compress_low hij hi2 hx]; exact h1
    · rw [mem_compress_low hij hi2 (by omega)]; exact h2
  obtain ⟨G', h1, h2, h3, h4, h5, h6, h7⟩ := ih _ (hw ▸ weight_compression_lt hij hne) _ rfl
    (uniform_compression hij (by omega) hU) (inter_compression hij.ne hI)
    (fun B hB => by
      obtain ⟨B₀, hB₀, e0, e1⟩ := hlow 0 (by omega) B hB
      rw [e0, show (1 : ℕ) = 1 - 0 from rfl, e1]; exact h01 B₀ hB₀)
    (hwit 0 (by omega) hA) (hwit 1 (by omega) hB)
  exact ⟨G', h1, h2, h3.trans (card_compression _ _ _), h4, h5, h6, h7⟩

/-- **Add the sets through `0` and `1`.** A family shifted from `2` with both one-sided kinds
contains `[0, k] \ {0}` and `[0, k] \ {1}`; adding every `k`-set through `0` and `1` keeps it
intersecting and puts every `k`-subset of `[0, k]` in it. -/
lemma exists_boundary {N k : ℕ} (hk : 1 ≤ k) (hkN : k + 1 ≤ N) {G : Finset (Finset ℕ)}
    (hU : Unif N k G) (hI : Inter G) (h01 : ∀ A ∈ G, 0 ∈ A ∨ 1 ∈ A)
    (hA : ∃ A ∈ G, 0 ∈ A ∧ 1 ∉ A) (hB : ∃ A ∈ G, 1 ∈ A ∧ 0 ∉ A) (hS : Shifted 2 G) :
    ∃ G' : Finset (Finset ℕ), Unif N k G' ∧ Inter G' ∧ #G ≤ #G' ∧
      ∀ x ∈ range (k + 1), (range (k + 1)).erase x ∈ G' := by
  -- a member with `x` and not `y` (`{x, y} = {0, 1}`) gives `[0, k] \ {y}`
  have hseg : ∀ x y, x < 2 → y < 2 → x ≠ y → (∃ A ∈ G, x ∈ A ∧ y ∉ A) →
      (range (k + 1)).erase y ∈ G := by
    rintro x y hx hy hxy ⟨A, hAG, hxA, hyA⟩
    have h := init_mem hS A hAG
    have hlow : A.filter (· < 2) = {x} := by
      ext z; simp only [mem_filter, mem_singleton]
      constructor
      · rintro ⟨hz, hz2⟩
        by_contra hzx
        have : z = y := by omega
        exact hyA (this ▸ hz)
      · rintro rfl; exact ⟨hxA, hx⟩
    have hup : A.filter (2 ≤ ·) = A.erase x := by
      ext z; simp only [mem_filter, mem_erase]
      constructor
      · rintro ⟨hz, hz2⟩; exact ⟨by omega, hz⟩
      · rintro ⟨hzx, hz⟩
        refine ⟨hz, ?_⟩
        by_contra h2
        have : z = y := by omega
        exact hyA (this ▸ hz)
    rw [hlow, hup, card_erase_of_mem hxA, (hU A hAG).2] at h
    convert h using 1
    ext z; simp only [mem_erase, mem_range, mem_union, mem_singleton, mem_Ico]
    omega
  have hE0 := hseg 1 0 (by omega) (by omega) (by omega) hB
  have hE1 := hseg 0 1 (by omega) (by omega) (by omega) hA
  set T := (powersetCard k (range N)).filter (fun A => 0 ∈ A ∧ 1 ∈ A)
  refine ⟨G ∪ T, fun A hA => ?_, fun A hA B hB => ?_, card_le_card subset_union_left,
    fun x hx => ?_⟩
  · rcases mem_union.mp hA with h | h
    · exact hU A h
    · exact mem_powersetCard.mp (mem_filter.mp h).1
  · rcases mem_union.mp hA with hA | hA <;> rcases mem_union.mp hB with hB | hB
    · exact hI A hA B hB
    · have hB' := (mem_filter.mp hB).2
      rcases h01 A hA with h | h
      · exact ⟨0, mem_inter.mpr ⟨h, hB'.1⟩⟩
      · exact ⟨1, mem_inter.mpr ⟨h, hB'.2⟩⟩
    · have hA' := (mem_filter.mp hA).2
      rcases h01 B hB with h | h
      · exact ⟨0, mem_inter.mpr ⟨hA'.1, h⟩⟩
      · exact ⟨1, mem_inter.mpr ⟨hA'.2, h⟩⟩
    · exact ⟨0, mem_inter.mpr ⟨(mem_filter.mp hA).2.1, (mem_filter.mp hB).2.1⟩⟩
  · have hx' := mem_range.mp hx
    rcases Nat.lt_or_ge x 2 with h2 | h2
    · rcases (show x = 0 ∨ x = 1 by omega) with rfl | rfl
      · exact mem_union_left _ hE0
      · exact mem_union_left _ hE1
    · refine mem_union_right _ (mem_filter.mpr ⟨mem_powersetCard.mpr ⟨?_, ?_⟩, ?_, ?_⟩)
      · exact (erase_subset _ _).trans (range_subset_range.mpr (by omega))
      · rw [card_erase_of_mem hx, card_range]; omega
      · exact mem_erase.mpr ⟨by omega, mem_range.mpr (by omega)⟩
      · exact mem_erase.mpr ⟨by omega, mem_range.mpr (by omega)⟩

/-- **Shift with the boundary kept.** Every shift keeps all `k`-subsets of `[0, k]`, so shifting
until stable gives a shifted family that still contains them. -/
lemma exists_shifted_boundary {N k : ℕ} :
    ∀ G : Finset (Finset ℕ), Unif N k G → Inter G →
      (∀ x ∈ range (k + 1), (range (k + 1)).erase x ∈ G) →
      ∃ G' : Finset (Finset ℕ), Unif N k G' ∧ Inter G' ∧ #G' = #G ∧
        (∀ x ∈ range (k + 1), (range (k + 1)).erase x ∈ G') ∧ Shifted 0 G' := by
  suffices h : ∀ w, ∀ G : Finset (Finset ℕ), weight G = w → Unif N k G → Inter G →
      (∀ x ∈ range (k + 1), (range (k + 1)).erase x ∈ G) →
      ∃ G' : Finset (Finset ℕ), Unif N k G' ∧ Inter G' ∧ #G' = #G ∧
        (∀ x ∈ range (k + 1), (range (k + 1)).erase x ∈ G') ∧ Shifted 0 G' from
    fun G => h _ G rfl
  intro w
  induction w using Nat.strong_induction_on with
  | _ w ih =>
  intro G hw hU hI hD
  by_cases hS : Shifted 0 G
  · exact ⟨G, hU, hI, rfl, hD, hS⟩
  simp only [Shifted, not_forall] at hS
  obtain ⟨A, hAG, i, j, -, hij, hjA, hiA, hnew⟩ := hS
  have hjN : j < N := mem_range.mp ((hU A hAG).1 hjA)
  have hne : 𝓒 {i} {j} G ≠ G := by
    intro h
    have := notMem_compression hij.ne hAG hjA hiA hnew
    exact this (by rw [h]; exact hAG)
  have hD' : ∀ x ∈ range (k + 1), (range (k + 1)).erase x ∈ 𝓒 {i} {j} G := by
    intro x hx
    refine mem_compression_of_shift_mem hij.ne (hD x hx) fun hj hi => ?_
    have hjk := mem_range.mp (mem_of_mem_erase hj)
    have hix : i = x := by
      by_contra h
      exact hi (mem_erase.mpr ⟨h, mem_range.mpr (by omega)⟩)
    subst hix
    have : insert i (((range (k + 1)).erase i).erase j) = (range (k + 1)).erase j := by
      ext z; simp only [mem_insert, mem_erase, mem_range]; omega
    rw [this]
    exact hD j (mem_range.mpr hjk)
  obtain ⟨G', h1, h2, h3, h4, h5⟩ := ih _ (hw ▸ weight_compression_lt hij hne) _ rfl
    (uniform_compression hij (by omega) hU) (inter_compression hij.ne hI) hD'
  exact ⟨G', h1, h2, h3.trans (card_compression _ _ _), h4, h5⟩

/-- **Hilton–Milner for shifted families**, via the cross-intersecting bound on the link of `0`. -/
theorem card_le_of_shifted {N k : ℕ} (hk : 2 ≤ k) (hkN : 2 * k ≤ N) {G : Finset (Finset ℕ)}
    (hS : Shifted 0 G) (hU : Unif N k G) (hI : Inter G) (hN : NonTriv G) :
    #G ≤ (N - 1).choose (k - 1) - (N - 1 - k).choose (k - 1) + 1 := by
  have hground : Ico 1 (1 + (N - 1)) = (range N).erase 0 := by
    ext z; simp only [mem_Ico, mem_erase, mem_range]; omega
  obtain ⟨B₀, hB₀, h0B₀⟩ := hN 0
  have h := card_add_card_le 1 (N - 1) k ((G.filter (0 ∈ ·)).image (·.erase 0))
    (G.filter (0 ∉ ·)) hk (by omega) (fun A hA => ?_) (fun B hB => ?_)
    ⟨B₀, mem_filter.mpr ⟨hB₀, h0B₀⟩⟩ (fun A hA B hB => ?_) (fun B hB y hy => ?_)
    (fun B hB i j hi hij hj hiB => ?_)
  · rw [card_split G 0]; omega
  · obtain ⟨h0A, hA⟩ := mem_link.mp hA
    have := hU _ hA
    rw [hground]
    refine ⟨fun z hz => mem_erase.mpr ⟨fun h => h0A (h ▸ hz), this.1 (mem_insert_of_mem hz)⟩, ?_⟩
    have := this.2; rw [card_insert_of_notMem h0A] at this; omega
  · obtain ⟨hBG, h0B⟩ := mem_filter.mp hB
    rw [hground]
    exact ⟨fun z hz => mem_erase.mpr ⟨fun h => h0B (h ▸ hz), (hU B hBG).1 hz⟩, (hU B hBG).2⟩
  · obtain ⟨h0A, hA⟩ := mem_link.mp hA
    obtain ⟨hBG, h0B⟩ := mem_filter.mp hB
    obtain ⟨z, hz⟩ := hI _ hA B hBG
    rw [mem_inter, mem_insert] at hz
    rcases hz with ⟨rfl | hzA, hzB⟩
    · exact absurd hzB h0B
    · exact ⟨z, mem_inter.mpr ⟨hzA, hzB⟩⟩
  · obtain ⟨hBG, h0B⟩ := mem_filter.mp hB
    have hy0 : y ≠ 0 := fun h => h0B (h ▸ hy)
    exact mem_link.mpr ⟨fun h => h0B (mem_of_mem_erase h),
      hS B hBG 0 y le_rfl (by omega) hy h0B⟩
  · obtain ⟨hBG, h0B⟩ := mem_filter.mp hB
    refine mem_filter.mpr ⟨hS B hBG i j (Nat.zero_le _) hij hj hiB, ?_⟩
    simp only [mem_insert, mem_erase, not_or]
    exact ⟨by omega, fun h => h0B h.2⟩

/-- **Hilton–Milner on `range N`.** -/
theorem card_le {N k : ℕ} (hk : 2 ≤ k) (hkN : 2 * k ≤ N) {G : Finset (Finset ℕ)}
    (hU : Unif N k G) (hI : Inter G) (hN : NonTriv G) :
    #G ≤ (N - 1).choose (k - 1) - (N - 1 - k).choose (k - 1) + 1 := by
  obtain ⟨G₁, hU₁, hI₁, hN₁, hc₁, hS₁ | ⟨i, j, hij, hjN, hpair, hA, hB⟩⟩ :=
    exists_shifted_or_pair G hU hI hN
  · rw [← hc₁]; exact card_le_of_shifted hk hkN hS₁ hU₁ hI₁ hN₁
  obtain ⟨G₂, hU₂, hI₂, hc₂, h01, hA₂, hB₂⟩ := exists_pair_zero_one hU₁ hI₁ hij hjN hpair hA hB
  obtain ⟨G₃, hU₃, hI₃, hc₃, h01₃, hA₃, hB₃, hS₃⟩ := exists_shifted_two G₂ hU₂ hI₂ h01 hA₂ hB₂
  obtain ⟨G₄, hU₄, hI₄, hc₄, hD₄⟩ := exists_boundary (by omega) (by omega) hU₃ hI₃ h01₃ hA₃ hB₃ hS₃
  obtain ⟨G₅, hU₅, hI₅, hc₅, hD₅, hS₅⟩ := exists_shifted_boundary G₄ hU₄ hI₄ hD₄
  have hN₅ : NonTriv G₅ := by
    intro x
    by_cases hx : x ∈ range (k + 1)
    · exact ⟨_, hD₅ x hx, notMem_erase _ _⟩
    · exact ⟨_, hD₅ 0 (mem_range.mpr (by omega)), fun h => hx (mem_of_mem_erase h)⟩
  have := card_le_of_shifted hk hkN hS₅ hU₅ hI₅ hN₅
  omega

/-- **The Hilton–Milner theorem** (1967), in the form of Mathlib's `Finset.erdos_ko_rado`: an
intersecting family of `k`-subsets of `Fin n` (`2 ≤ k`, `2k ≤ n`) whose members have no common
point has at most `C(n - 1, k - 1) - C(n - k - 1, k - 1) + 1` members. -/
theorem hilton_milner {n k : ℕ} {𝒜 : Finset (Finset (Fin n))}
    (h𝒜 : (𝒜 : Set (Finset (Fin n))).Intersecting) (h₂ : (𝒜 : Set (Finset (Fin n))).Sized k)
    (hk : 2 ≤ k) (hkn : 2 * k ≤ n) (hnt : ∀ x : Fin n, ∃ A ∈ 𝒜, x ∉ A) :
    #𝒜 ≤ (n - 1).choose (k - 1) - (n - 1 - k).choose (k - 1) + 1 := by
  let f : Finset (Fin n) → Finset ℕ := fun A => A.map Fin.valEmbedding
  have hf : Function.Injective f := fun A B h => map_injective Fin.valEmbedding h
  have hmem : ∀ (A : Finset (Fin n)) (x : Fin n), (x : ℕ) ∈ f A ↔ x ∈ A :=
    fun A x => mem_map' Fin.valEmbedding
  rw [← card_image_of_injective 𝒜 hf]
  refine card_le hk hkn (fun B hB => ?_) (fun A hA B hB => ?_) (fun x => ?_)
  · obtain ⟨A, hA, rfl⟩ := mem_image.mp hB
    refine ⟨fun y hy => ?_, by rw [card_map]; exact h₂ hA⟩
    obtain ⟨x, -, rfl⟩ := mem_map.mp hy
    exact mem_range.mpr x.isLt
  · obtain ⟨A₀, hA₀, rfl⟩ := mem_image.mp hA
    obtain ⟨B₀, hB₀, rfl⟩ := mem_image.mp hB
    obtain ⟨z, hz⟩ := not_disjoint_iff.mp (h𝒜 hA₀ hB₀)
    exact ⟨z, mem_inter.mpr ⟨(hmem A₀ z).mpr hz.1, (hmem B₀ z).mpr hz.2⟩⟩
  · by_cases hx : x < n
    · obtain ⟨A, hA, hxA⟩ := hnt ⟨x, hx⟩
      exact ⟨f A, mem_image_of_mem _ hA, fun h => hxA ((hmem A ⟨x, hx⟩).mp h)⟩
    · obtain ⟨A, hA, -⟩ := hnt ⟨0, by omega⟩
      refine ⟨f A, mem_image_of_mem _ hA, fun h => ?_⟩
      obtain ⟨y, -, hy⟩ := mem_map.mp h
      exact hx (hy ▸ y.isLt)

/-- The hypotheses of `hilton_milner` are satisfiable and its bound is attained: the triangle
`{01, 02, 12}` in `Fin 4` (`k = 2`) is intersecting with no common point and has
`C(3, 1) - C(1, 1) + 1 = 3` members. -/
theorem triangle_attains :
    let 𝒜 : Finset (Finset (Fin 4)) := {{0, 1}, {0, 2}, {1, 2}}
    (𝒜 : Set (Finset (Fin 4))).Intersecting ∧ (𝒜 : Set (Finset (Fin 4))).Sized 2 ∧
      (∀ x : Fin 4, ∃ A ∈ 𝒜, x ∉ A) ∧
      #𝒜 = (4 - 1).choose (2 - 1) - (4 - 1 - 2).choose (2 - 1) + 1 := by
  refine ⟨?_, ?_, by decide, by decide⟩
  · intro A hA B hB
    simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hA hB
    rcases hA with rfl | rfl | rfl <;> rcases hB with rfl | rfl | rfl <;> decide
  · intro A hA
    simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hA
    rcases hA with rfl | rfl | rfl <;> decide

end GraphClassics.HiltonMilner
