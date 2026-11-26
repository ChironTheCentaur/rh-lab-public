import Mathlib.Combinatorics.SetFamily.Compression.UV
import Mathlib.Combinatorics.SetFamily.Compression.Down
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.InformationTheory.Hamming

/-!
# Kleitman's diameter theorem

A family of subsets of an `n`-set in which any two members have symmetric difference of size at
most `d`, where `d < n`, has at most `∑_{i ≤ t} C(n, i)` members if `d = 2t`, and at most
`2 ∑_{i ≤ t} C(n - 1, i)` members if `d = 2t + 1` (Kleitman 1966). Equivalently, a subset of the
Hamming cube `{0,1}^n` of diameter at most `d < n` is no larger than those bounds.

## Main declarations

* `GraphClassics.KleitmanDiameter.card_le_of_symmDiff_le_even` and `..._odd`: the theorem for
  families `F : Finset (Finset (Fin n))`.
* `GraphClassics.KleitmanDiameter.card_le_of_hammingDist_le_even` and `..._odd`: the same for
  subsets of `Fin n → Bool` with Hamming distance.
* `GraphClassics.KleitmanDiameter.card_le_of_union_le`: the union form behind it (Kleitman): if
  `|A ∪ B| ≤ d < n` for all members, the same bounds hold.
* `GraphClassics.KleitmanDiameter.ball_card` and `ball_symmDiff_le`: the even bound is attained by
  the sets of size at most `t`.
* `GraphClassics.KleitmanDiameter.control`: the hypothesis `d < n` is needed (`n = d = 2`: all
  four subsets of a 2-set have pairwise symmetric difference at most 2, but the bound is 3).

## Proof

1. Down-compression (`Down.compression`) keeps the size and the diameter bound and lowers the total
   size of the members, so a family of least total size is closed under deleting elements. For such
   a family `A ∆ (B \ A) = A ∪ B` and `B \ A` is a member, so the diameter bound becomes the union
   bound `|A ∪ B| ≤ d`.
2. For the union bound, a UV-compression with `u = {i}`, `v = {j}`, `i < j`, keeps the size and
   the union bound and lowers `∑_{A} ∑_{x ∈ A} x`, so a family of least such weight is shifted.
3. Induction on `n`, splitting a shifted family on the last element `m`: the members without `m`
   satisfy the union bound `d` on `m` points; the members with `m`, with `m` removed, satisfy the
   union bound `d - 2`, because two of them with union of size `d - 1 < m` would leave a point
   `i < m` outside, and shifting `m` to `i` in one of them gives two members whose union has
   `d + 1` elements. Pascal's rule closes the recursion; `d = n - 1` is the complement argument.

The route (compression to a down-set, then the union form) follows the standard reduction of the
diameter theorem to Kleitman's union theorem; the shifting step in 3 was written for this file.
-/

set_option linter.unusedSectionVars false

namespace GraphClassics.KleitmanDiameter

open Finset UV
open scoped FinsetFamily

/-- The bound: `∑_{i ≤ d/2} C(n, i)` for even `d`, `2 ∑_{i ≤ d/2} C(n - 1, i)` for odd `d`. -/
def bound (n d : ℕ) : ℕ :=
  if d % 2 = 0 then ∑ i ∈ range (d / 2 + 1), n.choose i
  else 2 * ∑ i ∈ range (d / 2 + 1), (n - 1).choose i

theorem bound_even (n t : ℕ) : bound n (2 * t) = ∑ i ∈ range (t + 1), n.choose i := by
  unfold bound
  rw [ite_eq_left (by omega), show 2 * t / 2 = t by omega]

theorem bound_odd (n t : ℕ) :
    bound n (2 * t + 1) = 2 * ∑ i ∈ range (t + 1), (n - 1).choose i := by
  unfold bound
  rw [ite_eq_right (by omega), show (2 * t + 1) / 2 = t by omega]

/-- Pascal's rule summed. -/
theorem pascal_sum (m t : ℕ) :
    ∑ i ∈ range (t + 1), m.choose i + ∑ i ∈ range t, m.choose i =
      ∑ i ∈ range (t + 1), (m + 1).choose i := by
  induction t with
  | zero => simp
  | succ t ih =>
    have h1 := sum_range_succ (fun i => m.choose i) (t + 1)
    have h2 := sum_range_succ (fun i => m.choose i) t
    have h3 := sum_range_succ (fun i => (m + 1).choose i) (t + 1)
    have h4 : (m + 1).choose (t + 1) = m.choose t + m.choose (t + 1) := Nat.choose_succ_succ m t
    omega

theorem bound_step (m d : ℕ) (hd : 2 ≤ d) (hdm : d < m) :
    bound m d + bound m (d - 2) = bound (m + 1) d := by
  obtain ⟨t, rfl | rfl⟩ : ∃ t, d = 2 * t ∨ d = 2 * t + 1 := ⟨d / 2, by omega⟩
  · obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
    rw [show 2 * (s + 1) - 2 = 2 * s by omega, bound_even, bound_even, bound_even]
    exact pascal_sum m (s + 1)
  · obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    rw [show 2 * (s + 1) + 1 - 2 = 2 * s + 1 by omega, bound_odd, bound_odd, bound_odd,
      show k + 1 + 1 - 1 = k + 1 by omega, show k + 1 - 1 = k by omega, ← mul_add]
    rw [pascal_sum k (s + 1)]

theorem bound_small (m d : ℕ) (hd : d < 2) (hdm : d < m) : bound m d = bound (m + 1) d := by
  rcases (by omega : d = 0 ∨ d = 1) with rfl | rfl
  · simp [bound]
  · simp [bound]

theorem bound_top (m : ℕ) : bound (m + 1) m = 2 ^ m := by
  obtain ⟨t, rfl | rfl⟩ : ∃ t, m = 2 * t ∨ m = 2 * t + 1 := ⟨m / 2, by omega⟩
  · rw [bound_even, Nat.sum_range_choose_halfway, pow_mul]
    norm_num
  · rw [bound_odd, show 2 * t + 1 + 1 - 1 = 2 * t + 1 by omega, Nat.sum_range_choose_halfway,
      pow_succ, pow_mul]
    norm_num
    ring

/-! ### Compressions and a weight -/

/-- The UV-compressed family's weight, split by members. -/
theorem sum_compression_eq (u v : Finset ℕ) (s : Finset (Finset ℕ)) (w : Finset ℕ → ℕ) :
    ∑ x ∈ 𝓒 u v s, w x = ∑ x ∈ s.filter (fun a => compress u v a ∈ s), w x +
      ∑ x ∈ s.filter (fun a => compress u v a ∉ s), w (compress u v x) := by
  have hdisj : Disjoint (s.filter (fun a => compress u v a ∈ s))
      ((s.image (compress u v)).filter (fun a => a ∉ s)) := by
    rw [Finset.disjoint_left]
    intro a ha hb
    exact (mem_filter.1 hb).2 (mem_filter.1 ha).1
  have himg : (s.image (compress u v)).filter (fun a => a ∉ s) =
      (s.filter (fun a => compress u v a ∉ s)).image (compress u v) := by
    ext x
    simp only [mem_filter, mem_image]
    constructor
    · rintro ⟨⟨a, ha, rfl⟩, hx⟩
      exact ⟨a, ⟨ha, hx⟩, rfl⟩
    · rintro ⟨a, ⟨ha, hx⟩, rfl⟩
      exact ⟨⟨a, ha, rfl⟩, hx⟩
  rw [compression, sum_union hdisj, himg, sum_image]
  intro a ha b hb hab
  exact compress_injOn ha hb hab

theorem sum_compression_lt (u v : Finset ℕ) (s : Finset (Finset ℕ)) (w : Finset ℕ → ℕ)
    (hw : ∀ a, w (compress u v a) ≤ w a) {a : Finset ℕ} (ha : a ∈ s)
    (hca : compress u v a ∉ s) (hlt : w (compress u v a) < w a) :
    ∑ x ∈ 𝓒 u v s, w x < ∑ x ∈ s, w x := by
  rw [sum_compression_eq, ← sum_filter_add_sum_filter_not s (fun a => compress u v a ∈ s) w]
  apply Nat.add_lt_add_left
  apply sum_lt_sum
  · intro x _
    exact hw x
  · exact ⟨a, mem_filter.2 ⟨ha, hca⟩, hlt⟩

/-- The down-compressed family's weight, split by members. -/
theorem sum_down_compression_eq (a : ℕ) (s : Finset (Finset ℕ)) (w : Finset ℕ → ℕ) :
    ∑ x ∈ 𝓓 a s, w x = ∑ x ∈ s.filter (fun t => t.erase a ∈ s), w x +
      ∑ x ∈ s.filter (fun t => t.erase a ∉ s), w (x.erase a) := by
  have himg : (s.image (fun t => t.erase a)).filter (fun t => t ∉ s) =
      (s.filter (fun t => t.erase a ∉ s)).image (fun t => t.erase a) := by
    ext x
    simp only [mem_filter, mem_image]
    constructor
    · rintro ⟨⟨b, hb, rfl⟩, hx⟩
      exact ⟨b, ⟨hb, hx⟩, rfl⟩
    · rintro ⟨b, ⟨hb, hx⟩, rfl⟩
      exact ⟨⟨b, hb, rfl⟩, hx⟩
  rw [Down.compression, sum_disjUnion, himg, sum_image]
  intro b hb c hc hbc
  have hb' := mem_filter.1 hb
  have hc' := mem_filter.1 hc
  have hab : a ∈ b := by
    by_contra h
    rw [erase_eq_of_notMem h] at hb'
    exact hb'.2 hb'.1
  have hac : a ∈ c := by
    by_contra h
    rw [erase_eq_of_notMem h] at hc'
    exact hc'.2 hc'.1
  exact erase_injOn' a hab hac hbc

theorem sum_down_compression_lt (a : ℕ) (s : Finset (Finset ℕ)) {b : Finset ℕ} (hb : b ∈ s)
    (hab : a ∈ b) (hba : b.erase a ∉ s) :
    ∑ x ∈ 𝓓 a s, x.card < ∑ x ∈ s, x.card := by
  rw [sum_down_compression_eq, ← sum_filter_add_sum_filter_not s (fun t => t.erase a ∈ s) card]
  apply Nat.add_lt_add_left
  apply sum_lt_sum
  · intro x _
    exact card_erase_le
  · refine ⟨b, mem_filter.2 ⟨hb, hba⟩, ?_⟩
    rw [card_erase_of_mem hab]
    have : 0 < b.card := card_pos.2 ⟨a, hab⟩
    omega

/-- Shifting `j` to `i` (`i < j`) in a set. -/
theorem compress_single (i j : ℕ) (A : Finset ℕ) :
    compress {i} {j} A = if i ∉ A ∧ j ∈ A then insert i (A.erase j) else A := by
  unfold compress
  by_cases h : i ∉ A ∧ j ∈ A
  · rw [ite_eq_left ⟨by simpa using h.1, by simpa using h.2⟩, ite_eq_left h]
    ext x
    simp only [sup_eq_union, mem_sdiff, mem_union, mem_singleton, mem_insert, mem_erase]
    constructor
    · rintro ⟨hx | rfl, hxj⟩
      · exact Or.inr ⟨hxj, hx⟩
      · exact Or.inl rfl
    · rintro (rfl | ⟨hxj, hx⟩)
      · exact ⟨Or.inr rfl, fun h' => h.1 (h' ▸ h.2)⟩
      · exact ⟨Or.inl hx, hxj⟩
  · rw [ite_eq_right, ite_eq_right h]
    rintro ⟨h1, h2⟩
    exact h ⟨by simpa using h1, by simpa using h2⟩

theorem weight_compress_le (i j : ℕ) (hij : i < j) (A : Finset ℕ) :
    ∑ x ∈ compress {i} {j} A, x ≤ ∑ x ∈ A, x := by
  rw [compress_single]
  split_ifs with h
  · have hi : i ∉ A.erase j := fun hx => h.1 (mem_of_mem_erase hx)
    rw [sum_insert hi, ← add_sum_erase A _ h.2]
    omega
  · exact le_rfl

theorem weight_compress_lt (i j : ℕ) (hij : i < j) (A : Finset ℕ)
    (hA : compress {i} {j} A ≠ A) :
    ∑ x ∈ compress {i} {j} A, x < ∑ x ∈ A, x := by
  rw [compress_single] at hA ⊢
  split_ifs at hA ⊢ with h
  · have hi : i ∉ A.erase j := fun hx => h.1 (mem_of_mem_erase hx)
    rw [sum_insert hi, ← add_sum_erase A _ h.2]
    omega
  · exact absurd rfl hA

/-! ### The union form -/

/-- All members lie in `{0, …, n-1}`. -/
def Within (n : ℕ) (F : Finset (Finset ℕ)) : Prop := ∀ A ∈ F, A ⊆ range n

/-- Any two members have union of size at most `d`. -/
def UnionLe (d : ℕ) (F : Finset (Finset ℕ)) : Prop := ∀ A ∈ F, ∀ B ∈ F, (A ∪ B).card ≤ d

/-- Shifted: shifting `j` to any `i < j` stays in the family. -/
def Shifted (n : ℕ) (F : Finset (Finset ℕ)) : Prop :=
  ∀ i j, i < j → j < n → ∀ B ∈ F, compress {i} {j} B ∈ F

/-- The map sending `j` to `i` when `i` is missing from `X`. -/
theorem union_compress_subset (i j : ℕ) (hij : i ≠ j) (A B : Finset ℕ) :
    compress {i} {j} A ∪ compress {i} {j} B ⊆
      (A ∪ B).image (fun x => if x = j ∧ i ∉ A ∪ B then i else x) := by
  intro x hx
  rw [mem_image]
  rw [compress_single, compress_single] at hx
  by_cases hiAB : i ∈ A ∪ B
  · -- the map is the identity on `A ∪ B`
    refine ⟨x, ?_, by simp [hiAB]⟩
    rw [mem_union] at hx ⊢
    rcases hx with hx | hx
    · split_ifs at hx with h
      · rcases mem_insert.1 hx with rfl | hx
        · exact mem_union.1 hiAB
        · exact Or.inl (mem_of_mem_erase hx)
      · exact Or.inl hx
    · split_ifs at hx with h
      · rcases mem_insert.1 hx with rfl | hx
        · exact mem_union.1 hiAB
        · exact Or.inr (mem_of_mem_erase hx)
      · exact Or.inr hx
  · rw [mem_union, not_or] at hiAB
    by_cases hxi : x = i
    · -- `i` came from shifting `j` in `A` or in `B`
      subst hxi
      have hj : j ∈ A ∪ B := by
        rcases mem_union.1 hx with hx | hx
        · split_ifs at hx with h
          · exact mem_union_left _ h.2
          · exact absurd hx hiAB.1
        · split_ifs at hx with h
          · exact mem_union_right _ h.2
          · exact absurd hx hiAB.2
      refine ⟨j, hj, ?_⟩
      simp [hiAB.1, hiAB.2]
    · refine ⟨x, ?_, ?_⟩
      · rcases mem_union.1 hx with hx | hx
        · split_ifs at hx with h
          · exact mem_union_left _ (mem_of_mem_erase ((mem_insert.1 hx).resolve_left hxi))
          · exact mem_union_left _ hx
        · split_ifs at hx with h
          · exact mem_union_right _ (mem_of_mem_erase ((mem_insert.1 hx).resolve_left hxi))
          · exact mem_union_right _ hx
      · have hxj : x ≠ j := by
          rintro rfl
          rcases mem_union.1 hx with hx | hx
          · split_ifs at hx with h
            · exact (mem_erase.1 ((mem_insert.1 hx).resolve_left hxi)).1 rfl
            · exact hiAB.1 (by_contra fun hi => h ⟨hi, hx⟩ |>.elim)
          · split_ifs at hx with h
            · exact (mem_erase.1 ((mem_insert.1 hx).resolve_left hxi)).1 rfl
            · exact hiAB.2 (by_contra fun hi => h ⟨hi, hx⟩ |>.elim)
        simp [hxj]

theorem card_union_compress_le (i j : ℕ) (hij : i ≠ j) (A B : Finset ℕ) :
    (compress {i} {j} A ∪ compress {i} {j} B).card ≤ (A ∪ B).card :=
  (card_le_card (union_compress_subset i j hij A B)).trans card_image_le

theorem union_compress_eq (i j : ℕ) (A B : Finset ℕ) (hA : i ∉ A ∧ j ∈ A) (hB : i ∉ B ∧ j ∈ B) :
    compress {i} {j} A ∪ B = A ∪ compress {i} {j} B := by
  rw [compress_single, compress_single, ite_eq_left hA, ite_eq_left hB]
  ext x
  simp only [mem_union, mem_insert, mem_erase]
  constructor
  · rintro ((rfl | ⟨_, hx⟩) | hx)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl hx
    · by_cases hxj : x = j
      · exact Or.inl (hxj ▸ hA.2)
      · exact Or.inr (Or.inr ⟨hxj, hx⟩)
  · rintro (hx | (rfl | ⟨_, hx⟩))
    · by_cases hxj : x = j
      · exact Or.inr (hxj ▸ hB.2)
      · exact Or.inl (Or.inr ⟨hxj, hx⟩)
    · exact Or.inl (Or.inl rfl)
    · exact Or.inr hx

theorem unionLe_compression (i j d : ℕ) (hij : i ≠ j) (F : Finset (Finset ℕ))
    (hF : UnionLe d F) : UnionLe d (𝓒 {i} {j} F) := by
  -- a new member is the shift of a member that moves
  have moved : ∀ X, X ∈ 𝓒 {i} {j} F → X ∉ F →
      ∃ A ∈ F, compress {i} {j} A = X ∧ i ∉ A ∧ j ∈ A := by
    intro X hX hXF
    obtain ⟨A, hA, rfl⟩ := ((mem_compression.1 hX).resolve_left fun h => hXF h.1).2
    refine ⟨A, hA, rfl, ?_⟩
    by_contra h
    rw [compress_single, ite_eq_right h] at hXF
    exact hXF hA
  -- an old member and a new one
  have mixed : ∀ X Y, X ∈ F → compress {i} {j} X ∈ F → Y ∈ 𝓒 {i} {j} F → Y ∉ F →
      (Y ∪ X).card ≤ d := by
    intro X Y hX hcX hY hYF
    obtain ⟨A, hA, rfl, hAm⟩ := moved Y hY hYF
    by_cases hXm : i ∉ X ∧ j ∈ X
    · rw [union_compress_eq i j A X hAm hXm]
      exact hF A hA _ hcX
    · have hcX' : compress {i} {j} X = X := by rw [compress_single, ite_eq_right hXm]
      calc (compress {i} {j} A ∪ X).card
          = (compress {i} {j} A ∪ compress {i} {j} X).card := by rw [hcX']
        _ ≤ (A ∪ X).card := card_union_compress_le i j hij A X
        _ ≤ d := hF A hA X hX
  intro X hX Y hY
  by_cases hXF : X ∈ F
  · by_cases hYF : Y ∈ F
    · exact hF X hXF Y hYF
    · have hcX := ((mem_compression.1 hX).resolve_right fun h => h.1 hXF).2
      rw [union_comm]
      exact mixed X Y hXF hcX hY hYF
  · by_cases hYF : Y ∈ F
    · have hcY := ((mem_compression.1 hY).resolve_right fun h => h.1 hYF).2
      exact mixed Y X hYF hcY hX hXF
    · obtain ⟨A, hA, rfl, -⟩ := moved X hX hXF
      obtain ⟨B, hB, rfl, -⟩ := moved Y hY hYF
      exact (card_union_compress_le i j hij A B).trans (hF A hA B hB)

theorem within_compression (n i j : ℕ) (hi : i < n) (F : Finset (Finset ℕ)) (hF : Within n F) :
    Within n (𝓒 {i} {j} F) := by
  intro X hX
  rcases mem_compression.1 hX with h | ⟨-, A, hA, rfl⟩
  · exact hF X h.1
  · rw [compress_single]
    split_ifs
    · intro x hx
      rcases mem_insert.1 hx with rfl | hx
      · exact mem_range.2 hi
      · exact hF A hA (mem_of_mem_erase hx)
    · exact hF A hA

theorem exists_shifted (n d : ℕ) (F : Finset (Finset ℕ)) (hF : Within n F) (hU : UnionLe d F) :
    ∃ G : Finset (Finset ℕ), G.card = F.card ∧ Within n G ∧ UnionLe d G ∧ Shifted n G := by
  suffices h : ∀ k, ∀ G : Finset (Finset ℕ), ∑ A ∈ G, ∑ x ∈ A, x = k → Within n G →
      UnionLe d G → ∃ H : Finset (Finset ℕ), H.card = G.card ∧ Within n H ∧ UnionLe d H ∧
        Shifted n H from h _ F rfl hF hU
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro G hk hG hGU
    by_cases hs : Shifted n G
    · exact ⟨G, rfl, hG, hGU, hs⟩
    · simp only [Shifted, not_forall] at hs
      obtain ⟨i, j, hij, hjn, B, hB, hcB⟩ := hs
      have hlt : ∑ A ∈ 𝓒 {i} {j} G, ∑ x ∈ A, x < k := by
        rw [← hk]
        refine sum_compression_lt {i} {j} G _ (weight_compress_le i j hij) hB hcB ?_
        exact weight_compress_lt i j hij B fun h => hcB (by rw [h]; exact hB)
      obtain ⟨H, h1, h2, h3, h4⟩ := ih _ hlt _ rfl (within_compression n i j (by omega) G hG)
        (unionLe_compression i j d hij.ne G hGU)
      exact ⟨H, h1.trans (card_compression _ _ _), h2, h3, h4⟩

/-- In a shifted family with union bound `d < m`, two members containing `m` have union of size at
most `d - 1`, so after removing `m` their union has size at most `d - 2`. -/
theorem card_union_erase_add_two_le (m d : ℕ) (hdm : d < m) (G : Finset (Finset ℕ))
    (hG : Within (m + 1) G) (hU : UnionLe d G) (hS : Shifted (m + 1) G)
    {A B : Finset ℕ} (hA : A ∈ G) (hB : B ∈ G) (hmA : m ∈ A) (hmB : m ∈ B) :
    (A.erase m ∪ B.erase m).card + 2 ≤ d := by
  set U := A.erase m ∪ B.erase m with hUdef
  have hUeq : U = (A ∪ B).erase m := by rw [hUdef, erase_union_distrib]
  have hmU : m ∈ A ∪ B := mem_union_left _ hmA
  have hcard : U.card + 1 = (A ∪ B).card := by
    rw [hUeq, card_erase_of_mem hmU]
    have : 0 < (A ∪ B).card := card_pos.2 ⟨m, hmU⟩
    omega
  have h1 := hU A hA B hB
  by_contra hcon
  have hUd : U.card + 1 = d := by omega
  have hUm : U ⊆ range m := by
    intro x hx
    rw [hUeq, mem_erase] at hx
    have := mem_range.1 (union_subset (hG A hA) (hG B hB) hx.2)
    exact mem_range.2 (by omega)
  obtain ⟨i, hi, hiU⟩ := exists_mem_notMem_of_card_lt_card
    (show U.card < (range m).card by rw [card_range]; omega)
  have him : i < m := mem_range.1 hi
  have hiB : i ∉ B := fun h => hiU (mem_union_right _ (mem_erase.2 ⟨him.ne, h⟩))
  have hiA : i ∉ A := fun h => hiU (mem_union_left _ (mem_erase.2 ⟨him.ne, h⟩))
  have hcB := hS i m him (by omega) B hB
  rw [compress_single, ite_eq_left ⟨hiB, hmB⟩] at hcB
  have hsub : insert m (insert i U) ⊆ A ∪ insert i (B.erase m) := by
    intro x hx
    rcases mem_insert.1 hx with rfl | hx
    · exact mem_union_left _ hmA
    rcases mem_insert.1 hx with rfl | hx
    · exact mem_union_right _ (mem_insert_self _ _)
    rcases mem_union.1 hx with hx | hx
    · exact mem_union_left _ (mem_of_mem_erase hx)
    · exact mem_union_right _ (mem_insert_of_mem hx)
  have hmi : m ∉ insert i U := by
    rw [mem_insert, not_or]
    exact ⟨him.ne', fun h => by rw [hUeq] at h; simp at h⟩
  have hc2 := card_le_card hsub
  rw [card_insert_of_notMem hmi, card_insert_of_notMem hiU] at hc2
  have := hU A hA _ hcB
  omega

/-- **Kleitman's union theorem**: if `|A ∪ B| ≤ d < n` for all members of a family of subsets of
`{0, …, n-1}`, the family has at most `bound n d` members. -/
theorem card_le_of_union_le : ∀ n d : ℕ, d < n → ∀ F : Finset (Finset ℕ), Within n F →
    UnionLe d F → F.card ≤ bound n d := by
  intro n
  induction n with
  | zero => intro d hd; omega
  | succ m ih =>
    intro d hd F hF hU
    rcases Nat.lt_succ_iff_lt_or_eq.1 hd with hdm | rfl
    · obtain ⟨G, hGc, hG, hGU, hGS⟩ := exists_shifted (m + 1) d F hF hU
      rw [← hGc]
      set F0 := G.filter (fun A => m ∉ A)
      set F1 := (G.filter (fun A => m ∈ A)).image (fun A => A.erase m)
      have hsplit : G.card = F0.card + F1.card := by
        rw [card_image_of_injOn, add_comm]
        · exact (card_filter_add_card_filter_not (fun A => m ∈ A)).symm
        · intro A hA B hB hAB
          exact erase_injOn' m (mem_filter.1 hA).2 (mem_filter.1 hB).2 hAB
      have hF0 : F0.card ≤ bound m d := by
        refine ih d hdm F0 ?_ ?_
        · intro A hA
          obtain ⟨hAG, hmA⟩ := mem_filter.1 hA
          intro x hx
          have hx' := mem_range.1 (hG A hAG hx)
          have hxm : x ≠ m := fun h => hmA (h ▸ hx)
          exact mem_range.2 (by omega)
        · intro A hA B hB
          exact hGU A (mem_filter.1 hA).1 B (mem_filter.1 hB).1
      have hF1 : ∀ A ∈ F1, ∀ B ∈ F1, (A ∪ B).card + 2 ≤ d := by
        intro A hA B hB
        obtain ⟨A', hA', rfl⟩ := mem_image.1 hA
        obtain ⟨B', hB', rfl⟩ := mem_image.1 hB
        exact card_union_erase_add_two_le m d hdm G hG hGU hGS (mem_filter.1 hA').1
          (mem_filter.1 hB').1 (mem_filter.1 hA').2 (mem_filter.1 hB').2
      rw [hsplit]
      by_cases hd2 : 2 ≤ d
      · have hF1' : F1.card ≤ bound m (d - 2) := by
          refine ih (d - 2) (by omega) F1 ?_ ?_
          · intro A hA
            obtain ⟨A', hA', rfl⟩ := mem_image.1 hA
            intro x hx
            have hx' := mem_erase.1 hx
            have := mem_range.1 (hG A' (mem_filter.1 hA').1 hx'.2)
            exact mem_range.2 (by omega)
          · intro A hA B hB
            have := hF1 A hA B hB
            omega
        rw [← bound_step m d hd2 hdm]
        omega
      · have hF1e : F1 = ∅ := by
          rw [eq_empty_iff_forall_notMem]
          intro A hA
          have := hF1 A hA A hA
          omega
        rw [hF1e, card_empty, add_zero, ← bound_small m d (by omega) hdm]
        exact hF0
    · -- `d = m`: a member and its complement cannot both occur
      rw [bound_top]
      set C := F.image (fun A => range (d + 1) \ A)
      have hdisj : Disjoint F C := by
        rw [Finset.disjoint_left]
        intro X hX hXC
        obtain ⟨A, hA, rfl⟩ := mem_image.1 hXC
        have h := hU A hA _ hX
        rw [union_sdiff_of_subset (hF A hA), card_range] at h
        omega
      have hC : C.card = F.card := by
        refine card_image_of_injOn ?_
        intro A hA B hB hAB
        have := congrArg (fun X => range (d + 1) \ X) hAB
        simp only at this
        rwa [Finset.sdiff_sdiff_eq_self (hF A hA), Finset.sdiff_sdiff_eq_self (hF B hB)] at this
      have hsub : F ∪ C ⊆ (range (d + 1)).powerset := by
        intro X hX
        rw [mem_powerset]
        rcases mem_union.1 hX with hX | hX
        · exact hF X hX
        · obtain ⟨A, -, rfl⟩ := mem_image.1 hX
          exact sdiff_subset
      have := card_le_card hsub
      rw [card_union_of_disjoint hdisj, hC, card_powerset, card_range, pow_succ] at this
      omega

/-! ### The diameter form -/

theorem symmDiff_erase_subset (a : ℕ) (X Y : Finset ℕ) :
    symmDiff (X.erase a) (Y.erase a) ⊆ symmDiff X Y := by
  intro x hx
  simp only [mem_symmDiff, mem_erase] at hx ⊢
  tauto

theorem symmDiff_erase_right (a : ℕ) (X Y : Finset ℕ) (haY : a ∈ Y) :
    symmDiff X (Y.erase a) ⊆ symmDiff X Y ∨ symmDiff X (Y.erase a) = symmDiff (X.erase a) Y := by
  by_cases haX : a ∈ X
  · right
    ext x
    simp only [mem_symmDiff, mem_erase]
    by_cases hxa : x = a
    · subst hxa; tauto
    · tauto
  · left
    intro x hx
    simp only [mem_symmDiff, mem_erase] at hx ⊢
    by_cases hxa : x = a
    · subst hxa; tauto
    · tauto

/-- Any two members have symmetric difference of size at most `d`. -/
def DiamLe (d : ℕ) (F : Finset (Finset ℕ)) : Prop :=
  ∀ A ∈ F, ∀ B ∈ F, (symmDiff A B).card ≤ d

theorem diamLe_compression (a d : ℕ) (F : Finset (Finset ℕ)) (hF : DiamLe d F) :
    DiamLe d (𝓓 a F) := by
  -- a new member is `B.erase a` for a member `B` containing `a`
  have moved : ∀ X, X ∈ 𝓓 a F → X ∉ F → ∃ B ∈ F, X = B.erase a ∧ a ∈ B := by
    intro X hX hXF
    have h := (Down.mem_compression.1 hX).resolve_left fun h => hXF h.1
    by_cases haX : a ∈ X
    · rw [insert_eq_of_mem haX] at h
      exact absurd h.2 h.1
    · exact ⟨insert a X, h.2, (erase_insert haX).symm, mem_insert_self _ _⟩
  have mixed : ∀ X Y, X ∈ F → X.erase a ∈ F → Y ∈ 𝓓 a F → Y ∉ F →
      (symmDiff X Y).card ≤ d := by
    intro X Y hX hX' hY hYF
    obtain ⟨B, hB, rfl, haB⟩ := moved Y hY hYF
    rcases symmDiff_erase_right a X B haB with h | h
    · exact (card_le_card h).trans (hF X hX B hB)
    · rw [h]
      exact hF _ hX' B hB
  intro X hX Y hY
  by_cases hXF : X ∈ F
  · by_cases hYF : Y ∈ F
    · exact hF X hXF Y hYF
    · exact mixed X Y hXF ((Down.mem_compression.1 hX).resolve_right fun h => h.1 hXF).2 hY hYF
  · by_cases hYF : Y ∈ F
    · rw [symmDiff_comm]
      exact mixed Y X hYF ((Down.mem_compression.1 hY).resolve_right fun h => h.1 hYF).2 hX hXF
    · obtain ⟨A, hA, rfl, -⟩ := moved X hX hXF
      obtain ⟨B, hB, rfl, -⟩ := moved Y hY hYF
      exact (card_le_card (symmDiff_erase_subset a A B)).trans (hF A hA B hB)

theorem within_down_compression (n a : ℕ) (F : Finset (Finset ℕ)) (hF : Within n F) :
    Within n (𝓓 a F) := by
  intro X hX
  rcases Down.mem_compression.1 hX with h | h
  · exact hF X h.1
  · exact (subset_insert a X).trans (hF _ h.2)

theorem exists_down_closed (n d : ℕ) (F : Finset (Finset ℕ)) (hF : Within n F)
    (hD : DiamLe d F) :
    ∃ G : Finset (Finset ℕ), G.card = F.card ∧ Within n G ∧ DiamLe d G ∧
      ∀ a, ∀ B ∈ G, B.erase a ∈ G := by
  suffices h : ∀ k, ∀ G : Finset (Finset ℕ), ∑ A ∈ G, A.card = k → Within n G →
      DiamLe d G → ∃ H : Finset (Finset ℕ), H.card = G.card ∧ Within n H ∧ DiamLe d H ∧
        ∀ a, ∀ B ∈ H, B.erase a ∈ H from h _ F rfl hF hD
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro G hk hG hGD
    by_cases hs : ∀ a, ∀ B ∈ G, B.erase a ∈ G
    · exact ⟨G, rfl, hG, hGD, hs⟩
    · simp only [not_forall] at hs
      obtain ⟨a, B, hB, hBa⟩ := hs
      have haB : a ∈ B := by
        by_contra h
        rw [erase_eq_of_notMem h] at hBa
        exact hBa hB
      have hlt : ∑ A ∈ 𝓓 a G, A.card < k := hk ▸ sum_down_compression_lt a G hB haB hBa
      obtain ⟨H, h1, h2, h3, h4⟩ := ih _ hlt _ rfl (within_down_compression n a G hG)
        (diamLe_compression a d G hGD)
      exact ⟨H, h1.trans (Down.card_compression _ _), h2, h3, h4⟩

theorem sdiff_mem_of_erase_closed (G : Finset (Finset ℕ)) (hG : ∀ a, ∀ B ∈ G, B.erase a ∈ G)
    {B : Finset ℕ} (hB : B ∈ G) (S : Finset ℕ) : B \ S ∈ G := by
  induction S using Finset.induction_on with
  | empty => simpa using hB
  | insert x S _ ih =>
    rw [sdiff_insert]
    exact hG x _ ih

/-- The diameter theorem for families of subsets of `{0, …, n-1}`. -/
theorem card_le_of_diam_le (n d : ℕ) (hd : d < n) (F : Finset (Finset ℕ)) (hF : Within n F)
    (hD : DiamLe d F) : F.card ≤ bound n d := by
  obtain ⟨G, hGc, hG, hGD, hGc'⟩ := exists_down_closed n d F hF hD
  rw [← hGc]
  refine card_le_of_union_le n d hd G hG ?_
  intro A hA B hB
  have h := hGD A hA _ (sdiff_mem_of_erase_closed G hGc' hB A)
  have he : symmDiff A (B \ A) = A ∪ B := by
    ext x
    simp only [mem_symmDiff, mem_sdiff, mem_union]
    tauto
  rwa [he] at h

/-! ### Families of subsets of `Fin n` and the Hamming cube -/

theorem card_le_of_symmDiff_le (n d : ℕ) (hd : d < n) (F : Finset (Finset (Fin n)))
    (hF : ∀ A ∈ F, ∀ B ∈ F, (symmDiff A B).card ≤ d) : F.card ≤ bound n d := by
  let e : Finset (Fin n) ↪ Finset ℕ := ⟨fun A => A.map Fin.valEmbedding, map_injective _⟩
  rw [← card_map e]
  refine card_le_of_diam_le n d hd _ ?_ ?_
  · intro X hX x hx
    obtain ⟨A, -, rfl⟩ := mem_map.1 hX
    obtain ⟨y, -, rfl⟩ := mem_map.1 hx
    exact mem_range.2 y.isLt
  · intro X hX Y hY
    obtain ⟨A, hA, rfl⟩ := mem_map.1 hX
    obtain ⟨B, hB, rfl⟩ := mem_map.1 hY
    have : symmDiff (A.map Fin.valEmbedding) (B.map Fin.valEmbedding) =
        (symmDiff A B).map Fin.valEmbedding := by
      simp only [symmDiff_def, sup_eq_union, map_union, map_sdiff]
    show (symmDiff (A.map Fin.valEmbedding) (B.map Fin.valEmbedding)).card ≤ d
    rw [this, card_map]
    exact hF A hA B hB

/-- **Kleitman's diameter theorem, even diameter.** A family of subsets of an `n`-set any two of
whose members differ in at most `2t < n` elements has at most `∑_{i ≤ t} C(n, i)` members. -/
theorem card_le_of_symmDiff_le_even {n t : ℕ} (h : 2 * t < n) (F : Finset (Finset (Fin n)))
    (hF : ∀ A ∈ F, ∀ B ∈ F, (symmDiff A B).card ≤ 2 * t) :
    F.card ≤ ∑ i ∈ range (t + 1), n.choose i :=
  bound_even n t ▸ card_le_of_symmDiff_le n (2 * t) h F hF

/-- **Kleitman's diameter theorem, odd diameter.** A family of subsets of an `n`-set any two of
whose members differ in at most `2t + 1 < n` elements has at most `2 ∑_{i ≤ t} C(n - 1, i)`
members. -/
theorem card_le_of_symmDiff_le_odd {n t : ℕ} (h : 2 * t + 1 < n) (F : Finset (Finset (Fin n)))
    (hF : ∀ A ∈ F, ∀ B ∈ F, (symmDiff A B).card ≤ 2 * t + 1) :
    F.card ≤ 2 * ∑ i ∈ range (t + 1), (n - 1).choose i :=
  bound_odd n t ▸ card_le_of_symmDiff_le n (2 * t + 1) h F hF

theorem card_le_of_hammingDist_le (n d : ℕ) (hd : d < n) (F : Finset (Fin n → Bool))
    (hF : ∀ x ∈ F, ∀ y ∈ F, hammingDist x y ≤ d) : F.card ≤ bound n d := by
  let e : (Fin n → Bool) ↪ Finset (Fin n) :=
    ⟨fun x => univ.filter (fun i => x i = true), by
      intro x y hxy
      funext i
      have := congrArg (fun S => i ∈ S) hxy
      simp only [mem_filter, mem_univ, true_and] at this
      cases hx : x i <;> cases hy : y i <;> simp_all⟩
  rw [← card_map e]
  refine card_le_of_symmDiff_le n d hd _ ?_
  intro X hX Y hY
  obtain ⟨x, hx, rfl⟩ := mem_map.1 hX
  obtain ⟨y, hy, rfl⟩ := mem_map.1 hY
  have : symmDiff (univ.filter (fun i => x i = true)) (univ.filter (fun i => y i = true)) =
      univ.filter (fun i => x i ≠ y i) := by
    ext i
    simp only [mem_symmDiff, mem_filter, mem_univ, true_and]
    cases x i <;> cases y i <;> simp
  show (symmDiff (univ.filter (fun i => x i = true)) (univ.filter (fun i => y i = true))).card ≤ d
  rw [this]
  exact hF x hx y hy

/-- **Kleitman's diameter theorem in the Hamming cube, even diameter.** -/
theorem card_le_of_hammingDist_le_even {n t : ℕ} (h : 2 * t < n) (F : Finset (Fin n → Bool))
    (hF : ∀ x ∈ F, ∀ y ∈ F, hammingDist x y ≤ 2 * t) :
    F.card ≤ ∑ i ∈ range (t + 1), n.choose i :=
  bound_even n t ▸ card_le_of_hammingDist_le n (2 * t) h F hF

/-- **Kleitman's diameter theorem in the Hamming cube, odd diameter.** -/
theorem card_le_of_hammingDist_le_odd {n t : ℕ} (h : 2 * t + 1 < n) (F : Finset (Fin n → Bool))
    (hF : ∀ x ∈ F, ∀ y ∈ F, hammingDist x y ≤ 2 * t + 1) :
    F.card ≤ 2 * ∑ i ∈ range (t + 1), (n - 1).choose i :=
  bound_odd n t ▸ card_le_of_hammingDist_le n (2 * t + 1) h F hF

/-! ### Sharpness and a control -/

/-- The sets of size at most `t` have pairwise symmetric difference at most `2t`. -/
theorem ball_symmDiff_le (n t : ℕ) :
    ∀ A ∈ (univ : Finset (Finset (Fin n))).filter (fun A => A.card ≤ t),
      ∀ B ∈ (univ : Finset (Finset (Fin n))).filter (fun A => A.card ≤ t),
        (symmDiff A B).card ≤ 2 * t := by
  intro A hA B hB
  have hA' := (mem_filter.1 hA).2
  have hB' := (mem_filter.1 hB).2
  calc (symmDiff A B).card ≤ (A ∪ B).card := card_le_card (symmDiff_le_sup (a := A) (b := B))
    _ ≤ A.card + B.card := card_union_le A B
    _ ≤ 2 * t := by omega

/-- ... and there are `∑_{i ≤ t} C(n, i)` of them, so the even bound is attained. -/
theorem ball_card (n t : ℕ) :
    ((univ : Finset (Finset (Fin n))).filter (fun A => A.card ≤ t)).card =
      ∑ i ∈ range (t + 1), n.choose i := by
  have : (univ : Finset (Finset (Fin n))).filter (fun A => A.card ≤ t) =
      (range (t + 1)).biUnion (fun i => powersetCard i (univ : Finset (Fin n))) := by
    ext A
    simp [mem_powersetCard]
  rw [this, card_biUnion]
  · simp [card_powersetCard]
  · intro i _ j _ hij
    exact pairwise_disjoint_powersetCard _ hij

/-- Control: `d < n` cannot be dropped. For `n = d = 2` all four subsets of a 2-set have pairwise
symmetric difference at most 2, but the formula gives `C(2,0) + C(2,1) = 3`. -/
theorem control :
    (∀ A ∈ (univ : Finset (Finset (Fin 2))), ∀ B ∈ (univ : Finset (Finset (Fin 2))),
      (symmDiff A B).card ≤ 2 * 1) ∧
    ¬ ((univ : Finset (Finset (Fin 2))).card ≤ ∑ i ∈ range (1 + 1), (2 : ℕ).choose i) := by
  decide

end GraphClassics.KleitmanDiameter
