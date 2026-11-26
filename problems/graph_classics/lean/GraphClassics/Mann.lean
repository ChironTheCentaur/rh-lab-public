import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Data.Set.Card
import Mathlib.Order.Interval.Finset.Nat

/-!
# Mann's theorem

If `0 ∈ A ∩ B` and for every `n ≥ 1` the sets `A` and `B` contain at least `α n` and `β n` of the
numbers `1, …, n`, then `A + B` contains at least `min 1 (α + β) · n` of them (Mann 1942):
`GraphClassics.Mann.mann`. With `α` and `β` the Schnirelmann densities this is
`σ(A + B) ≥ min(1, σ A + σ B)`; Mathlib's `Combinatorics/Schnirelmann.lean` lists under TODO
"Prove Schnirelmann's theorem and Mann's theorem on the subadditivity of this density". It
strengthens `GraphClassics.Schnirelmann.schnirelmann`. The bounds are stated over any linearly
ordered field, since Mathlib's real numbers are not built here; this is not a statement about
Mathlib's `schnirelmannDensity`.

* `GraphClassics.Mann.mann_finite`: the finite form for finsets, with the hypothesis
  `|A ∩ [1, x]| + |B ∩ [1, x]| ≥ γ x` only for `1 ≤ x ≤ n` and the conclusion at `n`.
* `GraphClassics.Mann.mann`: the form above, for sets `A`, `B ⊆ ℕ` containing `0`.

## Proof

Dyson's transform, as written out in M. B. Nathanson, "Additive number theory and the Dyson
transform", arXiv:2407.12253 (read 2026-10-14; the argument here was re-derived in Lean, not
checked against that text line by line). Induct on `|B ∩ [1, n]|`. If it is `0`, `A + B ⊇ A`.
Otherwise let `a₀` be the least `a ∈ A ∪ {0}` (or `n + 1`) for which some `c ∈ B ∩ [1, n]` has
`c + a ≤ n → c + a ∉ A`, and move every such `c` from `B` to `A` as `c + a₀`. The sumset does not
grow, `B` shrinks, and minimality of `a₀` shows the new pair still satisfies the hypothesis with
`min 1 γ` in place of `γ`.
-/

set_option linter.unusedSectionVars false

namespace GraphClassics.Mann

open Finset

/-- `cnt S x = |S ∩ [1, x]|`. -/
def cnt (S : Finset ℕ) (x : ℕ) : ℕ := #(S.filter fun a => 1 ≤ a ∧ a ≤ x)

/-- The sumset `(A ∪ {0}) + (B ∪ {0})`. -/
def sumset (A B : Finset ℕ) : Finset ℕ := ((insert 0 A) ×ˢ (insert 0 B)).image fun p => p.1 + p.2

lemma mem_sumset {A B : Finset ℕ} {p : ℕ} :
    p ∈ sumset A B ↔ ∃ a ∈ insert 0 A, ∃ b ∈ insert 0 B, a + b = p := by
  simp only [sumset, mem_image, mem_product, Prod.exists]
  constructor
  · rintro ⟨a, b, ⟨ha, hb⟩, rfl⟩; exact ⟨a, ha, b, hb, rfl⟩
  · rintro ⟨a, ha, b, hb, rfl⟩; exact ⟨a, b, ⟨ha, hb⟩, rfl⟩

lemma cnt_zero (S : Finset ℕ) : cnt S 0 = 0 := by
  simp only [cnt, card_eq_zero, filter_eq_empty_iff]; intro x _; omega

lemma cnt_mono_set {S S' : Finset ℕ} (x : ℕ) (h : ∀ a, 1 ≤ a → a ≤ x → a ∈ S → a ∈ S') :
    cnt S x ≤ cnt S' x := by
  apply card_le_card
  intro a ha
  simp only [mem_filter] at ha ⊢
  exact ⟨h a ha.2.1 ha.2.2 ha.1, ha.2⟩

/-- Splitting the count at `y ≤ m`. -/
lemma cnt_split (S : Finset ℕ) {y m : ℕ} (hym : y ≤ m) :
    cnt S m = cnt S y + #(S.filter fun a => y < a ∧ a ≤ m) := by
  unfold cnt
  rw [← card_filter_add_card_filter_not (s := S.filter fun a => 1 ≤ a ∧ a ≤ m) (fun a => a ≤ y),
    filter_filter, filter_filter]
  congr 2
  · ext a; simp only [mem_filter]; constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by omega⟩
  · ext a; simp only [mem_filter]; constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by omega⟩

/-- `(a, c)` is a Dyson pair for `A`, `B` below `n`. -/
def Dy (A B : Finset ℕ) (n a c : ℕ) : Prop :=
  c ∈ B ∧ 1 ≤ c ∧ c ≤ n ∧ (a ∈ insert 0 A ∨ n < a) ∧ (c + a ≤ n → c + a ∉ A)

instance (A B : Finset ℕ) (n a : ℕ) : DecidablePred (Dy A B n a) := fun c => by
  unfold Dy; infer_instance

/-- The counting step from minimality: if no `a < a₀` is the first entry of a Dyson pair, then
for `b ∈ B` with `m - a₀ < b ≤ m ≤ n`, the shifts `a + b`, `a ∈ A ∪ {0}`, `a ≤ m - b`, all lie
in `A`. -/
lemma cnt_add_le {A B : Finset ℕ} {n a₀ : ℕ} (hmin : ∀ a < a₀, ∀ c, ¬ Dy A B n a c) {b m : ℕ}
    (hb : b ∈ B) (hb1 : 1 ≤ b) (hbm : b ≤ m) (hmn : m ≤ n) (hlt : m < b + a₀) :
    cnt A (m - b) + 1 + cnt A (b - 1) ≤ cnt A m := by
  rw [cnt_split A (show b - 1 ≤ m by omega)]
  have hD : #(insert 0 (A.filter fun a => 1 ≤ a ∧ a ≤ m - b)) = cnt A (m - b) + 1 := by
    rw [card_insert_of_notMem (by simp)]; rfl
  rw [← hD, add_comm (cnt A (b - 1))]
  apply Nat.add_le_add_right
  rw [← card_image_of_injective _ (add_left_injective b)]
  apply card_le_card
  intro x hx
  simp only [mem_image, mem_insert, mem_filter] at hx
  obtain ⟨a, ha, rfl⟩ := hx
  have ha' : a ∈ insert 0 A ∧ a ≤ m - b := by
    rcases ha with rfl | ⟨h1, -, h2⟩
    · exact ⟨mem_insert_self _ _, Nat.zero_le _⟩
    · exact ⟨mem_insert_of_mem h1, h2⟩
  have hnd := hmin a (by omega) b
  simp only [Dy, not_and, not_imp, not_not] at hnd
  have hin := (hnd hb hb1 (by omega) (Or.inl ha'.1)).2
  rw [add_comm] at hin
  simp only [mem_filter]
  exact ⟨hin, by omega, by omega⟩

section Field

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Below the least first entry `a₀`, `A` alone has density at least `min 1 γ`. -/
lemma le_cnt_of_lt {A B : Finset ℕ} {n a₀ : ℕ} {γ : K}
    (hγ : ∀ x, 1 ≤ x → x ≤ n → γ * x ≤ cnt A x + cnt B x)
    (hmin : ∀ a < a₀, ∀ c, ¬ Dy A B n a c) :
    ∀ x, x ≤ n → x < a₀ → min 1 γ * x ≤ cnt A x := by
  intro x
  induction x using Nat.strong_induction_on with
  | _ x ih =>
    intro hxn hxa
    rcases Nat.eq_zero_or_pos x with rfl | hx
    · simp [cnt_zero]
    by_cases hB : cnt B x = 0
    · have := hγ x hx hxn
      rw [hB, Nat.cast_zero, add_zero] at this
      have hx0 : (0 : K) ≤ x := Nat.cast_nonneg x
      nlinarith [min_le_right (1 : K) γ]
    · obtain ⟨c, hc⟩ := card_pos.mp (Nat.pos_of_ne_zero hB)
      simp only [mem_filter] at hc
      obtain ⟨hcB, hc1, hcx⟩ := hc
      have hle := cnt_add_le hmin hcB hc1 hcx hxn (by omega)
      have h1 := ih (x - c) (by omega) (by omega) (by omega)
      have h2 := ih (c - 1) (by omega) (by omega) (by omega)
      have hle' : ((cnt A (x - c) : ℕ) : K) + 1 + (cnt A (c - 1) : K) ≤ cnt A x := by
        exact_mod_cast hle
      rw [Nat.cast_sub hcx] at h1
      rw [Nat.cast_sub hc1, Nat.cast_one] at h2
      have hδ : min 1 γ ≤ 1 := min_le_left _ _
      nlinarith

/-- The Dyson transform with shift `a₀`: `T` is the set of second entries of Dyson pairs with
first entry `a₀`; `A` gains `T + a₀` and `B` loses `T`. -/
def T (A B : Finset ℕ) (n a₀ : ℕ) : Finset ℕ := B.filter (Dy A B n a₀)

/-- `A` after the transform. -/
def A' (A B : Finset ℕ) (n a₀ : ℕ) : Finset ℕ := A ∪ (T A B n a₀).image (· + a₀)

/-- `B` after the transform. -/
def B' (A B : Finset ℕ) (n a₀ : ℕ) : Finset ℕ := B \ T A B n a₀

/-- The transform loses at most the elements of `T` in `(m - a₀, m]`. -/
lemma cnt_le_transform (A B : Finset ℕ) {n a₀ m : ℕ} (hmn : m ≤ n) :
    cnt A m + cnt B m ≤ cnt (A' A B n a₀) m + cnt (B' A B n a₀) m +
      #((T A B n a₀).filter fun c => 1 ≤ c ∧ c ≤ m ∧ m < c + a₀) := by
  set Tm := (T A B n a₀).filter fun c => 1 ≤ c ∧ c ≤ m
  set Tlo := (T A B n a₀).filter fun c => 1 ≤ c ∧ c ≤ m ∧ c + a₀ ≤ m
  set Thi := (T A B n a₀).filter fun c => 1 ≤ c ∧ c ≤ m ∧ m < c + a₀
  have hTsub : T A B n a₀ ⊆ B := filter_subset _ _
  have hB : cnt B m = cnt (B' A B n a₀) m + #Tm := by
    unfold cnt B'
    rw [← card_union_of_disjoint]
    · congr 1
      ext c
      simp only [Tm, mem_filter, mem_union, mem_sdiff]
      constructor
      · rintro ⟨hc, h⟩
        by_cases hT : c ∈ T A B n a₀
        · exact Or.inr ⟨hT, h⟩
        · exact Or.inl ⟨⟨hc, hT⟩, h⟩
      · rintro (⟨⟨hc, -⟩, h⟩ | ⟨hT, h⟩)
        · exact ⟨hc, h⟩
        · exact ⟨hTsub hT, h⟩
    · rw [disjoint_left]
      intro c h1 h2
      simp only [Tm, mem_filter, mem_sdiff] at h1 h2
      exact h1.1.2 h2.1
  have hTm : #Tm = #Tlo + #Thi := by
    rw [← card_union_of_disjoint]
    · congr 1
      ext c
      simp only [Tm, Tlo, Thi, mem_filter, mem_union]
      constructor
      · rintro ⟨hc, h1, h2⟩
        by_cases h : c + a₀ ≤ m
        · exact Or.inl ⟨hc, h1, h2, h⟩
        · exact Or.inr ⟨hc, h1, h2, by omega⟩
      · rintro (⟨hc, h1, h2, -⟩ | ⟨hc, h1, h2, -⟩) <;> exact ⟨hc, h1, h2⟩
    · rw [disjoint_left]
      intro c h1 h2
      simp only [Tlo, Thi, mem_filter] at h1 h2
      omega
  have hA : cnt A m + #Tlo ≤ cnt (A' A B n a₀) m := by
    unfold cnt
    rw [← card_image_of_injective Tlo (add_left_injective a₀), ← card_union_of_disjoint]
    · apply card_le_card
      intro x hx
      simp only [A', mem_union, mem_filter, mem_image] at hx ⊢
      rcases hx with ⟨hxA, h⟩ | ⟨c, hc, rfl⟩
      · exact ⟨Or.inl hxA, h⟩
      · simp only [Tlo, mem_filter] at hc
        exact ⟨Or.inr ⟨c, hc.1, rfl⟩, by omega, by omega⟩
    · rw [disjoint_left]
      intro x h1 h2
      simp only [mem_filter, mem_image] at h1 h2
      obtain ⟨c, hc, rfl⟩ := h2
      simp only [Tlo, T, mem_filter] at hc
      exact hc.1.2.2.2.2.2 (by omega) h1.1
  omega

/-- **Dyson's transform keeps the hypothesis** (with `γ` replaced by `min 1 γ`), when `a₀` is the
least first entry of a Dyson pair. -/
lemma hyp_transform {A B : Finset ℕ} {n a₀ : ℕ} {γ : K}
    (hγ : ∀ x, 1 ≤ x → x ≤ n → γ * x ≤ cnt A x + cnt B x)
    (hmin : ∀ a < a₀, ∀ c, ¬ Dy A B n a c) :
    ∀ m, 1 ≤ m → m ≤ n → min 1 γ * m ≤ cnt (A' A B n a₀) m + cnt (B' A B n a₀) m := by
  intro m hm1 hmn
  have hδ1 : min 1 γ ≤ 1 := min_le_left _ _
  have hδγ : min 1 γ ≤ γ := min_le_right _ _
  have hG := cnt_le_transform A B (a₀ := a₀) hmn
  set H := (T A B n a₀).filter fun c => 1 ≤ c ∧ c ≤ m ∧ m < c + a₀
  have hm0 : (0 : K) ≤ m := Nat.cast_nonneg m
  rcases H.eq_empty_or_nonempty with hH | hH
  · rw [hH, card_empty, add_zero] at hG
    have hG' : ((cnt A m + cnt B m : ℕ) : K) ≤ (cnt (A' A B n a₀) m + cnt (B' A B n a₀) m : ℕ) := by
      exact_mod_cast hG
    push_cast at hG'
    nlinarith [hγ m hm1 hmn]
  · set Bh := B.filter fun y => 1 ≤ y ∧ y ≤ m ∧ m < y + a₀
    have hHB : H ⊆ Bh := by
      intro c hc
      simp only [H, T, mem_filter] at hc
      simp only [Bh, mem_filter]
      exact ⟨hc.1.1, hc.2⟩
    have hBh : Bh.Nonempty := hH.mono hHB
    set b := Bh.min' hBh
    have hb : b ∈ Bh := min'_mem _ _
    simp only [Bh, mem_filter] at hb
    obtain ⟨hbB, hb1, hbm, hba⟩ := hb
    have hsplit : cnt B m = cnt B (b - 1) + #Bh := by
      rw [cnt_split B (show b - 1 ≤ m by omega)]
      congr 2
      ext y
      simp only [Bh, mem_filter]
      constructor
      · rintro ⟨hy, h1, h2⟩
        have : b ≤ y := by omega
        exact ⟨hy, by omega, h2, by omega⟩
      · rintro ⟨hy, h1, h2, h3⟩
        have : b ≤ y := min'_le _ _ (by simp only [Bh, mem_filter]; exact ⟨hy, h1, h2, h3⟩)
        exact ⟨hy, by omega, h2⟩
    have hcard : #H ≤ #Bh := card_le_card hHB
    have h6 := cnt_add_le hmin hbB hb1 hbm hmn hba
    have hnat : cnt A (m - b) + 1 + (cnt A (b - 1) + cnt B (b - 1)) ≤
        cnt (A' A B n a₀) m + cnt (B' A B n a₀) m := by omega
    have hK : ((cnt A (m - b) : ℕ) : K) + 1 + ((cnt A (b - 1) : K) + (cnt B (b - 1) : K)) ≤
        (cnt (A' A B n a₀) m : K) + (cnt (B' A B n a₀) m : K) := by exact_mod_cast hnat
    have hlow := le_cnt_of_lt hγ hmin (m - b) (by omega) (by omega)
    rw [Nat.cast_sub hbm] at hlow
    have hprev : γ * ((b : K) - 1) ≤ (cnt A (b - 1) : K) + (cnt B (b - 1) : K) := by
      rcases Nat.lt_or_ge b 2 with h | h
      · have : b = 1 := by omega
        rw [this]
        simp [cnt_zero]
      · have := hγ (b - 1) (by omega) (by omega)
        rwa [Nat.cast_sub hb1, Nat.cast_one] at this
    have hb1' : (1 : K) ≤ b := by exact_mod_cast hb1
    nlinarith [mul_nonneg (sub_nonneg.mpr hδγ) (sub_nonneg.mpr hb1')]

/-- The transform does not enlarge the sumset below `n` (Dyson). -/
lemma mem_sumset_of_transform {A B : Finset ℕ} {n a₀ : ℕ} {p : ℕ}
    (hp1 : 1 ≤ p) (hpn : p ≤ n) (hp : p ∈ sumset (A' A B n a₀) (B' A B n a₀)) :
    p ∈ sumset A B := by
  rw [mem_sumset] at hp ⊢
  obtain ⟨x, hx, y, hy, rfl⟩ := hp
  have hyB : y ∈ insert 0 B := by
    simp only [B', mem_insert, mem_sdiff] at hy ⊢
    tauto
  simp only [A', mem_insert, mem_union, mem_image] at hx
  rcases hx with rfl | hxA | ⟨c, hc, rfl⟩
  · exact ⟨0, mem_insert_self _ _, y, hyB, rfl⟩
  · exact ⟨x, mem_insert_of_mem hxA, y, hyB, rfl⟩
  · simp only [T, mem_filter] at hc
    obtain ⟨hcB, hcD⟩ := hc
    have ha₀ : a₀ ∈ insert 0 A := by
      rcases hcD.2.2.2.1 with h | h
      · exact h
      · omega
    simp only [B', mem_insert, mem_sdiff] at hy
    rcases hy with rfl | ⟨hyB', hyT⟩
    · exact ⟨a₀, ha₀, c, mem_insert_of_mem hcB, by omega⟩
    · rcases Nat.eq_zero_or_pos y with rfl | hy0
      · exact ⟨a₀, ha₀, c, mem_insert_of_mem hcB, by omega⟩
      · have hnd : ¬ Dy A B n a₀ y := fun h => hyT (by simp only [T, mem_filter]; exact ⟨hyB', h⟩)
        simp only [Dy, not_and, not_imp, not_not] at hnd
        have := (hnd hyB' hy0 (by omega) (Or.inl ha₀)).2
        exact ⟨y + a₀, mem_insert_of_mem this, c, mem_insert_of_mem hcB, by omega⟩

/-- **Mann's theorem, finite form** (Mann 1942; Dyson's proof). If `|A ∩ [1, x]| + |B ∩ [1, x]| ≥
γ x` for `1 ≤ x ≤ n`, then `(A ∪ {0}) + (B ∪ {0})` contains at least `min 1 γ · n` of
`1, …, n`. -/
theorem mann_finite (n : ℕ) : ∀ (A B : Finset ℕ) (γ : K),
    (∀ x, 1 ≤ x → x ≤ n → γ * x ≤ cnt A x + cnt B x) → min 1 γ * n ≤ cnt (sumset A B) n := by
  suffices h : ∀ k (A B : Finset ℕ) (γ : K), cnt B n = k →
      (∀ x, 1 ≤ x → x ≤ n → γ * x ≤ cnt A x + cnt B x) → min 1 γ * n ≤ cnt (sumset A B) n from
    fun A B γ hγ => h _ A B γ rfl hγ
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro A B γ hk hγ
  have hδ1 : min 1 γ ≤ 1 := min_le_left _ _
  have hδγ : min 1 γ ≤ γ := min_le_right _ _
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · have hAC : cnt A n ≤ cnt (sumset A B) n :=
      cnt_mono_set n fun a _ _ ha => mem_sumset.mpr ⟨a, mem_insert_of_mem ha, 0, mem_insert_self _ _, rfl⟩
    have := hγ n hn le_rfl
    rw [hk, Nat.cast_zero, add_zero] at this
    have hAC' : (cnt A n : K) ≤ cnt (sumset A B) n := by exact_mod_cast hAC
    have hn0 : (0 : K) ≤ n := Nat.cast_nonneg n
    nlinarith
  · classical
    obtain ⟨c₀, hc₀⟩ := card_pos.mp (hk ▸ hk0 : 0 < cnt B n)
    simp only [mem_filter] at hc₀
    have hex : ∃ a c, Dy A B n a c :=
      ⟨n + 1, c₀, hc₀.1, hc₀.2.1, hc₀.2.2, Or.inr (by omega), fun h => by omega⟩
    set a₀ := Nat.find hex
    obtain ⟨c₁, hc₁⟩ := Nat.find_spec hex
    have hmin : ∀ a < a₀, ∀ c, ¬ Dy A B n a c := fun a ha c hc => Nat.find_min hex ha ⟨c, hc⟩
    have hlt : cnt (B' A B n a₀) n < k := by
      rw [← hk]
      apply card_lt_card
      refine ⟨?_, fun h => ?_⟩
      · intro x hx
        simp only [B', mem_filter, mem_sdiff] at hx ⊢
        exact ⟨hx.1.1, hx.2⟩
      · have : c₁ ∈ (B' A B n a₀).filter fun a => 1 ≤ a ∧ a ≤ n :=
          h (by simp only [mem_filter]; exact ⟨hc₁.1, hc₁.2.1, hc₁.2.2.1⟩)
        simp only [B', T, mem_filter, mem_sdiff] at this
        exact this.1.2 ⟨hc₁.1, hc₁⟩
    have ih' := ih _ hlt (A' A B n a₀) (B' A B n a₀) (min 1 γ) rfl (hyp_transform hγ hmin)
    rw [min_eq_right hδ1] at ih'
    have hmono : cnt (sumset (A' A B n a₀) (B' A B n a₀)) n ≤ cnt (sumset A B) n :=
      cnt_mono_set n fun p hp1 hpn hp => mem_sumset_of_transform hp1 hpn hp
    have hmono' : (cnt (sumset (A' A B n a₀) (B' A B n a₀)) n : K) ≤ cnt (sumset A B) n := by
      exact_mod_cast hmono
    linarith

open Pointwise in
/-- **Mann's theorem** (1942), the `α + β` theorem for Schnirelmann density, in counting form. If
`0 ∈ A ∩ B`, `|A ∩ [1, n]| ≥ α n` and `|B ∩ [1, n]| ≥ β n` for every `n ≥ 1`, then
`|(A + B) ∩ [1, n]| ≥ min 1 (α + β) · n` for every `n`; that is,
`σ(A + B) ≥ min(1, σ A + σ B)`. -/
theorem mann {A B : Set ℕ} (h0A : 0 ∈ A) (h0B : 0 ∈ B) {α β : K}
    (hA : ∀ n, 1 ≤ n → α * n ≤ (A ∩ Set.Icc 1 n).ncard)
    (hB : ∀ n, 1 ≤ n → β * n ≤ (B ∩ Set.Icc 1 n).ncard) (n : ℕ) :
    min 1 (α + β) * n ≤ ((A + B) ∩ Set.Icc 1 n).ncard := by
  classical
  set Af := (Finset.Icc 1 n).filter (· ∈ A)
  set Bf := (Finset.Icc 1 n).filter (· ∈ B)
  have hcnt : ∀ (S : Set ℕ) x, x ≤ n →
      cnt ((Finset.Icc 1 n).filter (· ∈ S)) x = (S ∩ Set.Icc 1 x).ncard := by
    intro S x hx
    have : S ∩ Set.Icc 1 x = ↑((Finset.Icc 1 x).filter (· ∈ S)) := by
      ext y; simp only [Set.mem_inter_iff, Set.mem_Icc, coe_filter, Finset.mem_Icc,
        Set.mem_ofPred_eq]; tauto
    rw [this, Set.ncard_coe_finset]
    unfold cnt
    congr 1
    ext y
    simp only [mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨_, h⟩, h1, h2⟩; exact ⟨⟨h1, h2⟩, h⟩
    · rintro ⟨⟨h1, h2⟩, h⟩; exact ⟨⟨⟨h1, by omega⟩, h⟩, h1, h2⟩
  have hfin := mann_finite n Af Bf (α + β) fun x hx1 hxn => by
    rw [hcnt A x hxn, hcnt B x hxn, add_mul]
    exact add_le_add (hA x hx1) (hB x hx1)
  refine hfin.trans ?_
  have hsub : (↑((sumset Af Bf).filter fun a => 1 ≤ a ∧ a ≤ n) : Set ℕ) ⊆
      (A + B) ∩ Set.Icc 1 n := by
    intro p hp
    simp only [coe_filter, Set.mem_ofPred_eq] at hp
    obtain ⟨hp, hp1, hpn⟩ := hp
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_sumset.mp hp
    refine ⟨Set.mem_add.mpr ⟨a, ?_, b, ?_, rfl⟩, hp1, hpn⟩
    · rcases mem_insert.mp ha with rfl | ha
      · exact h0A
      · exact (mem_filter.mp ha).2
    · rcases mem_insert.mp hb with rfl | hb
      · exact h0B
      · exact (mem_filter.mp hb).2
  have := Set.ncard_le_ncard hsub ((Set.finite_Icc 1 n).inter_of_right _)
  rw [Set.ncard_coe_finset] at this
  exact_mod_cast this

end Field

end GraphClassics.Mann
