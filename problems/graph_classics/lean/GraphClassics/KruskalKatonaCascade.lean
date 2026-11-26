import Mathlib.Combinatorics.SetFamily.KruskalKatona

/-!
# The Kruskal–Katona theorem in cascade form

Every `m` has a `k`-cascade representation `m = C(a_k, k) + C(a_{k-1}, k-1) + ⋯ + C(a_t, t)`
with `a_k > a_{k-1} > ⋯ > a_t ≥ t ≥ 1`, and a family of `m` sets of size `k` has at least
`C(a_k, k-1) + C(a_{k-1}, k-2) + ⋯ + C(a_t, t-1)` sets in its shadow (Kruskal 1963,
Katona 1968). Mathlib proves Kruskal–Katona in colex form (`Finset.kruskal_katona`) and lists
the cascade form in the TODO of `Combinatorics/SetFamily/KruskalKatona.lean`.

A cascade is a list `[a_k, a_{k-1}, …, a_t]`, and `Casc as k` says it is a valid `k`-cascade.

* `GraphClassics.KruskalKatonaCascade.exists_cascade`: every `m` (and `k ≥ 1`) has a `k`-cascade.
* `GraphClassics.KruskalKatonaCascade.card_fam`, `card_shadow_fam`: the explicit family `Fam as k`
  (the `k`-subsets of `{0, …, a_k - 1}`, plus `a_k` added to `Fam [a_{k-1}, …] (k-1)`) has
  `csum as k` members and `csum as (k-1)` sets in its shadow.
* `GraphClassics.KruskalKatonaCascade.fam_initial`: `Fam as k` is an initial segment of colex.
* `GraphClassics.KruskalKatonaCascade.kruskal_katona_cascade`: the theorem, for families of
  `k`-subsets of `Fin n`.
* `GraphClassics.KruskalKatonaCascade.seven_example`, `casc_control`: seven triples have a shadow
  of at least `C(4,2) + C(3,1) = 9` pairs, attained; and without the cascade conditions the
  bound fails (`[2]` is not a 3-cascade, and `C(2,2) = 1` pair would be claimed for no triples).
-/

open Finset Finset.Colex
open scoped FinsetFamily

namespace GraphClassics.KruskalKatonaCascade

/-- `C(a_k, k) + C(a_{k-1}, k-1) + ⋯`. -/
def csum : List ℕ → ℕ → ℕ
  | [], _ => 0
  | a :: as, k => a.choose k + csum as (k - 1)

/-- `[a_k, …, a_t]` is a `k`-cascade: strictly decreasing, `a_i ≥ i ≥ 1`. -/
def Casc : List ℕ → ℕ → Prop
  | [], _ => True
  | a :: as, k => 1 ≤ k ∧ k ≤ a ∧ (∀ b ∈ as, b < a) ∧ Casc as (k - 1)

instance decCasc : (as : List ℕ) → (k : ℕ) → Decidable (Casc as k)
  | [], _ => isTrue trivial
  | a :: as, k =>
    haveI := decCasc as (k - 1)
    inferInstanceAs (Decidable (1 ≤ k ∧ k ≤ a ∧ (∀ b ∈ as, b < a) ∧ Casc as (k - 1)))

/-- The colex initial segment with cascade `as`. -/
def Fam : List ℕ → ℕ → Finset (Finset ℕ)
  | [], _ => ∅
  | a :: as, k => powersetCard k (range a) ∪ (Fam as (k - 1)).image (insert a)

theorem le_of_mem : ∀ (as : List ℕ) (k : ℕ) (s : Finset ℕ), s ∈ Fam as k →
    ∀ x ∈ s, ∃ b ∈ as, x ≤ b
  | [], _, s, hs => by simp [Fam] at hs
  | a :: as, k, s, hs => by
    intro x hx
    simp only [Fam, mem_union, mem_powersetCard, mem_image] at hs
    rcases hs with ⟨hsa, -⟩ | ⟨s', hs', rfl⟩
    · exact ⟨a, List.mem_cons_self, (mem_range.mp (hsa hx)).le⟩
    · rcases mem_insert.mp hx with rfl | hx
      · exact ⟨x, List.mem_cons_self, le_rfl⟩
      · obtain ⟨b, hb, hxb⟩ := le_of_mem as (k - 1) s' hs' x hx
        exact ⟨b, List.mem_cons_of_mem _ hb, hxb⟩

/-- Members of the tail family avoid `a`. -/
theorem lt_of_mem_tail {a : ℕ} {as : List ℕ} {k : ℕ} (h : ∀ b ∈ as, b < a) {s : Finset ℕ}
    (hs : s ∈ Fam as k) : ∀ x ∈ s, x < a := fun x hx => by
  obtain ⟨b, hb, hxb⟩ := le_of_mem as k s hs x hx
  exact hxb.trans_lt (h b hb)

theorem sized : ∀ (as : List ℕ) (k : ℕ), Casc as k → ∀ s ∈ Fam as k, #s = k
  | [], _, _, s, hs => by simp [Fam] at hs
  | a :: as, k, ⟨hk, _, hlt, hc⟩, s, hs => by
    simp only [Fam, mem_union, mem_powersetCard, mem_image] at hs
    rcases hs with ⟨-, h⟩ | ⟨s', hs', rfl⟩
    · exact h
    · have ha : a ∉ s' := fun h => (lt_of_mem_tail hlt hs' a h).false
      rw [card_insert_of_notMem ha, sized as (k - 1) hc s' hs']
      omega

theorem card_fam : ∀ (as : List ℕ) (k : ℕ), Casc as k → #(Fam as k) = csum as k
  | [], _, _ => by simp [Fam, csum]
  | a :: as, k, ⟨_, _, hlt, hc⟩ => by
    rw [Fam, csum, card_union_of_disjoint, card_powersetCard, card_range,
      card_image_of_injOn, card_fam as (k - 1) hc]
    · intro s hs t ht hst
      have hs' : a ∉ s := fun h => (lt_of_mem_tail hlt hs a h).false
      have ht' : a ∉ t := fun h => (lt_of_mem_tail hlt ht a h).false
      rw [← erase_insert hs', ← erase_insert ht']
      exact congrArg (·.erase a) hst
    · rw [disjoint_left]
      intro s hs hs'
      obtain ⟨t, -, rfl⟩ := mem_image.mp hs'
      exact (mem_range.mp ((mem_powersetCard.mp hs).1 (mem_insert_self a t))).false

/-- The shadow of `Fam (a :: as) k`. -/
theorem shadow_fam {a : ℕ} {as : List ℕ} {k : ℕ} (hc : Casc (a :: as) k) :
    ∂ (Fam (a :: as) k) = powersetCard (k - 1) (range a) ∪ (∂ (Fam as (k - 1))).image (insert a) := by
  obtain ⟨hk, hka, hlt, hc'⟩ := hc
  ext t
  simp only [Fam, mem_shadow_iff, mem_union, mem_powersetCard, mem_image]
  constructor
  · rintro ⟨s, hs, x, hx, rfl⟩
    rcases hs with ⟨hsa, hsk⟩ | ⟨s', hs', rfl⟩
    · exact Or.inl ⟨(erase_subset _ _).trans hsa, by rw [card_erase_of_mem hx, hsk]⟩
    · rcases eq_or_ne x a with rfl | hxa
      · have ha : x ∉ s' := fun h => (lt_of_mem_tail hlt hs' x h).false
        refine Or.inl ⟨fun y hy => ?_, ?_⟩
        · rw [erase_insert ha] at hy; exact mem_range.mpr (lt_of_mem_tail hlt hs' y hy)
        · rw [erase_insert ha, sized as (k - 1) hc' s' hs']
      · refine Or.inr ⟨s'.erase x, ⟨s', hs', x, ?_, rfl⟩, (erase_insert_of_ne hxa.symm).symm⟩
        exact mem_of_mem_insert_of_ne hx hxa
  · rintro (⟨hta, htk⟩ | ⟨t', ⟨s', hs', x, hx, rfl⟩, rfl⟩)
    · obtain ⟨x, hx, hxt⟩ : ∃ x ∈ range a, x ∉ t := by
        by_contra h
        simp only [not_exists, not_and, not_not] at h
        have := card_le_card (show range a ⊆ t from h)
        rw [card_range] at this; omega
      refine ⟨insert x t, Or.inl ⟨insert_subset hx hta, ?_⟩, x, mem_insert_self _ _,
        erase_insert hxt⟩
      rw [card_insert_of_notMem hxt]; omega
    · have hxa : x ≠ a := (lt_of_mem_tail hlt hs' x hx).ne
      exact ⟨insert a s', Or.inr ⟨s', hs', rfl⟩, x, mem_insert_of_mem hx,
        erase_insert_of_ne hxa.symm⟩

theorem card_shadow_fam : ∀ (as : List ℕ) (k : ℕ), Casc as k → #(∂ (Fam as k)) = csum as (k - 1)
  | [], _, _ => by simp [Fam, csum]
  | a :: as, k, hc => by
    have hc' := hc
    obtain ⟨_, _, hlt, hct⟩ := hc'
    have hsub : ∀ t ∈ ∂ (Fam as (k - 1)), ∀ y ∈ t, y < a := by
      intro t ht y hy
      obtain ⟨s, hs, hts⟩ := exists_subset_of_mem_shadow ht
      exact lt_of_mem_tail hlt hs y (hts hy)
    rw [shadow_fam hc, card_union_of_disjoint, card_powersetCard, card_range,
      card_image_of_injOn, card_shadow_fam as (k - 1) hct, csum,
      show k - 1 - 1 = k - 1 - 1 from rfl]
    · intro s hs t ht hst
      have hs' : a ∉ s := fun h => (hsub s hs a h).false
      have ht' : a ∉ t := fun h => (hsub t ht a h).false
      rw [← erase_insert hs', ← erase_insert ht']
      exact congrArg (·.erase a) hst
    · rw [disjoint_left]
      intro s hs hs'
      obtain ⟨t, -, rfl⟩ := mem_image.mp hs'
      exact (mem_range.mp ((mem_powersetCard.mp hs).1 (mem_insert_self a t))).false

/-- `Fam as k` is closed downwards in colex among `k`-sets. -/
theorem fam_initial : ∀ (as : List ℕ) (k : ℕ), Casc as k → ∀ s ∈ Fam as k, ∀ t : Finset ℕ,
    #t = k → toColex t < toColex s → t ∈ Fam as k
  | [], _, _, s, hs => by simp [Fam] at hs
  | a :: as, k, hc, s, hs => by
    obtain ⟨hk, _, hlt, hc'⟩ := hc
    intro t htk hts
    simp only [Fam, mem_union, mem_powersetCard, mem_image] at hs ⊢
    rcases hs with ⟨hsa, -⟩ | ⟨s', hs', rfl⟩
    · refine Or.inl ⟨fun y hy => mem_range.mpr ?_, htk⟩
      exact forall_lt_mono hts.le (fun b hb => mem_range.mp (hsa hb)) y hy
    · have hle : ∀ y ∈ t, y ≤ a := forall_le_mono hts.le fun b hb => by
        rcases mem_insert.mp hb with rfl | hb
        · exact le_rfl
        · exact (lt_of_mem_tail hlt hs' b hb).le
      by_cases hat : a ∈ t
      · have has' : a ∉ s' := fun h => (lt_of_mem_tail hlt hs' a h).false
        refine Or.inr ⟨t.erase a, fam_initial as (k - 1) hc' s' hs' _ ?_ ?_, insert_erase hat⟩
        · rw [card_erase_of_mem hat, htk]
        · have := (toColex_sdiff_lt_toColex_sdiff (u := {a}) (singleton_subset_iff.mpr hat)
            (singleton_subset_iff.mpr (mem_insert_self a s'))).mpr hts
          rwa [sdiff_singleton_eq_erase, sdiff_singleton_eq_erase, erase_insert has'] at this
      · refine Or.inl ⟨fun y hy => mem_range.mpr ?_, htk⟩
        exact (hle y hy).lt_of_ne fun h => hat (h ▸ hy)

theorem one_le_csum : ∀ (b : ℕ) (as : List ℕ) (k : ℕ), Casc (b :: as) k → 1 ≤ csum (b :: as) k
  | b, as, k, ⟨_, hkb, _, _⟩ => by
    rw [csum]; have := Nat.choose_pos hkb; omega

theorem choose_lt_of_lt {n a k : ℕ} (hk : 1 ≤ k) (hka : k ≤ a) (hna : n < a) :
    n.choose k < a.choose k := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have h1 := Nat.choose_le_choose (j + 1) (show n + 1 ≤ a by omega)
  rw [Nat.choose_succ_succ'] at h1
  rcases le_or_gt j n with h | h
  · have := Nat.choose_pos h; omega
  · rw [Nat.choose_eq_zero_of_lt (by omega)]; exact Nat.choose_pos hka

/-- If `csum as k ≤ C(n, k)`, every member of `Fam as k` lies in `{0, …, n - 1}`. -/
theorem lt_of_csum_le : ∀ (as : List ℕ) (k n : ℕ), Casc as k → csum as k ≤ n.choose k →
    ∀ s ∈ Fam as k, ∀ x ∈ s, x < n
  | [], _, _, _, _, s, hs => by simp [Fam] at hs
  | a :: as, k, n, hc, hle, s, hs => by
    have hc0 := hc
    obtain ⟨hk, hka, hlt, hc'⟩ := hc
    have han : a ≤ n := by
      by_contra h
      have := choose_lt_of_lt hk hka (not_le.mp h)
      rw [csum] at hle; omega
    intro x hx
    simp only [Fam, mem_union, mem_powersetCard, mem_image] at hs
    rcases hs with ⟨hsa, -⟩ | ⟨s', hs', rfl⟩
    · exact (mem_range.mp (hsa hx)).trans_le han
    · -- a nonempty tail forces `a < n`
      have han' : a < n := by
        match as, hc' with
        | [], _ => simp [Fam] at hs'
        | b :: bs, hcb =>
          have h1 := one_le_csum b bs (k - 1) hcb
          rw [csum] at hle
          by_contra h
          have := Nat.choose_le_choose k (not_lt.mp h)
          omega
      rcases mem_insert.mp hx with rfl | hx
      · exact han'
      · exact (lt_of_mem_tail hlt hs' x hx).trans han'

/-- The family in `Fin n` corresponding to a family of sets of naturals. -/
def toFin (n : ℕ) (s : Finset ℕ) : Finset (Fin n) := univ.filter fun i => (i : ℕ) ∈ s

theorem image_toFin {n : ℕ} {s : Finset ℕ} (hs : ∀ x ∈ s, x < n) :
    (toFin n s).image Fin.val = s := by
  ext x
  simp only [toFin, mem_image, mem_filter, mem_univ, true_and]
  exact ⟨fun ⟨i, hi, hix⟩ => hix ▸ hi, fun hx => ⟨⟨x, hs x hx⟩, hx, rfl⟩⟩

theorem toFin_image {n : ℕ} (t : Finset (Fin n)) : toFin n (t.image Fin.val) = t := by
  ext i; simp [toFin, Fin.val_inj]

/-- **Kruskal–Katona, cascade form.** If `𝒜` consists of `k`-subsets of `Fin n` and
`#𝒜 ≥ C(a_k, k) + ⋯ + C(a_t, t)` for a `k`-cascade, then
`#∂𝒜 ≥ C(a_k, k-1) + ⋯ + C(a_t, t-1)`. -/
theorem kruskal_katona_cascade {n k : ℕ} {𝒜 : Finset (Finset (Fin n))}
    (h𝒜 : (𝒜 : Set (Finset (Fin n))).Sized k) (as : List ℕ) (hc : Casc as k)
    (hcard : csum as k ≤ #𝒜) : csum as (k - 1) ≤ #(∂ 𝒜) := by
  have hn : csum as k ≤ n.choose k := by
    refine hcard.trans ?_
    have : 𝒜 ⊆ powersetCard k univ := fun s hs => mem_powersetCard.mpr ⟨subset_univ _, h𝒜 hs⟩
    simpa using card_le_card this
  have hlt := lt_of_csum_le as k n hc hn
  set 𝒞 := (Fam as k).image (toFin n)
  have hsize : ∀ s ∈ Fam as k, #(toFin n s) = k := by
    intro s hs
    rw [← sized as k hc s hs, ← image_toFin (hlt s hs),
      card_image_of_injective _ Fin.val_injective, image_toFin (hlt s hs)]
  have hinit : IsInitSeg 𝒞 k := by
    refine ⟨fun c hcC => ?_, fun c t hcC ⟨hct, htk⟩ => ?_⟩
    · obtain ⟨s, hs, rfl⟩ := mem_image.mp hcC
      exact hsize s hs
    · obtain ⟨s, hs, rfl⟩ := mem_image.mp hcC
      have h1 : toColex (t.image Fin.val) < toColex s := by
        rw [← image_toFin (hlt s hs)]
        exact (toColex_image_lt_toColex_image Fin.val_strictMono).mpr hct
      have h2 : #(t.image Fin.val) = k := by
        rw [card_image_of_injective _ Fin.val_injective, htk]
      exact mem_image.mpr ⟨_, fam_initial as k hc s hs _ h2 h1, toFin_image t⟩
  have hC : #𝒞 ≤ #𝒜 := card_image_le.trans ((card_fam as k hc).symm ▸ hcard)
  have hsh : (∂ (Fam as k)).image (toFin n) ⊆ ∂ 𝒞 := by
    intro c hc
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hc
    obtain ⟨s, hs, x, hx, rfl⟩ := mem_shadow_iff.mp ht
    refine mem_shadow_iff.mpr ⟨toFin n s, mem_image_of_mem _ hs, ⟨x, hlt s hs x hx⟩, ?_, ?_⟩
    · simp [toFin, hx]
    · ext i
      simp only [toFin, mem_filter, mem_univ, true_and, mem_erase, ne_eq]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨fun h => h1 (Fin.ext h), h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨fun h => h1 (h ▸ rfl), h2⟩
  have hinj : Set.InjOn (toFin n) (∂ (Fam as k) : Set (Finset ℕ)) := by
    intro t ht u hu htu
    obtain ⟨s, hs, hts⟩ := exists_subset_of_mem_shadow (mem_coe.mp ht)
    obtain ⟨s', hs', hus⟩ := exists_subset_of_mem_shadow (mem_coe.mp hu)
    rw [← image_toFin fun x hx => hlt s hs x (hts hx),
      ← image_toFin fun x hx => hlt s' hs' x (hus hx), htu]
  calc csum as (k - 1) = #(∂ (Fam as k)) := (card_shadow_fam as k hc).symm
    _ = #((∂ (Fam as k)).image (toFin n)) := (card_image_of_injOn hinj).symm
    _ ≤ #(∂ 𝒞) := card_le_card hsh
    _ ≤ #(∂ 𝒜) := kruskal_katona h𝒜 hC hinit

theorem le_choose_add (j m : ℕ) : m ≤ (j + m).choose (j + 1) := by
  induction m with
  | zero => exact Nat.zero_le _
  | succ m ih =>
    rw [show j + (m + 1) = (j + m) + 1 by omega, Nat.choose_succ_succ']
    have := Nat.choose_pos (show j ≤ j + m by omega); omega

/-- **Existence of cascades.** Every `m` is `csum as k` for a `k`-cascade `as` (`k ≥ 1`), with
the greedy choice of `a_k`. -/
theorem exists_cascade : ∀ (k m : ℕ), (k = 0 → m = 0) →
    ∃ as : List ℕ, Casc as k ∧ csum as k = m ∧ ∀ b ∈ as, b.choose k ≤ m
  | 0, m, h => ⟨[], trivial, by simp [csum, h rfl], by simp⟩
  | k + 1, m, _ => by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · exact ⟨[], trivial, rfl, by simp⟩
    have hex : ∃ a : ℕ, m < a.choose (k + 1) := ⟨k + (m + 1), le_choose_add k (m + 1)⟩
    classical
    set a0 := Nat.find hex
    have ha0 : m < a0.choose (k + 1) := Nat.find_spec hex
    have a0pos : 0 < a0 := by
      by_contra h
      rw [show a0 = 0 by omega, Nat.choose_eq_zero_of_lt (by omega)] at ha0; omega
    set a := a0 - 1
    have haa : a0 = a + 1 := by omega
    have hle : a.choose (k + 1) ≤ m := not_lt.mp (Nat.find_min hex (by omega))
    rw [haa, Nat.choose_succ_succ'] at ha0
    have hka : k + 1 ≤ a := by
      by_contra h
      rcases Nat.lt_or_ge a k with h' | h'
      · rw [Nat.choose_eq_zero_of_lt h', Nat.choose_eq_zero_of_lt (by omega)] at ha0; omega
      · rw [show a = k by omega, Nat.choose_self, Nat.choose_eq_zero_of_lt (by omega)] at ha0
        omega
    obtain ⟨tl, htc, hts, htb⟩ := exists_cascade k (m - a.choose (k + 1)) (by
      rintro rfl; rw [Nat.choose_zero_right] at ha0; omega)
    have htl : ∀ b ∈ tl, b < a := by
      intro b hb
      by_contra h
      have := Nat.choose_le_choose k (not_lt.mp h)
      have := htb b hb
      omega
    refine ⟨a :: tl, ⟨by omega, hka, htl, by simpa using htc⟩, ?_, ?_⟩
    · simp only [csum, Nat.add_sub_cancel, hts]; omega
    · intro b hb
      rcases List.mem_cons.mp hb with rfl | hb
      · exact hle
      · exact (Nat.choose_le_choose _ (htl b hb).le).trans hle

/-- Example: seven triples (`7 = C(4,3) + C(3,2)`) have at least `C(4,2) + C(3,1) = 9` pairs in
their shadow, and the cascade family attains it. -/
theorem seven_example :
    Casc [4, 3] 3 ∧ csum [4, 3] 3 = 7 ∧ csum [4, 3] 2 = 9 ∧ #(Fam [4, 3] 3) = 7 ∧
      #(∂ (Fam [4, 3] 3)) = 9 := by
  have hc : Casc [4, 3] 3 := by decide
  exact ⟨hc, rfl, rfl, card_fam _ _ hc, card_shadow_fam _ _ hc⟩

/-- Control: the cascade conditions are needed. `[2]` is not a `3`-cascade (`2 < 3`); for it
`csum [2] 3 = 0` and `csum [2] 2 = 1`, so the conclusion would claim a pair in the shadow of the
empty family. -/
theorem casc_control :
    ¬ Casc [2] 3 ∧ csum [2] 3 = 0 ∧ csum [2] 2 = 1 ∧
      #(∂ (∅ : Finset (Finset (Fin 3)))) = 0 := by
  refine ⟨by decide, rfl, rfl, by simp⟩

end GraphClassics.KruskalKatonaCascade
