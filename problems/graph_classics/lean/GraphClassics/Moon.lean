import GraphClassics.Pancyclic

/-!
# Strong tournaments are vertex-pancyclic

Every vertex `x` of a strongly connected tournament on `n` vertices lies on a cycle of every
length `ℓ` with `3 ≤ ℓ ≤ n` (Moon 1966):
`GraphClassics.Moon.exists_cycle_of_length_through_of_strongly_connected`. Cycles are as in
`GraphClassics.Camion`, with `f 0 = x`.

## Proof

Let `O` be the out-neighbours and `I` the in-neighbours of `x`. A path from a vertex of `O` back
to `x` leaves `O` along an arc `a → b` with `b ∈ I`, so `x → a → b → x` is a triangle through
`x`. The step of Camion's theorem lengthens a cycle that misses a vertex by one; both of its
moves (inserting a vertex, or replacing `f 1` by two vertices) keep `f 0`. The lemmas
`insert_cyc0`, `bridge_cyc0` and `grow0` repeat `Camion.insert_cyc`, `Camion.bridge_cyc` and
`Camion.grow` with that extra conclusion; `Camion.lean` itself is unchanged.
-/

namespace GraphClassics.Moon

open GraphClassics.Camion

variable {V : Type*} {R : V → V → Prop} [Fintype V]

variable (hirr : ∀ x, ¬ R x x) (htot : ∀ x y, x ≠ y → R x y ∨ R y x)
include hirr htot

omit [Fintype V] hirr htot in
/-- Insert `v` between `f i` and `f (i + 1)`. -/
lemma insert_cyc0 {m : ℕ} {f : ℕ → V} (h : IsCyc R m f) {v : V} (hv : ∀ t < m, f t ≠ v) {i : ℕ}
    (hi : i < m) (h1 : R (f i) v) (h2 : R v (f (i + 1))) : ∃ g, IsCyc R (m + 1) g ∧ g 0 = f 0 := by
  classical
  obtain ⟨hm, hR, hcl, hinj⟩ := h
  let g : ℕ → V := fun t => if t ≤ i then f t else if t = i + 1 then v else f (t - 1)
  refine ⟨g, ⟨by omega, fun t ht => ?_, ?_, fun a ha b hb hab => ?_⟩, by simp [g]⟩
  · by_cases ht1 : t + 1 ≤ i
    · simp only [g, show t ≤ i by omega, ht1, ↓reduceIte]
      exact hR t (by omega)
    · by_cases hti : t = i
      · subst hti
        simp only [g, le_refl, ht1, ↓reduceIte]
        exact h1
      · by_cases hti' : t = i + 1
        · subst hti'
          simp only [g, show ¬ i + 1 ≤ i by omega, show ¬ i + 1 + 1 ≤ i by omega,
            show ¬ i + 1 + 1 = i + 1 by omega, ↓reduceIte, Nat.add_sub_cancel]
          exact h2
        · simp only [g, show ¬ t ≤ i by omega, hti', ht1, show ¬ t + 1 = i + 1 by omega,
            ↓reduceIte, Nat.add_sub_cancel]
          have := hR (t - 1) (by omega)
          rwa [Nat.sub_add_cancel (by omega)] at this
  · simp only [g, show ¬ m + 1 ≤ i by omega, show ¬ m + 1 = i + 1 by omega, Nat.zero_le,
      ↓reduceIte, Nat.add_sub_cancel, hcl]
  · simp only [Set.mem_Iio] at ha hb
    simp only [g] at hab
    have inj : ∀ p q, p < m → q < m → f p = f q → p = q := fun p q hp hq hpq => hinj hp hq hpq
    split_ifs at hab <;> first
      | omega
      | exact inj _ _ (by omega) (by omega) hab
      | exact absurd hab (hv _ (by omega))
      | exact absurd hab.symm (hv _ (by omega))
      | (have := inj _ _ (by omega) (by omega) hab; omega)

omit [Fintype V] in
/-- Replace `f 1` by `u' → u`. -/
lemma bridge_cyc0 {m : ℕ} {f : ℕ → V} (h : IsCyc R m f) {u u' : V} (hu : ∀ t < m, f t ≠ u)
    (hu' : ∀ t < m, f t ≠ u') (hB : ∀ t < m, ¬ R u' (f t)) (hA : ∀ t < m, ¬ R (f t) u)
    (huu : R u' u) : ∃ g, IsCyc R (m + 1) g ∧ g 0 = f 0 := by
  classical
  have hm2 := two_le hirr h
  obtain ⟨hm, hR, hcl, hinj⟩ := h
  have huu' : u ≠ u' := fun h => hirr u (h ▸ huu)
  let g : ℕ → V := fun t => if t = 0 then f 0 else if t = 1 then u' else if t = 2 then u
    else f (t - 1)
  -- `f 2` is on the cycle
  have hf2 : ∃ s < m, f s = f 2 := by
    rcases Nat.lt_or_ge 2 m with h2 | h2
    · exact ⟨2, h2, rfl⟩
    · obtain rfl : m = 2 := by omega
      exact ⟨0, hm, hcl.symm⟩
  refine ⟨g, ⟨by omega, fun t ht => ?_, ?_, fun a ha b hb hab => ?_⟩, by simp [g]⟩
  · rcases Nat.lt_or_ge t 3 with ht3 | ht3
    · obtain rfl | rfl | rfl : t = 0 ∨ t = 1 ∨ t = 2 := by omega
      · simp only [g, ↓reduceIte, show (0 + 1 = 0) = False by simp, show 0 + 1 = 1 from rfl]
        rcases htot _ _ (hu' 0 hm).symm with h | h
        · exact absurd h (hB 0 hm)
        · exact h
      · simp only [g, ↓reduceIte, show (1 = 0) = False by simp, show (1 + 1 = 0) = False by simp,
          show (1 + 1 = 1) = False by simp, show 1 + 1 = 2 from rfl]
        exact huu
      · simp only [g, ↓reduceIte, show (2 = 0) = False by simp, show (2 = 1) = False by simp,
          show (2 + 1 = 0) = False by simp, show (2 + 1 = 1) = False by simp,
          show (2 + 1 = 2) = False by simp, Nat.add_sub_cancel]
        obtain ⟨s, hs, hfs⟩ := hf2
        rcases htot _ _ (hu s hs) with h | h
        · exact absurd h (hA s hs)
        · rw [← hfs]; exact h
    · simp only [g, show ¬ t = 0 by omega, show ¬ t = 1 by omega, show ¬ t = 2 by omega,
        show ¬ t + 1 = 0 by omega, show ¬ t + 1 = 1 by omega, show ¬ t + 1 = 2 by omega,
        ↓reduceIte, Nat.add_sub_cancel]
      have := hR (t - 1) (by omega)
      rwa [Nat.sub_add_cancel (by omega)] at this
  · simp only [g, show ¬ m + 1 = 0 by omega, show ¬ m + 1 = 1 by omega,
      show ¬ m + 1 = 2 by omega, ↓reduceIte, Nat.add_sub_cancel, hcl]
  · simp only [Set.mem_Iio] at ha hb
    simp only [g] at hab
    have inj : ∀ p q, p < m → q < m → f p = f q → p = q := fun p q hp hq hpq => hinj hp hq hpq
    split_ifs at hab <;> first
      | omega
      | exact absurd hab huu'
      | exact absurd hab huu'.symm
      | exact absurd hab (hu _ (by omega))
      | exact absurd hab.symm (hu _ (by omega))
      | exact absurd hab (hu' _ (by omega))
      | exact absurd hab.symm (hu' _ (by omega))
      | (have := inj _ _ (by omega) (by omega) hab; omega)

/-- A cycle missing some vertex can be lengthened. -/
lemma grow0 (hstrong : ∀ x y, x ≠ y → Relation.TransGen R x y) {m : ℕ} {f : ℕ → V}
    (h : IsCyc R m f) {v : V} (hv : ∀ t < m, f t ≠ v) : ∃ g, IsCyc R (m + 1) g ∧ g 0 = f 0 := by
  classical
  have hm := h.1
  have hcl := h.2.2.1
  by_cases hins : ∃ w, (∀ t < m, f t ≠ w) ∧ (∃ p < m, R (f p) w) ∧ ∃ q < m, R w (f q)
  · obtain ⟨w, hw, ⟨p, hp, hpw⟩, ⟨q, hq, hwq⟩⟩ := hins
    -- an index `i` with `f i → w → f (i + 1)`
    obtain ⟨t₀, t₁, ht01, ht1m, h0, h1⟩ : ∃ t₀ t₁, t₀ < t₁ ∧ t₁ ≤ m ∧ R (f t₀) w ∧ R w (f t₁) := by
      by_cases hw0 : R w (f 0)
      · exact ⟨p, m, hp, le_rfl, hpw, hcl ▸ hw0⟩
      · have h0 : R (f 0) w := (htot _ _ (hw 0 hm)).resolve_right hw0
        have hq0 : q ≠ 0 := by rintro rfl; exact hw0 hwq
        exact ⟨0, q, by omega, hq.le, h0, hwq⟩
    set i := Nat.findGreatest (fun t => t₀ ≤ t ∧ R (f t) w) (t₁ - 1)
    have hPi : t₀ ≤ i ∧ R (f i) w :=
      Nat.findGreatest_spec (P := fun t => t₀ ≤ t ∧ R (f t) w) (m := t₀) (by omega) ⟨le_rfl, h0⟩
    have hile : i ≤ t₁ - 1 := Nat.findGreatest_le _
    refine insert_cyc0 h hw (i := i) (by omega) hPi.2 ?_
    by_cases hit : i + 1 = t₁
    · rw [hit]; exact h1
    · have hnot := Nat.findGreatest_is_greatest (P := fun t => t₀ ≤ t ∧ R (f t) w)
        (n := t₁ - 1) (k := i + 1) (by omega) (by omega)
      have : ¬ R (f (i + 1)) w := fun hR => hnot ⟨by omega, hR⟩
      exact (htot _ _ (hw (i + 1) (by omega))).resolve_left this
  · push Not at hins
    -- every outside vertex has no arc to `C` or no arc from `C`
    have hout : ∀ w, (∀ t < m, f t ≠ w) → (∃ q < m, R w (f q)) → ∀ p < m, ¬ R (f p) w :=
      fun w hw ⟨q, hq, hwq⟩ p hp hpw => hins w hw ⟨p, hp, hpw⟩ q hq hwq
    by_cases hB : ∃ b, (∀ t < m, f t ≠ b) ∧ ∀ t < m, ¬ R b (f t)
    · obtain ⟨b, hbC, hbB⟩ := hB
      obtain ⟨k, g, hk, hg0, hgk, hgR⟩ :=
        exists_walk (hstrong b (f 0) (fun h' => hbC 0 hm h'.symm))
      -- the first vertex of the walk outside `B`
      have hexB : ∃ t, ¬ ((∀ s < m, f s ≠ g t) ∧ ∀ s < m, ¬ R (g t) (f s)) :=
        ⟨k, fun h' => h'.1 0 hm hgk.symm⟩
      have ht := Nat.find_spec hexB
      have htmin : ∀ s < Nat.find hexB, _ := fun s hs => Nat.find_min hexB hs
      generalize Nat.find hexB = t at ht htmin
      have htk : t ≤ k := by
        by_contra hkt
        exact htmin k (by omega) (fun h' => h'.1 0 hm hgk.symm)
      have ht0 : t ≠ 0 := fun h0 => ht (by rw [h0, hg0]; exact ⟨hbC, hbB⟩)
      have hprev := htmin (t - 1) (by omega)
      push Not at hprev
      have hRt : R (g (t - 1)) (g t) := by
        have := hgR (t - 1) (by omega)
        rwa [Nat.sub_add_cancel (by omega)] at this
      have hu : ∀ s < m, f s ≠ g t := fun s hs hfs => hprev.2 s hs (hfs ▸ hRt)
      have hto : ∃ s < m, R (g t) (f s) := by
        by_contra hno
        push Not at hno
        exact ht ⟨hu, hno⟩
      exact bridge_cyc0 hirr htot h hu hprev.1 hprev.2 (hout _ hu hto) hRt
    · push Not at hB
      exfalso
      obtain ⟨k, g, hk, hg0, hgk, hgR⟩ := exists_walk (hstrong (f 0) v (fun h' => hv 0 hm h'))
      have hexC : ∃ t, ∀ s < m, f s ≠ g t := ⟨k, hgk ▸ hv⟩
      have ht := Nat.find_spec hexC
      have htmin : ∀ s < Nat.find hexC, _ := fun s hs => Nat.find_min hexC hs
      generalize Nat.find hexC = t at ht htmin
      have htk : t ≤ k := by
        by_contra hkt
        exact htmin k (by omega) (hgk ▸ hv)
      have ht0 : t ≠ 0 := fun h0 => by
        have := ht 0 hm
        rw [h0, hg0] at this
        exact this rfl
      have hprev := htmin (t - 1) (by omega)
      push Not at hprev
      obtain ⟨s, hs, hfs⟩ := hprev
      have hRt : R (g (t - 1)) (g t) := by
        have := hgR (t - 1) (by omega)
        rwa [Nat.sub_add_cancel (by omega)] at this
      exact hout _ ht (hB _ ht) s hs (hfs ▸ hRt)

omit [Fintype V] in
/-- A strong tournament on at least three vertices has a triangle through each vertex. -/
lemma exists_triangle_through (hasym : ∀ x y, R x y → ¬ R y x)
    (hstrong : ∀ x y, x ≠ y → Relation.TransGen R x y) {x y : V} (hxy : x ≠ y) :
    ∃ f, IsCyc R 3 f ∧ f 0 = x := by
  classical
  -- an out-neighbour of `x`
  obtain ⟨k, g, hk, hg0, hgk, hgR⟩ := exists_walk (hstrong x y hxy)
  have ha : R x (g 1) := by have := hgR 0 hk; rwa [hg0] at this
  -- a walk from `g 1` back to `x`
  have hax : g 1 ≠ x := fun h => hirr x (h ▸ ha)
  obtain ⟨k', w, hk', hw0, hwk, hwR⟩ := exists_walk (hstrong (g 1) x hax)
  -- the first vertex of `w` that is not an out-neighbour of `x`
  have hex : ∃ t, ¬ R x (w t) := ⟨k', by rw [hwk]; exact hirr x⟩
  have ht := Nat.find_spec hex
  have htmin : ∀ s < Nat.find hex, R x (w s) := fun s hs => not_not.1 (Nat.find_min hex hs)
  generalize Nat.find hex = t at ht htmin
  have ht0 : t ≠ 0 := fun h0 => ht (by rw [h0, hw0]; exact ha)
  have htk : t ≤ k' := by
    by_contra hkt
    exact hirr x (hwk ▸ htmin k' (by omega))
  have hprev := htmin (t - 1) (by omega)
  have hRt : R (w (t - 1)) (w t) := by
    have := hwR (t - 1) (by omega)
    rwa [Nat.sub_add_cancel (by omega)] at this
  have hbx : w t ≠ x := fun h => hasym _ _ hprev (h ▸ hRt)
  have hb : R (w t) x := (htot _ _ hbx).resolve_right ht
  set a := w (t - 1)
  set b := w t
  have hxa : x ≠ a := fun h => hirr x (h ▸ hprev)
  have hab : a ≠ b := fun h => hirr a (h ▸ hRt)
  refine ⟨fun s => if s = 1 then a else if s = 2 then b else x, ⟨by omega, fun s hs => ?_,
    by simp, fun p hp q hq hpq => ?_⟩, by simp⟩
  · obtain rfl | rfl | rfl : s = 0 ∨ s = 1 ∨ s = 2 := by omega
    · simpa using hprev
    · simpa using hRt
    · simpa using hb
  · simp only [Set.mem_Iio] at hp hq
    rcases (show p = 0 ∨ p = 1 ∨ p = 2 by omega) with rfl | rfl | rfl <;>
      rcases (show q = 0 ∨ q = 1 ∨ q = 2 by omega) with rfl | rfl | rfl <;>
      (try simp at hpq) <;>
      first
        | rfl
        | (exfalso
           first
             | exact hxa hpq | exact hxa hpq.symm | exact hab hpq | exact hab hpq.symm
             | exact hbx hpq | exact hbx hpq.symm)

end GraphClassics.Moon

open GraphClassics.Camion GraphClassics.Moon in
/-- **Strong tournaments are vertex-pancyclic** (Moon 1966). In a strongly connected tournament,
every vertex `x` lies on a cycle `x = f 0 → f 1 → ⋯ → f ℓ = f 0` through `ℓ` distinct vertices,
for every `ℓ` with `3 ≤ ℓ ≤ card V`. -/
theorem GraphClassics.Moon.exists_cycle_of_length_through_of_strongly_connected {V : Type*}
    [Fintype V] {R : V → V → Prop} (htot : ∀ x y, x ≠ y → R x y ∨ R y x)
    (hasym : ∀ x y, R x y → ¬ R y x) (hstrong : ∀ x y, x ≠ y → Relation.TransGen R x y)
    (x : V) {ℓ : ℕ} (h3 : 3 ≤ ℓ) (hℓ : ℓ ≤ Fintype.card V) :
    ∃ f : ℕ → V, f 0 = x ∧ (∀ t < ℓ, R (f t) (f (t + 1))) ∧ f ℓ = f 0 ∧
      Set.InjOn f (Set.Iio ℓ) := by
  classical
  have hirr : ∀ x, ¬ R x x := fun x hx => hasym x x hx hx
  obtain ⟨y, hxy⟩ := Fintype.exists_ne_of_one_lt_card (by omega : 1 < Fintype.card V) x
  obtain ⟨g₃, hg₃, hx₃⟩ := exists_triangle_through hirr htot hasym hstrong hxy.symm
  suffices ∃ f, IsCyc R ℓ f ∧ f 0 = x by
    obtain ⟨f, hf, hfx⟩ := this
    exact ⟨f, hfx, hf.2.1, hf.2.2.1, hf.2.2.2⟩
  induction ℓ, h3 using Nat.le_induction with
  | base => exact ⟨g₃, hg₃, hx₃⟩
  | succ k hk ih =>
    obtain ⟨f, hf, hfx⟩ := ih (by omega)
    obtain ⟨v, hv⟩ := exists_not_mem (f := f) (by omega : k < Fintype.card V)
    obtain ⟨g, hg, hg0⟩ := grow0 hirr htot hstrong hf hv
    exact ⟨g, hg, hg0.trans hfx⟩
