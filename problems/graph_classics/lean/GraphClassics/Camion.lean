import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Card
import Mathlib.Logic.Relation
import Mathlib.Order.Nat

/-!
# Camion's theorem

A strongly connected finite tournament on at least two vertices has a Hamiltonian cycle
(Camion 1959): `exists_hamiltonian_cycle_of_strongly_connected`. The statement allows any
irreflexive `R` with `R x y ∨ R y x` for `x ≠ y` (semicomplete digraphs).

A cycle of length `m` is a sequence `f 0, f 1, …, f m = f 0` with `R (f t) (f (t + 1))` and
`f` injective on `[0, m)`.

## Proof

A cycle exists: a shortest closed walk has no repeated vertex. Take a longest cycle `C`. If a
vertex `v` off `C` has arcs both from and to `C`, then somewhere `f i → v → f (i + 1)`, and `v`
can be inserted. Otherwise the vertices off `C` either have no arc to `C` (set `B`) or no arc from
`C`. If `B` is nonempty, a path from `B` back to `C` leaves `B` along an arc `u' → u` with `u`
having no arc from `C`; then `f 0 → u' → u → f 2 → ⋯` is longer (skipping `f 1`). If `B` is empty,
a path from `C` to an outside vertex enters it from `C`, which is impossible. Either way a
longest cycle covers everything.
-/

namespace GraphClassics.Camion

variable {V : Type*} (R : V → V → Prop)

/-- `f 0, …, f m = f 0` is a cycle of length `m`. -/
def IsCyc (m : ℕ) (f : ℕ → V) : Prop :=
  0 < m ∧ (∀ t < m, R (f t) (f (t + 1))) ∧ f m = f 0 ∧ Set.InjOn f (Set.Iio m)

variable {R}

/-- A `TransGen` chain as a sequence. -/
lemma exists_walk {a b : V} (h : Relation.TransGen R a b) :
    ∃ (k : ℕ) (f : ℕ → V), 0 < k ∧ f 0 = a ∧ f k = b ∧ ∀ t < k, R (f t) (f (t + 1)) := by
  classical
  induction h with
  | single hab =>
    rename_i b
    exact ⟨1, fun t => if t = 0 then a else b, one_pos, rfl, rfl, fun t ht => by
      obtain rfl : t = 0 := by omega
      simpa using hab⟩
  | @tail b c _ hbc ih =>
    obtain ⟨k, f, hk, h0, hkb, hR⟩ := ih
    refine ⟨k + 1, fun t => if t ≤ k then f t else c, by omega, by simp [h0], by simp, ?_⟩
    intro t ht
    by_cases htk : t + 1 ≤ k
    · simp only [show t ≤ k by omega, htk, ↓reduceIte]
      exact hR t (by omega)
    · have htk' : t = k := by omega
      subst htk'
      simp only [le_refl, show ¬ t + 1 ≤ t by omega, ↓reduceIte, hkb]
      exact hbc

/-- A closed walk contains a cycle: a shortest one has no repeated vertex. -/
lemma exists_cyc (h : ∃ x, Relation.TransGen R x x) : ∃ (m : ℕ) (f : ℕ → V), IsCyc R m f := by
  classical
  have hex : ∃ k, ∃ f : ℕ → V, 0 < k ∧ f k = f 0 ∧ ∀ t < k, R (f t) (f (t + 1)) := by
    obtain ⟨x, hx⟩ := h
    obtain ⟨k, f, hk, h0, hk', hR⟩ := exists_walk hx
    exact ⟨k, f, hk, hk'.trans h0.symm, hR⟩
  set k := Nat.find hex
  obtain ⟨f, hk, hclosed, hR⟩ := Nat.find_spec hex
  refine ⟨k, f, hk, hR, hclosed, fun i hi j hj hij => ?_⟩
  simp only [Set.mem_Iio] at hi hj
  by_contra hne
  -- a repeated vertex gives a shorter closed walk
  have key : ∀ i j, i < j → j < k → f i = f j → False := by
    intro i j hij hjk hfij
    refine Nat.find_min hex (m := j - i) (by omega) ⟨fun t => f (i + t), by omega, ?_, ?_⟩
    · simp only [Nat.add_zero, Nat.add_sub_cancel' hij.le]
      exact hfij.symm
    · intro t ht
      show R (f (i + t)) (f (i + (t + 1)))
      rw [← Nat.add_assoc]
      exact hR _ (by omega)
  rcases lt_or_gt_of_ne hne with h | h
  · exact key i j h hj hij
  · exact key j i h hi hij.symm

variable [Fintype V]

lemma le_card {m : ℕ} {f : ℕ → V} (h : IsCyc R m f) : m ≤ Fintype.card V := by
  classical
  have := Finset.card_image_of_injOn (s := Finset.range m) (f := f)
    (fun i hi j hj hij => h.2.2.2 (by simpa using hi) (by simpa using hj) hij)
  rw [Finset.card_range] at this
  rw [← this]
  exact Finset.card_le_univ _

variable (hirr : ∀ x, ¬ R x x) (htot : ∀ x y, x ≠ y → R x y ∨ R y x)
include hirr htot

omit [Fintype V] htot in
lemma two_le {m : ℕ} {f : ℕ → V} (h : IsCyc R m f) : 2 ≤ m := by
  by_contra hm
  obtain rfl : m = 1 := by have := h.1; omega
  have := h.2.1 0 one_pos
  rw [h.2.2.1] at this
  exact hirr _ this

omit [Fintype V] hirr htot in
/-- Insert `v` between `f i` and `f (i + 1)`. -/
lemma insert_cyc {m : ℕ} {f : ℕ → V} (h : IsCyc R m f) {v : V} (hv : ∀ t < m, f t ≠ v) {i : ℕ}
    (hi : i < m) (h1 : R (f i) v) (h2 : R v (f (i + 1))) : ∃ g, IsCyc R (m + 1) g := by
  classical
  obtain ⟨hm, hR, hcl, hinj⟩ := h
  let g : ℕ → V := fun t => if t ≤ i then f t else if t = i + 1 then v else f (t - 1)
  refine ⟨g, by omega, fun t ht => ?_, ?_, fun a ha b hb hab => ?_⟩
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
lemma bridge_cyc {m : ℕ} {f : ℕ → V} (h : IsCyc R m f) {u u' : V} (hu : ∀ t < m, f t ≠ u)
    (hu' : ∀ t < m, f t ≠ u') (hB : ∀ t < m, ¬ R u' (f t)) (hA : ∀ t < m, ¬ R (f t) u)
    (huu : R u' u) : ∃ g, IsCyc R (m + 1) g := by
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
  refine ⟨g, by omega, fun t ht => ?_, ?_, fun a ha b hb hab => ?_⟩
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
lemma grow (hstrong : ∀ x y, x ≠ y → Relation.TransGen R x y) {m : ℕ} {f : ℕ → V}
    (h : IsCyc R m f) {v : V} (hv : ∀ t < m, f t ≠ v) : ∃ g, IsCyc R (m + 1) g := by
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
    refine insert_cyc h hw (i := i) (by omega) hPi.2 ?_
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
      exact bridge_cyc hirr htot h hu hprev.1 hprev.2 (hout _ hu hto) hRt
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

/-- **Camion's theorem.** A strongly connected semicomplete digraph (in particular a strong
tournament) on at least two vertices has a Hamiltonian cycle `f 0 → f 1 → ⋯ → f n = f 0`,
`n = card V`, through every vertex exactly once. -/
theorem exists_hamiltonian_cycle_of_strongly_connected
    (hstrong : ∀ x y, x ≠ y → Relation.TransGen R x y) (hV : 2 ≤ Fintype.card V) :
    ∃ f : ℕ → V, (∀ t < Fintype.card V, R (f t) (f (t + 1))) ∧ f (Fintype.card V) = f 0 ∧
      Set.InjOn f (Set.Iio (Fintype.card V)) ∧ ∀ v, ∃ t < Fintype.card V, f t = v := by
  classical
  obtain ⟨x, y, hxy⟩ := Fintype.exists_pair_of_one_lt_card (by omega : 1 < Fintype.card V)
  obtain ⟨m₀, f₀, h₀⟩ := exists_cyc ⟨x, (hstrong x y hxy).trans (hstrong y x hxy.symm)⟩
  let P : ℕ → Prop := fun n => ∃ f, IsCyc R n f
  set N := Nat.findGreatest P (Fintype.card V)
  obtain ⟨f, hf⟩ : P N := Nat.findGreatest_spec (le_card h₀) ⟨f₀, h₀⟩
  have hcov : ∀ v, ∃ t < N, f t = v := by
    intro v
    by_contra hv
    push Not at hv
    obtain ⟨g, hg⟩ := grow hirr htot hstrong hf (v := v) (fun t ht h' => hv t ht h')
    exact Nat.findGreatest_is_greatest (Nat.lt_succ_self N) (le_card hg) ⟨g, hg⟩
  have hN : N = Fintype.card V := by
    refine le_antisymm (le_card hf) ?_
    calc Fintype.card V = (Finset.univ : Finset V).card := Finset.card_univ.symm
      _ ≤ ((Finset.range N).image f).card := Finset.card_le_card fun v _ => by
          obtain ⟨t, ht, rfl⟩ := hcov v
          exact Finset.mem_image_of_mem f (Finset.mem_range.2 ht)
      _ ≤ (Finset.range N).card := Finset.card_image_le
      _ = N := Finset.card_range N
  rw [← hN]
  exact ⟨f, hf.2.1, hf.2.2.1, hf.2.2.2, hcov⟩

end GraphClassics.Camion
