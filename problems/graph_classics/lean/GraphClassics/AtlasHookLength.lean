/- rh-lab attribution notice: this file contains text from another repository.
* definitions and the statement of `sytCount_mul_prod_hookLength`, verbatim: from facebookresearch/atlas-lean (https://github.com/facebookresearch/atlas-lean), commit 5e526a1dd744fe262b3de56823352171328f275d,
  files `WantedExt/Combinatorics/YoungTableaux/HookLengthWanted.lean`, `MathlibExt/Combinatorics/SymmetricFunctionsYoungTableaux.lean`, `MathlibExt/Combinatorics/YoungTableaux/HookLength.lean`.
  Copyright (c) Meta Platforms, Inc. and affiliates. Licensed under atlas-lean's LICENSE, the Apache License, Version 2.0; see NOTICE at the repository root.
Everything else in this file is rh-lab's own (Apache-2.0). -/
import GraphClassics.HookLength
import Mathlib.SetTheory.Cardinal.Finite

/-!
# The atlas-lean statement of the hook length formula

`facebookresearch/atlas-lean` (commit `5e526a1dd744`) states the Frame–Robinson–Thrall hook length formula as the
`theorem_wanted MathlibExt.Combinatorics.YoungTableaux.HookLengthWanted.sytCount_mul_prod_hookLength`
(`WantedExt/Combinatorics/YoungTableaux/HookLengthWanted.lean`), over the definitions `SkewShape`,
`SkewSemistandardYoungTableau`, `SkewStandardYoungTableau` (`MathlibExt/Combinatorics/SymmetricFunctionsYoungTableaux.lean`)
and `straightShape`, `hookLength`, `sytCount` (`MathlibExt/Combinatorics/YoungTableaux/HookLength.lean`).

Those six definitions are copied below **verbatim** (only the namespace differs; `audit/atlas_hook_defs.py` checks the
copy), and `sytCount_mul_prod_hookLength` is proved from `GraphClassics.HookLength.hook_length_formula` through an
explicit equivalence between atlas' standard tableaux of straight shape and `GraphClassics.HookLength.SYT`.
This is a private comparator adapter: nothing is submitted anywhere.

Incumbent: TauCeti `TauCeti/Combinatorics/Young/HookLength/Formula.lean`, `standardCount_mul_prod_hookLength`
(Lean 4, same statement over its own tableau type), found by GitHub code search 2026-11-26.
-/

namespace GraphClassics.AtlasHookLength

structure SkewShape where
  outer : YoungDiagram
  inner : YoungDiagram
  inner_le_outer : inner ≤ outer

structure SkewSemistandardYoungTableau (s : SkewShape) where
  entry : ℕ → ℕ → ℕ
  pos : ∀ {i j : ℕ}, (i, j) ∈ s.outer → (i, j) ∉ s.inner →
    0 < entry i j
  row_weak : ∀ {i j1 j2 : ℕ}, j1 < j2 →
    (i, j1) ∈ s.outer → (i, j1) ∉ s.inner →
    (i, j2) ∈ s.outer → (i, j2) ∉ s.inner →
    entry i j1 ≤ entry i j2
  col_strict : ∀ {i1 i2 j : ℕ}, i1 < i2 →
    (i1, j) ∈ s.outer → (i1, j) ∉ s.inner →
    (i2, j) ∈ s.outer → (i2, j) ∉ s.inner →
    entry i1 j < entry i2 j
  zeros : ∀ {i j : ℕ}, ¬ ((i, j) ∈ s.outer ∧ (i, j) ∉ s.inner) →
    entry i j = 0

structure SkewStandardYoungTableau (s : SkewShape) extends
    SkewSemistandardYoungTableau s where
  bijOn : Set.BijOn (fun c : ℕ × ℕ => entry c.1 c.2)
    ↑(s.outer.cells \ s.inner.cells)
    (Set.Icc 1 (s.outer.cells \ s.inner.cells).card)

def straightShape (μ : YoungDiagram) : SkewShape := ⟨μ, ⊥, bot_le⟩

def hookLength (μ : YoungDiagram) (c : ℕ × ℕ) : ℕ :=
  μ.rowLen c.1 - c.2 + (μ.colLen c.2 - c.1) - 1

noncomputable def sytCount (μ : YoungDiagram) : ℕ :=
  Nat.card (SkewStandardYoungTableau (straightShape μ))

/-! ### The equivalence with `GraphClassics.HookLength.SYT` -/

open GraphClassics.HookLength

variable {μ : YoungDiagram}

theorem SkewStandardYoungTableau.ext' {s : SkewShape} {T T' : SkewStandardYoungTableau s}
    (h : T.entry = T'.entry) : T = T' := by
  obtain ⟨⟨e, _, _, _, _⟩, _⟩ := T
  obtain ⟨⟨e', _, _, _, _⟩, _⟩ := T'
  cases h
  rfl

lemma straight_cells (μ : YoungDiagram) :
    (straightShape μ).outer.cells \ (straightShape μ).inner.cells = μ.cells := by
  simp [straightShape]

lemma not_mem_inner (μ : YoungDiagram) (c : ℕ × ℕ) : c ∉ (straightShape μ).inner := by
  simp [straightShape]

/-- Entry function of the atlas tableau attached to one of ours: `T x + 1` on cells, `0` off them. -/
def entryOf (T : SYT μ) (i j : ℕ) : ℕ :=
  if h : (i, j) ∈ μ.cells then (T.1 ⟨(i, j), h⟩ : ℕ) + 1 else 0

lemma entryOf_of_mem (T : SYT μ) {c : ℕ × ℕ} (h : c ∈ μ.cells) :
    entryOf T c.1 c.2 = (T.1 ⟨c, h⟩ : ℕ) + 1 := by
  simp [entryOf, h]

/-- Ours to atlas. -/
def toAtlas (T : SYT μ) : SkewStandardYoungTableau (straightShape μ) where
  entry := entryOf T
  pos := fun {i j} h _ => by
    have h' : (i, j) ∈ μ.cells := by simpa [straightShape] using h
    simp [entryOf, h']
  row_weak := fun {i j1 j2} hlt h1 _ h2 _ => by
    have h1' : (i, j1) ∈ μ.cells := by simpa [straightShape] using h1
    have h2' : (i, j2) ∈ μ.cells := by simpa [straightShape] using h2
    have := T.2.2.1 ⟨(i, j1), h1'⟩ ⟨(i, j2), h2'⟩ rfl hlt
    simp only [entryOf, h1', h2', dite_eq_left]
    have : (T.1 ⟨(i, j1), h1'⟩ : ℕ) < T.1 ⟨(i, j2), h2'⟩ := this
    omega
  col_strict := fun {i1 i2 j} hlt h1 _ h2 _ => by
    have h1' : (i1, j) ∈ μ.cells := by simpa [straightShape] using h1
    have h2' : (i2, j) ∈ μ.cells := by simpa [straightShape] using h2
    have := T.2.2.2 ⟨(i1, j), h1'⟩ ⟨(i2, j), h2'⟩ rfl hlt
    simp only [entryOf, h1', h2', dite_eq_left]
    have : (T.1 ⟨(i1, j), h1'⟩ : ℕ) < T.1 ⟨(i2, j), h2'⟩ := this
    omega
  zeros := fun {i j} h => by
    have h' : (i, j) ∉ μ.cells := fun hm =>
      h ⟨by simpa [straightShape] using hm, not_mem_inner μ _⟩
    simp [entryOf, h']
  bijOn := by
    rw [straight_cells]
    refine ⟨fun c hc => ?_, fun c hc c' hc' he => ?_, fun n hn => ?_⟩
    · have hc : c ∈ μ.cells := hc
      simp only [entryOf_of_mem T hc, Set.mem_Icc]
      have := (T.1 ⟨c, hc⟩).isLt
      have hcard : μ.cells.card = μ.card := rfl
      omega
    · have hc : c ∈ μ.cells := hc
      have hc' : c' ∈ μ.cells := hc'
      simp only [entryOf_of_mem T hc, entryOf_of_mem T hc'] at he
      have : T.1 ⟨c, hc⟩ = T.1 ⟨c', hc'⟩ := Fin.ext (by omega)
      exact congrArg Subtype.val (T.2.1.1 this)
    · have hn : 1 ≤ n ∧ n ≤ μ.cells.card := hn
      obtain ⟨⟨c, hc⟩, hx⟩ := T.2.1.2 ⟨n - 1, by have : μ.cells.card = μ.card := rfl; omega⟩
      refine ⟨c, hc, ?_⟩
      have hv : (T.1 ⟨c, hc⟩ : ℕ) = n - 1 := congrArg Fin.val hx
      show entryOf T c.1 c.2 = n
      rw [entryOf_of_mem T hc, hv]
      omega

lemma entry_mem_Icc (A : SkewStandardYoungTableau (straightShape μ)) {c : ℕ × ℕ} (hc : c ∈ μ.cells) :
    1 ≤ A.entry c.1 c.2 ∧ A.entry c.1 c.2 ≤ μ.card := by
  have := A.bijOn.mapsTo (show c ∈ (↑((straightShape μ).outer.cells \ (straightShape μ).inner.cells) :
    Set (ℕ × ℕ)) by rw [straight_cells]; exact hc)
  rw [straight_cells] at this
  exact this

lemma entry_injOn (A : SkewStandardYoungTableau (straightShape μ)) {c c' : ℕ × ℕ} (hc : c ∈ μ.cells)
    (hc' : c' ∈ μ.cells) (h : A.entry c.1 c.2 = A.entry c'.1 c'.2) : c = c' :=
  A.bijOn.injOn (show c ∈ (↑((straightShape μ).outer.cells \ (straightShape μ).inner.cells) :
    Set (ℕ × ℕ)) by rw [straight_cells]; exact hc)
    (show c' ∈ (↑((straightShape μ).outer.cells \ (straightShape μ).inner.cells) :
    Set (ℕ × ℕ)) by rw [straight_cells]; exact hc') h

/-- Atlas to ours: subtract one. -/
def fromAtlas (A : SkewStandardYoungTableau (straightShape μ)) : SYT μ :=
  ⟨fun x => ⟨A.entry x.1.1 x.1.2 - 1, by have := entry_mem_Icc A x.2; omega⟩, by
    have hout : ∀ x : μ.cells, x.1 ∈ (straightShape μ).outer := fun x => by
      simp [straightShape]
    refine ⟨⟨fun x y hxy => ?_, fun n => ?_⟩, fun x y hr hlt => ?_, fun x y hc hlt => ?_⟩
    · have hx := entry_mem_Icc A x.2
      have hy := entry_mem_Icc A y.2
      have := congrArg Fin.val hxy
      simp only at this
      exact Subtype.ext (entry_injOn A x.2 y.2 (by omega))
    · have hs := A.bijOn.surjOn (show n.1 + 1 ∈ Set.Icc 1
        ((straightShape μ).outer.cells \ (straightShape μ).inner.cells).card by
          rw [straight_cells]; exact ⟨by omega, by have := n.isLt; have : μ.cells.card = μ.card := rfl; omega⟩)
      obtain ⟨c, hc, he⟩ := hs
      rw [Finset.mem_coe, straight_cells] at hc
      refine ⟨⟨c, hc⟩, Fin.ext ?_⟩
      simp only at he ⊢
      omega
    · have hx := entry_mem_Icc A x.2
      have hy := entry_mem_Icc A y.2
      obtain ⟨⟨a, b⟩, hxm⟩ := x
      obtain ⟨⟨a', b'⟩, hym⟩ := y
      simp only at hr hlt
      subst hr
      have hle := A.row_weak hlt (hout ⟨_, hxm⟩) (not_mem_inner μ _) (hout ⟨_, hym⟩) (not_mem_inner μ _)
      have hne : A.entry a b ≠ A.entry a b' := fun h => by
        have := entry_injOn A hxm hym h
        simp at this
        omega
      show A.entry a b - 1 < A.entry a b' - 1
      simp only at hx hy
      omega
    · have hx := entry_mem_Icc A x.2
      have hy := entry_mem_Icc A y.2
      obtain ⟨⟨a, b⟩, hxm⟩ := x
      obtain ⟨⟨a', b'⟩, hym⟩ := y
      simp only at hc hlt
      subst hc
      have := A.col_strict hlt (hout ⟨_, hxm⟩) (not_mem_inner μ _) (hout ⟨_, hym⟩) (not_mem_inner μ _)
      show A.entry a b - 1 < A.entry a' b - 1
      simp only at hx hy
      omega⟩

/-- Atlas' standard tableaux of straight shape `μ` are in bijection with `GraphClassics.HookLength.SYT μ`. -/
def equivSYT (μ : YoungDiagram) : SkewStandardYoungTableau (straightShape μ) ≃ SYT μ where
  toFun := fromAtlas
  invFun := toAtlas
  left_inv A := by
    apply SkewStandardYoungTableau.ext'
    funext i j
    show entryOf (fromAtlas A) i j = A.entry i j
    by_cases h : (i, j) ∈ μ.cells
    · have := entry_mem_Icc A h
      simp only [entryOf, h, dite_eq_left, fromAtlas]
      simp only at this
      omega
    · simp only [entryOf, h, dite_eq_right, not_false_eq_true]
      exact (A.zeros fun hh => h (by simpa [straightShape] using hh.1)).symm
  right_inv T := by
    apply Subtype.ext
    funext x
    apply Fin.ext
    show entryOf T x.1.1 x.1.2 - 1 = (T.1 x : ℕ)
    rw [entryOf_of_mem T x.2]
    simp

theorem sytCount_eq_numSYT (μ : YoungDiagram) : sytCount μ = numSYT μ := by
  rw [sytCount, numSYT, Nat.card_congr (equivSYT μ), Nat.card_eq_fintype_card]

theorem hookLength_eq_hook (μ : YoungDiagram) (c : ℕ × ℕ) : hookLength μ c = hook μ c := rfl

/-- **atlas-lean `HookLengthWanted.sytCount_mul_prod_hookLength`**, on the verbatim definitions above. -/
theorem sytCount_mul_prod_hookLength (μ : YoungDiagram) :
    sytCount μ * ∏ c ∈ μ.cells, hookLength μ c = μ.card.factorial := by
  rw [sytCount_eq_numSYT]
  exact hook_length_formula μ

end GraphClassics.AtlasHookLength
