import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Combinatorics.SimpleGraph.Finite

/-!
# The Nordhaus–Gaddum upper bounds

For a graph `G` on `n` vertices (Nordhaus–Gaddum 1956):

* `SimpleGraph.chromaticNumber_add_chromaticNumber_compl_le`: `χ(G) + χ(Gᶜ) ≤ n + 1`.
* `SimpleGraph.card_le_chromaticNumber_mul_chromaticNumber_compl`: `n ≤ χ(G) · χ(Gᶜ)`.

(The remaining two inequalities, `χ(G) · χ(Gᶜ) ≤ ((n + 1) / 2)²` and `2 √n ≤ χ(G) + χ(Gᶜ)`, follow
from these by AM–GM and are not formalized here.)

## Proof

Sum bound: add the vertices one at a time, keeping colourings of `G` and of `Gᶜ` on the vertices
so far with `a` and `b` colours, `a + b ≤ #S + 1`. A new vertex `v` has `d` neighbours in `G` and
`#S - d` in `Gᶜ` among the old vertices. If `a + b ≤ #S`, give `v` a new colour in both. Otherwise
`a + b = #S + 1`, so `d < a` or `#S - d < b`; on that side `v` reuses a free colour and on the
other it gets a new one.

Product bound: `v ↦ (c₁ v, c₂ v)` is injective, since two vertices with the same pair are
adjacent neither in `G` nor in `Gᶜ`.
-/

set_option linter.unusedSectionVars false

namespace GraphClassics.NordhausGaddum

open Finset SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `f` is a proper colouring of `H` on `S` with colours `< a`. -/
def ProperOn (H : SimpleGraph V) (S : Finset V) (a : ℕ) (f : V → ℕ) : Prop :=
  (∀ x ∈ S, f x < a) ∧ ∀ x ∈ S, ∀ y ∈ S, H.Adj x y → f x ≠ f y

lemma properOn_insert_new {H : SimpleGraph V} {S : Finset V} {a : ℕ} {f : V → ℕ}
    (hf : ProperOn H S a f) (v : V) : ProperOn H (insert v S) (a + 1) (Function.update f v a) := by
  have hS : ∀ y ∈ insert v S, y ≠ v → y ∈ S := fun y hy hyv => (mem_insert.mp hy).resolve_left hyv
  refine ⟨fun x hx => ?_, fun x hx y hy hxy => ?_⟩
  · by_cases hxv : x = v
    · subst hxv; simp
    · rw [Function.update_of_ne hxv]; exact (hf.1 x (hS x hx hxv)).trans (Nat.lt_succ_self _)
  by_cases hxv : x = v <;> by_cases hyv : y = v
  · subst hxv; subst hyv; exact absurd hxy (H.loopless.irrefl _)
  · subst hxv
    rw [Function.update_self, Function.update_of_ne hyv]
    exact (hf.1 y (hS y hy hyv)).ne'
  · subst hyv
    rw [Function.update_self, Function.update_of_ne hxv]
    exact (hf.1 x (hS x hx hxv)).ne
  · rw [Function.update_of_ne hxv, Function.update_of_ne hyv]
    exact hf.2 x (hS x hx hxv) y (hS y hy hyv) hxy

lemma properOn_insert_old {H : SimpleGraph V} [DecidableRel H.Adj] {S : Finset V} {a : ℕ}
    {f : V → ℕ} (hf : ProperOn H S a f) {v : V} (hd : #(S.filter (H.Adj v)) < a) :
    ∃ f', ProperOn H (insert v S) a f' := by
  have hS : ∀ y ∈ insert v S, y ≠ v → y ∈ S := fun y hy hyv => (mem_insert.mp hy).resolve_left hyv
  obtain ⟨c, hca, hc⟩ : ∃ c < a, c ∉ (S.filter (H.Adj v)).image f := by
    by_contra! hall
    have := card_le_card (fun c hc => hall c (mem_range.mp hc) : range a ⊆ _)
    rw [card_range] at this
    exact absurd (this.trans card_image_le) (not_le.mpr hd)
  have hcy : ∀ y ∈ S, H.Adj v y → c ≠ f y := fun y hy hvy hcy =>
    hc (mem_image.mpr ⟨y, mem_filter.mpr ⟨hy, hvy⟩, hcy.symm⟩)
  refine ⟨Function.update f v c, fun x hx => ?_, fun x hx y hy hxy => ?_⟩
  · by_cases hxv : x = v
    · subst hxv; simpa using hca
    · rw [Function.update_of_ne hxv]; exact hf.1 x (hS x hx hxv)
  by_cases hxv : x = v <;> by_cases hyv : y = v
  · subst hxv; subst hyv; exact absurd hxy (H.loopless.irrefl _)
  · subst hxv
    rw [Function.update_self, Function.update_of_ne hyv]
    exact hcy y (hS y hy hyv) hxy
  · subst hyv
    rw [Function.update_self, Function.update_of_ne hxv]
    exact (hcy x (hS x hx hxv) hxy.symm).symm
  · rw [Function.update_of_ne hxv, Function.update_of_ne hyv]
    exact hf.2 x (hS x hx hxv) y (hS y hy hyv) hxy

lemma exists_sum_le (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    ∃ a b : ℕ, ∃ f g : V → ℕ, a + b ≤ #S + 1 ∧ ProperOn G S a f ∧ ProperOn Gᶜ S b g := by
  induction S using Finset.induction_on with
  | empty =>
    exact ⟨0, 0, fun _ => 0, fun _ => 0, by simp, ⟨by simp, by simp⟩, ⟨by simp, by simp⟩⟩
  | @insert v S hv ih =>
    obtain ⟨a, b, f, g, hab, hf, hg⟩ := ih
    rw [card_insert_of_notMem hv]
    by_cases h : a + b ≤ #S
    · exact ⟨a + 1, b + 1, _, _, by omega, properOn_insert_new hf v, properOn_insert_new hg v⟩
    have hc : S.filter (Gᶜ.Adj v) = S.filter (fun w => ¬ G.Adj v w) :=
      filter_congr fun w hw => by
        rw [compl_adj]
        exact ⟨fun h => h.2, fun h => ⟨fun e => hv (e ▸ hw), h⟩⟩
    have hsplit : #(S.filter (G.Adj v)) + #(S.filter (Gᶜ.Adj v)) = #S := by
      rw [hc, card_filter_add_card_filter_not]
    by_cases hd : #(S.filter (G.Adj v)) < a
    · obtain ⟨f', hf'⟩ := properOn_insert_old hf hd
      exact ⟨a, b + 1, f', _, by omega, hf', properOn_insert_new hg v⟩
    · have hd' : #(S.filter (Gᶜ.Adj v)) < b := by omega
      obtain ⟨g', hg'⟩ := properOn_insert_old hg hd'
      exact ⟨a + 1, b, _, g', by omega, properOn_insert_new hf v, hg'⟩

lemma colorable_of_properOn {H : SimpleGraph V} {a : ℕ} {f : V → ℕ}
    (hf : ProperOn H univ a f) : H.Colorable a :=
  ⟨Coloring.mk (fun x => ⟨f x, hf.1 x (mem_univ _)⟩) fun {x y} h e =>
    hf.2 x (mem_univ _) y (mem_univ _) h (congrArg Fin.val e)⟩

end GraphClassics.NordhausGaddum

open GraphClassics.NordhausGaddum Finset in
/-- **Nordhaus–Gaddum**, sum form: `χ(G) + χ(Gᶜ) ≤ n + 1`. -/
theorem SimpleGraph.chromaticNumber_add_chromaticNumber_compl_le {V : Type*} [Fintype V]
    (G : SimpleGraph V) : G.chromaticNumber + Gᶜ.chromaticNumber ≤ Fintype.card V + 1 := by
  classical
  obtain ⟨a, b, f, g, hab, hf, hg⟩ := exists_sum_le G univ
  rw [card_univ] at hab
  calc G.chromaticNumber + Gᶜ.chromaticNumber ≤ a + b :=
        add_le_add (colorable_of_properOn hf).chromaticNumber_le
          (colorable_of_properOn hg).chromaticNumber_le
    _ ≤ Fintype.card V + 1 := by exact_mod_cast hab

/-- **Nordhaus–Gaddum**, product form: `n ≤ χ(G) · χ(Gᶜ)`, for colourings with any numbers of
colours. -/
theorem SimpleGraph.card_le_mul_of_colorable_of_colorable_compl {V : Type*} [Fintype V]
    (G : SimpleGraph V) {a b : ℕ} (ha : G.Colorable a) (hb : Gᶜ.Colorable b) :
    Fintype.card V ≤ a * b := by
  obtain ⟨c₁⟩ := ha
  obtain ⟨c₂⟩ := hb
  have hinj : Function.Injective fun v => (c₁ v, c₂ v) := by
    intro v w h
    simp only [Prod.mk.injEq] at h
    by_contra hvw
    by_cases hadj : G.Adj v w
    · exact c₁.valid hadj h.1
    · exact c₂.valid (by rw [compl_adj]; exact ⟨hvw, hadj⟩) h.2
  simpa using Fintype.card_le_of_injective _ hinj

/-- **Nordhaus–Gaddum**, product form for chromatic numbers: `n ≤ χ(G) · χ(Gᶜ)`. -/
theorem SimpleGraph.card_le_chromaticNumber_mul_chromaticNumber_compl {V : Type*} [Fintype V]
    (G : SimpleGraph V) :
    (Fintype.card V : ℕ∞) ≤ G.chromaticNumber * Gᶜ.chromaticNumber := by
  have h1 := G.colorable_chromaticNumber_of_fintype
  have h2 := Gᶜ.colorable_chromaticNumber_of_fintype
  have e1 : (G.chromaticNumber.toNat : ℕ∞) = G.chromaticNumber :=
    ENat.natCast_toNat (G.chromaticNumber_ne_top_iff_exists.mpr ⟨_, h1⟩)
  have e2 : (Gᶜ.chromaticNumber.toNat : ℕ∞) = Gᶜ.chromaticNumber :=
    ENat.natCast_toNat (Gᶜ.chromaticNumber_ne_top_iff_exists.mpr ⟨_, h2⟩)
  rw [← e1, ← e2]
  exact_mod_cast G.card_le_mul_of_colorable_of_colorable_compl h1 h2
