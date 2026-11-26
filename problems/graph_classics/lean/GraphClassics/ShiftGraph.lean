import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Nat.Find

/-!
# The shift graph: triangle-free with chromatic number `⌈log₂ n⌉`

The shift graph on `[n]` has the pairs `i < j` as vertices, with `(i, j)` adjacent to `(j, k)`
(Erdős–Hajnal 1968). It has no triangle, and it is `c`-colourable exactly when `n ≤ 2^c`, so its
chromatic number is `⌈log₂ n⌉`: a classical triangle-free graph of large chromatic number.

* `GraphClassics.ShiftGraph.cliqueFree_three`: no triangle.
* `GraphClassics.ShiftGraph.le_of_colorable`: a proper `c`-colouring forces `n ≤ 2^c`.
* `GraphClassics.ShiftGraph.colorable_of_le`: if `n ≤ 2^c` there is one (colour `(i, j)` by the
  highest bit where `i` and `j` differ).
* `GraphClassics.ShiftGraph.colorable_iff`: both.
* `GraphClassics.ShiftGraph.eight_example`, `eight_control`: the shift graph on `[8]` is
  3-colourable but not 2-colourable.

## Proof

Lower bound: let `S i` be the set of colours on the pairs `(i, j)`, `j > i`. For `i < j` the colour
of `(i, j)` lies in `S i` but not in `S j`, since `(i, j)` is adjacent to every `(j, k)`. So
`i ↦ S i` is injective into the subsets of the `c` colours.
Upper bound: if `t` is the largest `t` with `⌊i / 2^t⌋ ≠ ⌊j / 2^t⌋` and `i < j`, then
`⌊i / 2^t⌋` is even and `⌊j / 2^t⌋` is odd; for adjacent `(i, j)`, `(j, k)` with the same `t`,
`⌊j / 2^t⌋` would be both.
-/

open Finset

namespace GraphClassics.ShiftGraph

/-- The vertices: pairs `i < j` in `Fin n`. -/
abbrev V (n : ℕ) := {p : Fin n × Fin n // p.1 < p.2}

/-- The shift graph. -/
def shift (n : ℕ) : SimpleGraph (V n) where
  Adj p q := p.1.2 = q.1.1 ∨ q.1.2 = p.1.1
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun p h => by
    have := p.2
    rcases h with h | h <;> rw [h] at this <;> exact lt_irrefl _ this⟩

instance (n : ℕ) : DecidableRel (shift n).Adj := fun p q => by
  unfold shift; infer_instance

/-- The shift graph has no triangle. -/
theorem cliqueFree_three (n : ℕ) : (shift n).CliqueFree 3 := by
  intro s hs
  obtain ⟨a, b, c, hab, hac, hbc, -⟩ := SimpleGraph.is3Clique_iff.mp hs
  have ha := a.2; have hb := b.2; have hc := c.2
  simp only [shift, Fin.ext_iff, Fin.lt_def] at hab hac hbc ha hb hc
  omega

/-- **Lower bound.** A proper `c`-colouring of the shift graph on `[n]` forces `n ≤ 2^c`. -/
theorem le_of_colorable {n c : ℕ} (h : (shift n).Colorable c) : n ≤ 2 ^ c := by
  classical
  obtain ⟨C⟩ := h
  let S : Fin n → Finset (Fin c) := fun i =>
    (univ.filter fun p : V n => p.1.1 = i).image C
  have key : ∀ i j : Fin n, i < j → S i ≠ S j := by
    intro i j hij hS
    have hmem : C ⟨(i, j), hij⟩ ∈ S i := mem_image_of_mem _ (by simp)
    rw [hS] at hmem
    obtain ⟨q, hq, hqc⟩ := mem_image.mp hmem
    have hq1 : q.1.1 = j := (mem_filter.mp hq).2
    exact C.valid (show (shift n).Adj ⟨(i, j), hij⟩ q from Or.inl hq1.symm) hqc.symm
  have hinj : Function.Injective S := by
    intro i j hij
    rcases lt_trichotomy i j with h | h | h
    · exact absurd hij (key i j h)
    · exact h
    · exact absurd hij.symm (key j i h)
  have := Fintype.card_le_of_injective S hinj
  simpa [Fintype.card_finset] using this

/-- The highest scale at which `i` and `j` differ. -/
def scale (c i j : ℕ) : ℕ := Nat.findGreatest (fun t => i / 2 ^ t ≠ j / 2 ^ t) c

theorem scale_spec {c i j : ℕ} (hij : i < j) (hj : j < 2 ^ c) :
    scale c i j < c ∧ i / 2 ^ scale c i j ≠ j / 2 ^ scale c i j ∧
      i / 2 ^ scale c i j / 2 = j / 2 ^ scale c i j / 2 := by
  have h0 : i / 2 ^ 0 ≠ j / 2 ^ 0 := by simp; omega
  have hspec := Nat.findGreatest_spec (P := fun t => i / 2 ^ t ≠ j / 2 ^ t) (Nat.zero_le c) h0
  have hc : ¬ (i / 2 ^ c ≠ j / 2 ^ c) := by
    rw [Nat.div_eq_of_lt (hij.trans hj), Nat.div_eq_of_lt hj]; simp
  have hle := Nat.findGreatest_le (P := fun t => i / 2 ^ t ≠ j / 2 ^ t) c
  have hlt : scale c i j < c := by
    refine lt_of_le_of_ne hle fun e => hc ?_
    have := hspec; simp only [scale] at e; rw [e] at this; exact this
  refine ⟨hlt, hspec, ?_⟩
  have hnot := Nat.findGreatest_is_greatest (P := fun t => i / 2 ^ t ≠ j / 2 ^ t)
    (Nat.lt_succ_self _) hlt
  simp only [not_not] at hnot
  rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, ← pow_succ]
  exact hnot

theorem parity {c i j : ℕ} (hij : i < j) (hj : j < 2 ^ c) :
    i / 2 ^ scale c i j % 2 = 0 ∧ j / 2 ^ scale c i j % 2 = 1 := by
  obtain ⟨-, hne, hhalf⟩ := scale_spec hij hj
  have hmono : i / 2 ^ scale c i j ≤ j / 2 ^ scale c i j := Nat.div_le_div_right hij.le
  omega

/-- **Upper bound.** If `n ≤ 2^c` the shift graph on `[n]` is `c`-colourable. -/
theorem colorable_of_le {n c : ℕ} (h : n ≤ 2 ^ c) : (shift n).Colorable c := by
  refine ⟨SimpleGraph.Coloring.mk
    (fun p => ⟨scale c p.1.1 p.1.2, (scale_spec p.2 (lt_of_lt_of_le p.1.2.2 h)).1⟩) ?_⟩
  rintro p q hpq e
  simp only [Fin.mk.injEq] at e
  rcases hpq with hpq | hpq
  · have h1 := parity p.2 (lt_of_lt_of_le p.1.2.2 h)
    have h2 := parity q.2 (lt_of_lt_of_le q.1.2.2 h)
    rw [e, hpq] at h1
    omega
  · have h1 := parity q.2 (lt_of_lt_of_le q.1.2.2 h)
    have h2 := parity p.2 (lt_of_lt_of_le p.1.2.2 h)
    rw [← e, hpq] at h1
    omega

/-- **Erdős–Hajnal.** The shift graph on `[n]` is `c`-colourable iff `n ≤ 2^c`. -/
theorem colorable_iff (n c : ℕ) : (shift n).Colorable c ↔ n ≤ 2 ^ c :=
  ⟨le_of_colorable, colorable_of_le⟩

/-- Example: the shift graph on `[8]` is 3-colourable. -/
theorem eight_example : (shift 8).Colorable 3 := colorable_of_le (by decide)

/-- Control: the shift graph on `[8]` is not 2-colourable, so the bound `n ≤ 2^c` is tight. -/
theorem eight_control : ¬ (shift 8).Colorable 2 := fun h => absurd (le_of_colorable h) (by decide)

end GraphClassics.ShiftGraph
