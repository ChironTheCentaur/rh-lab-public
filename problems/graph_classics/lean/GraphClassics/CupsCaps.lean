import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Order.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fin.VecNotation

/-!
# The Erdős–Szekeres cups-caps theorem

**Erdős–Szekeres (1935)**: among more than `C(k + l − 4, k − 2)` points in the plane, ordered by
their `x`-coordinates and with no three collinear, there are `k` forming a cup (slopes of
consecutive points increasing) or `l` forming a cap (slopes decreasing).

* `GraphClassics.CupsCaps.cups_caps`: the combinatorial core, for any linearly ordered set and any
  ternary relation `conv`. A cup is an increasing list whose consecutive triples `a < b < c` satisfy
  `conv a b c`; a cap is one whose consecutive triples fail it (listed from right to left).
* `GraphClassics.CupsCaps.erdos_szekeres_cups_caps`: the plane version, for points `p 0, …, p (N-1)`
  with coordinates in a linearly ordered commutative ring, slopes compared by cross-multiplication
  (`slopeLt`, `slopeGt`, which are slope comparisons when the `x`-coordinates increase with the
  index) and no three collinear.
* `GraphClassics.CupsCaps.three_example`: any 3 points in general position give a 3-cup or a 3-cap.
* `GraphClassics.CupsCaps.six_control`: six integer points in general position with no 4-cup and no
  4-cap, so `C(4, 2) = 6` cannot be lowered at `k = l = 4`.

## Proof

Induction on `k + l`, with `C(k + l − 4, k − 2) = C(k + l − 5, k − 3) + C(k + l − 5, k − 2)`. Let `L`
be the points of `T` that start a `(k − 1)`-cup in `T`. If `T \ L` is larger than the first term,
it has an `l`-cap (a `(k − 1)`-cup in it would start outside `L`). Otherwise `L` is larger than the
second term, so it has a `k`-cup or an `(l − 1)`-cap ending at some `p ∈ L`. Then `p` also starts a
`(k − 1)`-cup `p, r, …`; with `q` the point before `p` on the cap, the triple `q, p, r` either
extends the cup on the left or the cap on the right.
-/

open Finset

namespace GraphClassics.CupsCaps

variable {α : Type*} [LinearOrder α]

/-- Every consecutive triple `a, b, c` of the list satisfies `P a b c`. -/
def Tri (P : α → α → α → Prop) : List α → Prop
  | a :: b :: c :: l => P a b c ∧ Tri P (b :: c :: l)
  | _ => True

/-- A cup: an increasing list whose consecutive triples satisfy `conv`. -/
def IsCup (conv : α → α → α → Prop) (l : List α) : Prop :=
  l.Pairwise (· < ·) ∧ Tri conv l

/-- A cap, listed from right to left: a decreasing list whose consecutive triples `c > b > a`
fail `conv a b c`. -/
def IsCap (conv : α → α → α → Prop) (l : List α) : Prop :=
  l.Pairwise (· > ·) ∧ Tri (fun c b a => ¬ conv a b c) l

omit [LinearOrder α] in
theorem tri_mono {R : α → α → Prop} {P Q : α → α → α → Prop}
    (h : ∀ a b c, R a b → R b c → P a b c → Q a b c) :
    ∀ l : List α, l.Pairwise R → Tri P l → Tri Q l
  | a :: b :: c :: l, hR, hP => by
    have hR1 := List.pairwise_cons.mp hR
    have hR2 := List.pairwise_cons.mp hR1.2
    exact ⟨h a b c (hR1.1 b List.mem_cons_self) (hR2.1 c List.mem_cons_self) hP.1,
      tri_mono h (b :: c :: l) hR1.2 hP.2⟩
  | [], _, _ => trivial
  | [_], _, _ => trivial
  | [_, _], _, _ => trivial

/-- **The cups-caps theorem**, combinatorial form. -/
theorem cups_caps (conv : α → α → α → Prop) (k l : ℕ) (hk : 2 ≤ k) (hl : 2 ≤ l) (T : Finset α)
    (hT : (k + l - 4).choose (k - 2) < #T) :
    (∃ c, IsCup conv c ∧ c.length = k ∧ ∀ x ∈ c, x ∈ T) ∨
      (∃ c, IsCap conv c ∧ c.length = l ∧ ∀ x ∈ c, x ∈ T) := by
  classical
  have two : 1 < #T → ∃ a ∈ T, ∃ b ∈ T, a < b := by
    intro h
    obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.mp h
    rcases lt_or_gt_of_ne hab with h | h
    · exact ⟨a, ha, b, hb, h⟩
    · exact ⟨b, hb, a, ha, h⟩
  by_cases hk2 : k = 2
  · subst hk2
    obtain ⟨a, ha, b, hb, hab⟩ := two (by simpa using hT)
    refine Or.inl ⟨[a, b], ⟨by simp [hab], trivial⟩, rfl, ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro x (rfl | rfl) <;> assumption
  by_cases hl2 : l = 2
  · subst hl2
    obtain ⟨a, ha, b, hb, hab⟩ := two (by simpa using hT)
    refine Or.inr ⟨[b, a], ⟨by simp [hab], trivial⟩, rfl, ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro x (rfl | rfl) <;> assumption
  set L := T.filter fun p => ∃ c, IsCup conv (p :: c) ∧ c.length = k - 2 ∧ ∀ x ∈ p :: c, x ∈ T
  have hpascal : (k + l - 4).choose (k - 2) =
      (k - 1 + l - 4).choose (k - 1 - 2) + (k + (l - 1) - 4).choose (k - 2) := by
    rw [show k + l - 4 = (k + l - 5) + 1 by omega, show k - 2 = (k - 3) + 1 by omega,
      Nat.choose_succ_succ', show k - 1 + l - 4 = k + l - 5 by omega,
      show k - 1 - 2 = k - 3 by omega, show k + (l - 1) - 4 = k + l - 5 by omega]
  have hLT : L ⊆ T := filter_subset _ _
  by_cases hbig : (k - 1 + l - 4).choose (k - 1 - 2) < #(T \ L)
  · rcases cups_caps conv (k - 1) l (by omega) hl (T \ L) hbig with
      ⟨c, hc, hlen, hmem⟩ | ⟨c, hc, hlen, hmem⟩
    · exfalso
      obtain ⟨p, c', rfl⟩ : ∃ p c', c = p :: c' := by
        cases c with
        | nil => simp at hlen; omega
        | cons p c' => exact ⟨p, c', rfl⟩
      have hp := mem_sdiff.mp (hmem p List.mem_cons_self)
      exact hp.2 (mem_filter.mpr ⟨hp.1, c', hc, by simp at hlen; omega,
        fun x hx => (mem_sdiff.mp (hmem x hx)).1⟩)
    · exact Or.inr ⟨c, hc, hlen, fun x hx => (mem_sdiff.mp (hmem x hx)).1⟩
  · have hL : (k + (l - 1) - 4).choose (k - 2) < #L := by
      have := card_sdiff_of_subset hLT
      omega
    rcases cups_caps conv k (l - 1) hk (by omega) L hL with
      ⟨c, hc, hlen, hmem⟩ | ⟨c, hc, hlen, hmem⟩
    · exact Or.inl ⟨c, hc, hlen, fun x hx => hLT (hmem x hx)⟩
    · obtain ⟨p, q, rest, rfl⟩ : ∃ p q rest, c = p :: q :: rest := by
        match c, hlen with
        | p :: q :: rest, _ => exact ⟨p, q, rest, rfl⟩
        | [], h => simp at h; omega
        | [_], h => simp at h; omega
      obtain ⟨-, d, hd, hdlen, hdmem⟩ := mem_filter.mp (hmem p List.mem_cons_self)
      obtain ⟨r, rest', rfl⟩ : ∃ r rest', d = r :: rest' := by
        cases d with
        | nil => simp at hdlen; omega
        | cons r rest' => exact ⟨r, rest', rfl⟩
      have hc1 := List.pairwise_cons.mp hc.1
      have hd1 := List.pairwise_cons.mp hd.1
      have hqp : q < p := hc1.1 q List.mem_cons_self
      have hpr : p < r := hd1.1 r List.mem_cons_self
      by_cases hcv : conv q p r
      · refine Or.inl ⟨q :: p :: r :: rest', ⟨?_, hcv, hd.2⟩, ?_, ?_⟩
        · refine List.pairwise_cons.mpr ⟨fun x hx => ?_, hd.1⟩
          rcases List.mem_cons.mp hx with rfl | hx
          · exact hqp
          · exact hqp.trans (hd1.1 x hx)
        · simp at hdlen ⊢; omega
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hx
          · exact hLT (hmem x (by simp))
          · exact hdmem x hx
      · refine Or.inr ⟨r :: p :: q :: rest, ⟨?_, hcv, hc.2⟩, ?_, ?_⟩
        · refine List.pairwise_cons.mpr ⟨fun x hx => ?_, hc.1⟩
          rcases List.mem_cons.mp hx with rfl | hx
          · exact hpr
          · exact (hc1.1 x hx).trans hpr
        · simp at hlen ⊢; omega
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hx
          · exact hdmem x (by simp)
          · exact hLT (hmem x hx)
termination_by k + l

section Plane

variable {K : Type*} [CommRing K] [LinearOrder K]

/-- `slope(a, b) < slope(b, c)`, cleared of denominators (for `a.x < b.x < c.x`). -/
def slopeLt (a b c : K × K) : Prop := (b.2 - a.2) * (c.1 - b.1) < (c.2 - b.2) * (b.1 - a.1)

/-- `slope(a, b) > slope(b, c)`, cleared of denominators (for `a.x < b.x < c.x`). -/
def slopeGt (a b c : K × K) : Prop := (c.2 - b.2) * (b.1 - a.1) < (b.2 - a.2) * (c.1 - b.1)

/-- **Erdős–Szekeres (1935), cups and caps.** Among more than `C(k + l − 4, k − 2)` points
`p 0, …, p (N − 1)` with no three collinear there are `k` (in index order) with increasing
consecutive slopes or `l` with decreasing consecutive slopes. -/
theorem erdos_szekeres_cups_caps {N k l : ℕ} (p : Fin N → K × K) (hk : 2 ≤ k) (hl : 2 ≤ l)
    (hgen : ∀ i j m : Fin N, i < j → j < m →
      ((p j).2 - (p i).2) * ((p m).1 - (p j).1) ≠ ((p m).2 - (p j).2) * ((p j).1 - (p i).1))
    (hN : (k + l - 4).choose (k - 2) < N) :
    (∃ c : List (Fin N), c.Pairwise (· < ·) ∧ Tri (fun i j m => slopeLt (p i) (p j) (p m)) c ∧
      c.length = k) ∨
    (∃ c : List (Fin N), c.Pairwise (· > ·) ∧ Tri (fun m j i => slopeGt (p i) (p j) (p m)) c ∧
      c.length = l) := by
  rcases cups_caps (fun i j m => slopeLt (p i) (p j) (p m)) k l hk hl univ (by simpa using hN) with
    ⟨c, hc, hlen, -⟩ | ⟨c, hc, hlen, -⟩
  · exact Or.inl ⟨c, hc.1, hc.2, hlen⟩
  · refine Or.inr ⟨c, hc.1, tri_mono (fun m j i hmj hji h => ?_) c hc.1 hc.2, hlen⟩
    simp only [slopeLt, not_lt] at h
    exact lt_of_le_of_ne h (Ne.symm (hgen i j m hji hmj))

end Plane

/-- Example: any three points in general position form a 3-cup or a 3-cap
(`C(2, 1) = 2 < 3`). -/
theorem three_example (p : Fin 3 → ℤ × ℤ)
    (hgen : ∀ i j m : Fin 3, i < j → j < m →
      ((p j).2 - (p i).2) * ((p m).1 - (p j).1) ≠ ((p m).2 - (p j).2) * ((p j).1 - (p i).1)) :
    (∃ c : List (Fin 3), c.Pairwise (· < ·) ∧ Tri (fun i j m => slopeLt (p i) (p j) (p m)) c ∧
      c.length = 3) ∨
    (∃ c : List (Fin 3), c.Pairwise (· > ·) ∧ Tri (fun m j i => slopeGt (p i) (p j) (p m)) c ∧
      c.length = 3) :=
  erdos_szekeres_cups_caps p (by decide) (by decide) hgen (by decide)

/-- The six points `(x, y)`, `x = 0, …, 5`, with `y = 0, −1, −4, −1, −3, −4`. -/
def six : Fin 6 → ℤ × ℤ := fun i => (i, ![0, -1, -4, -1, -3, -4] i)

/-- Control: the bound is tight at `k = l = 4`. The six points `six` are in general position and
have no 4-cup and no 4-cap, while `C(4, 2) = 6`. -/
theorem six_control :
    (∀ i j m : Fin 6, i < j → j < m → ((six j).2 - (six i).2) * ((six m).1 - (six j).1) ≠
      ((six m).2 - (six j).2) * ((six j).1 - (six i).1)) ∧
    (¬ ∃ c : List (Fin 6), c.Pairwise (· < ·) ∧
      Tri (fun i j m => slopeLt (six i) (six j) (six m)) c ∧ c.length = 4) ∧
    (¬ ∃ c : List (Fin 6), c.Pairwise (· > ·) ∧
      Tri (fun m j i => slopeGt (six i) (six j) (six m)) c ∧ c.length = 4) := by
  refine ⟨by unfold six; decide +kernel, ?_, ?_⟩
  · rintro ⟨c, hc, ht, hlen⟩
    match c, hc, ht, hlen with
    | [a, b, d, e], hc, ht, _ =>
      simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq] at hc
      have key : ∀ a b d e : Fin 6, a < b → b < d → d < e →
          ¬ (slopeLt (six a) (six b) (six d) ∧ slopeLt (six b) (six d) (six e)) := by
        unfold slopeLt six; decide +kernel
      exact key a b d e hc.1.1 hc.2.1.1 hc.2.2.1 ⟨ht.1, ht.2.1⟩
  · rintro ⟨c, hc, ht, hlen⟩
    match c, hc, ht, hlen with
    | [a, b, d, e], hc, ht, _ =>
      simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq] at hc
      have key : ∀ a b d e : Fin 6, a > b → b > d → d > e →
          ¬ (slopeGt (six d) (six b) (six a) ∧ slopeGt (six e) (six d) (six b)) := by
        unfold slopeGt six; decide +kernel
      exact key a b d e hc.1.1 hc.2.1.1 hc.2.2.1 ⟨ht.1, ht.2.1⟩

end GraphClassics.CupsCaps
