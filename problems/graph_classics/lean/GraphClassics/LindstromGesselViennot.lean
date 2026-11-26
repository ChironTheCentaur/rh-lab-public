import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Finset.Max
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Data.Fin.VecNotation

/-!
# The Lindström–Gessel–Viennot lemma

Let `E` be a relation on the vertices `Fin n`, read as directed edges, and count the paths
`a = x₀ → x₁ → ⋯ → x_m = b` with `x₀ < x₁ < ⋯ < x_m` (all paths, when the vertices are numbered
in a topological order of an acyclic digraph). For sources `a₁, …, a_k` and sinks
`b₁, …, b_k`, with `M_{ij}` the number of paths from `a_i` to `b_j`,

  `det M = ∑_σ sign σ · #{vertex-disjoint path systems (P₁, …, P_k), P_i : a_i → b_{σ(i)}}`

(Lindström 1973, Gessel–Viennot 1985).

An increasing path is determined by its vertex set, so a path is encoded as a finset:
`IsPath E a b S` says `S` contains `a` and `b`, lies between them, and every `x ∈ S` below `b`
has an `E`-edge to the next element of `S`.

* `GraphClassics.LGV.isPath_swap`: exchanging the parts above a common vertex `v` of a path
  `a → b` and a path `c → d` gives a path `a → d`.
* `GraphClassics.LGV.lgv`: the lemma.
* `GraphClassics.LGV.det_eq_card`: if only the identity admits disjoint systems, `det M` counts
  them.
* `GraphClassics.LGV.example_square`, `sign_control`: in the digraph `0, 1 → 2, 3` the matrix is
  all ones (determinant `0`), and there are disjoint systems for both permutations; so the
  unsigned count (`2`) is not the determinant.

## Proof

Expand the determinant: `det M = ∑_σ sign σ · #(path systems for σ)`. On the systems that are not
vertex-disjoint, take the least vertex `v` lying on two paths, the least index `i` and the next
index `j` of paths through `v`, and exchange the parts of `P_i` and `P_j` above `v`. Nothing at or
below `v` changes, so the same `(v, i, j)` is chosen again and the exchange is an involution; it
composes `σ` with the transposition `(i j)` and so reverses the sign.
-/

open Finset Equiv

namespace GraphClassics.LGV

set_option linter.unusedSectionVars false

variable {n : ℕ} (E : Fin n → Fin n → Prop) [DecidableRel E]

/-- `S` is the vertex set of an increasing `E`-path from `a` to `b`. -/
def IsPath (a b : Fin n) (S : Finset (Fin n)) : Prop :=
  a ∈ S ∧ b ∈ S ∧ (∀ x ∈ S, a ≤ x ∧ x ≤ b) ∧
    ∀ x ∈ S, x < b → ∃ y ∈ S, x < y ∧ E x y ∧ ∀ z ∈ S, x < z → y ≤ z

instance (a b : Fin n) (S : Finset (Fin n)) : Decidable (IsPath E a b S) := by
  unfold IsPath; infer_instance

/-- The increasing paths from `a` to `b`. -/
def paths (a b : Fin n) : Finset (Finset (Fin n)) := univ.filter (IsPath E a b)

variable {E}

/-- **Tail exchange.** If `v` lies on a path `a → b` with vertex set `S` and on a path `c → d`
with vertex set `T`, then `S` up to `v` followed by `T` after `v` is a path `a → d`. -/
theorem isPath_swap {a b c d v : Fin n} {S T : Finset (Fin n)} (hS : IsPath E a b S)
    (hT : IsPath E c d T) (hvS : v ∈ S) (hvT : v ∈ T) :
    IsPath E a d (S.filter (· ≤ v) ∪ T.filter (v < ·)) := by
  obtain ⟨haS, hbS, hSb, hSs⟩ := hS
  obtain ⟨hcT, hdT, hTb, hTs⟩ := hT
  have hav := (hSb v hvS).1
  have hvb := (hSb v hvS).2
  have hvd := (hTb v hvT).2
  refine ⟨mem_union_left _ (mem_filter.mpr ⟨haS, hav⟩), ?_, ?_, ?_⟩
  · rcases hvd.lt_or_eq with h | h
    · exact mem_union_right _ (mem_filter.mpr ⟨hdT, h⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨h ▸ hvS, h ▸ le_rfl⟩)
  · intro x hx
    rcases mem_union.mp hx with hx | hx
    · rw [mem_filter] at hx
      exact ⟨(hSb x hx.1).1, hx.2.trans hvd⟩
    · rw [mem_filter] at hx
      exact ⟨hav.trans hx.2.le, (hTb x hx.1).2⟩
  · intro x hx hxd
    rcases mem_union.mp hx with hx | hx
    · rw [mem_filter] at hx
      rcases hx.2.lt_or_eq with hxv | hxv
      · obtain ⟨y, hy, hxy, hE, hmin⟩ := hSs x hx.1 (hxv.trans_le hvb)
        have hyv : y ≤ v := hmin v hvS hxv
        refine ⟨y, mem_union_left _ (mem_filter.mpr ⟨hy, hyv⟩), hxy, hE, fun z hz hxz => ?_⟩
        rcases mem_union.mp hz with hz | hz
        · exact hmin z (mem_filter.mp hz).1 hxz
        · exact hyv.trans (mem_filter.mp hz).2.le
      · subst hxv
        obtain ⟨y, hy, hxy, hE, hmin⟩ := hTs x hvT hxd
        refine ⟨y, mem_union_right _ (mem_filter.mpr ⟨hy, hxy⟩), hxy, hE, fun z hz hxz => ?_⟩
        rcases mem_union.mp hz with hz | hz
        · exact absurd (mem_filter.mp hz).2 (not_le.mpr hxz)
        · exact hmin z (mem_filter.mp hz).1 hxz
    · rw [mem_filter] at hx
      obtain ⟨y, hy, hxy, hE, hmin⟩ := hTs x hx.1 hxd
      refine ⟨y, mem_union_right _ (mem_filter.mpr ⟨hy, hx.2.trans hxy⟩), hxy, hE,
        fun z hz hxz => ?_⟩
      rcases mem_union.mp hz with hz | hz
      · exact absurd ((mem_filter.mp hz).2.trans_lt hx.2) (not_lt.mpr hxz.le)
      · exact hmin z (mem_filter.mp hz).1 hxz

variable {k : ℕ}

/-- Exchange the parts of `P i` and `P j` above `v`. -/
def swapTails (P : Fin k → Finset (Fin n)) (i j : Fin k) (v : Fin n) : Fin k → Finset (Fin n) :=
  fun l => if l = i then (P i).filter (· ≤ v) ∪ (P j).filter (v < ·)
    else if l = j then (P j).filter (· ≤ v) ∪ (P i).filter (v < ·) else P l

/-- Nothing at or below `v` changes. -/
theorem mem_swapTails {P : Fin k → Finset (Fin n)} {i j : Fin k} {v w : Fin n} (hij : i ≠ j)
    (hw : w ≤ v) (l : Fin k) : w ∈ swapTails P i j v l ↔ w ∈ P l := by
  unfold swapTails
  by_cases hi : l = i
  · subst hi; simp [hw, not_lt.mpr hw]
  · by_cases hj : l = j
    · subst hj; simp [hi, hw, not_lt.mpr hw]
    · simp [hi, hj]

theorem swapTails_swapTails {P : Fin k → Finset (Fin n)} {i j : Fin k} {v : Fin n}
    (hij : i ≠ j) : swapTails (swapTails P i j v) i j v = P := by
  funext l
  unfold swapTails
  by_cases hi : l = i
  · subst hi
    simp only [ite_true, hij.symm, ite_false]
    ext w; simp only [mem_union, mem_filter]
    rcases le_or_gt w v with hw | hw
    · simp [hw, not_lt.mpr hw]
    · simp [hw, not_le.mpr hw]
  · by_cases hj : l = j
    · subst hj
      simp only [hi, ite_false, ite_true, hij]
      ext w; simp only [mem_union, mem_filter]
      rcases le_or_gt w v with hw | hw
      · simp [hw, not_lt.mpr hw]
      · simp [hw, not_le.mpr hw]
    · simp [hi, hj]

/-- `(v, i, j)` is the exchange pivot of `P`: `v` is the least vertex on two paths, `i` the least
and `j` the next index of a path through `v`. -/
def IsPivot (P : Fin k → Finset (Fin n)) (v : Fin n) (i j : Fin k) : Prop :=
  i < j ∧ v ∈ P i ∧ v ∈ P j ∧ (∀ l, l < j → l ≠ i → v ∉ P l) ∧
    ∀ w, w < v → ∀ l l', w ∈ P l → w ∈ P l' → l = l'

/-- `P` has no two paths sharing a vertex. -/
def Disj (P : Fin k → Finset (Fin n)) : Prop := ∀ l l', l ≠ l' → Disjoint (P l) (P l')

instance (P : Fin k → Finset (Fin n)) : Decidable (Disj P) := by unfold Disj; infer_instance

theorem exists_pivot {P : Fin k → Finset (Fin n)} (h : ¬ Disj P) : ∃ v i j, IsPivot P v i j := by
  classical
  set Sh := univ.filter fun w : Fin n => ∃ l l', l ≠ l' ∧ w ∈ P l ∧ w ∈ P l'
  have hSh : Sh.Nonempty := by
    simp only [Disj, not_forall, Finset.not_disjoint_iff] at h
    obtain ⟨l, l', hll', w, hw, hw'⟩ := h
    exact ⟨w, mem_filter.mpr ⟨mem_univ _, l, l', hll', hw, hw'⟩⟩
  set v := Sh.min' hSh
  have hv : v ∈ Sh := min'_mem _ _
  obtain ⟨l₀, l₀', hl₀, hv₀, hv₀'⟩ := (mem_filter.mp hv).2
  set L := univ.filter fun l => v ∈ P l
  have hL : L.Nonempty := ⟨l₀, mem_filter.mpr ⟨mem_univ _, hv₀⟩⟩
  set i := L.min' hL
  have hi : i ∈ L := min'_mem _ _
  have hL' : (L.erase i).Nonempty := by
    by_cases h0 : l₀ = i
    · exact ⟨l₀', mem_erase.mpr ⟨fun h => hl₀ (h0.trans h.symm), mem_filter.mpr ⟨mem_univ _, hv₀'⟩⟩⟩
    · exact ⟨l₀, mem_erase.mpr ⟨h0, mem_filter.mpr ⟨mem_univ _, hv₀⟩⟩⟩
  set j := (L.erase i).min' hL'
  have hj : j ∈ L.erase i := min'_mem _ _
  refine ⟨v, i, j, ?_, (mem_filter.mp hi).2, (mem_filter.mp (mem_of_mem_erase hj)).2, ?_, ?_⟩
  · exact lt_of_le_of_ne (L.min'_le _ (mem_of_mem_erase hj)) (ne_of_mem_erase hj).symm
  · intro l hlj hli hvl
    have hlL : l ∈ L.erase i := mem_erase.mpr ⟨hli, mem_filter.mpr ⟨mem_univ _, hvl⟩⟩
    exact absurd ((L.erase i).min'_le _ hlL) (not_le.mpr hlj)
  · intro w hwv l l' hw hw'
    by_contra hll'
    have : w ∈ Sh := mem_filter.mpr ⟨mem_univ _, l, l', hll', hw, hw'⟩
    exact absurd (Sh.min'_le _ this) (not_le.mpr hwv)

theorem pivot_unique {P : Fin k → Finset (Fin n)} {v i j v' i' j'}
    (h : IsPivot P v i j) (h' : IsPivot P v' i' j') : v = v' ∧ i = i' ∧ j = j' := by
  obtain ⟨hij, hvi, hvj, hmid, hmin⟩ := h
  obtain ⟨hij', hvi', hvj', hmid', hmin'⟩ := h'
  have hvv : v = v' := by
    rcases lt_trichotomy v v' with hlt | heq | hgt
    · exact absurd (hmin' v hlt i j hvi hvj) hij.ne
    · exact heq
    · exact absurd (hmin v' hgt i' j' hvi' hvj') hij'.ne
  subst hvv
  have hii : i = i' := by
    rcases lt_trichotomy i i' with hlt | heq | hgt
    · exact absurd hvi (hmid' i (hlt.trans hij') hlt.ne)
    · exact heq
    · exact absurd hvi' (hmid i' (hgt.trans hij) hgt.ne)
  subst hii
  refine ⟨rfl, rfl, ?_⟩
  rcases lt_trichotomy j j' with hlt | heq | hgt
  · exact absurd hvj (hmid' j hlt hij.ne')
  · exact heq
  · exact absurd hvj' (hmid j' hgt hij'.ne')

theorem isPivot_swapTails {P : Fin k → Finset (Fin n)} {v i j} (h : IsPivot P v i j) :
    IsPivot (swapTails P i j v) v i j := by
  have hij : i ≠ j := h.1.ne
  obtain ⟨hlt, hvi, hvj, hmid, hmin⟩ := h
  refine ⟨hlt, (mem_swapTails hij le_rfl i).mpr hvi, (mem_swapTails hij le_rfl j).mpr hvj,
    fun l hl hli hv => hmid l hl hli ((mem_swapTails hij le_rfl l).mp hv), fun w hw l l' h1 h2 => ?_⟩
  exact hmin w hw l l' ((mem_swapTails hij hw.le l).mp h1) ((mem_swapTails hij hw.le l').mp h2)

theorem not_disj_of_isPivot {P : Fin k → Finset (Fin n)} {v i j} (h : IsPivot P v i j) :
    ¬ Disj P := fun hd =>
  Finset.disjoint_left.mp (hd i j h.1.ne) h.2.1 h.2.2.1

/-- The path systems for `σ`. -/
def systems (a b : Fin k → Fin n) (σ : Perm (Fin k)) : Finset (Fin k → Finset (Fin n)) :=
  Fintype.piFinset fun i => paths E (a i) (b (σ i))

theorem swapTails_mem_systems {a b : Fin k → Fin n} {σ : Perm (Fin k)}
    {P : Fin k → Finset (Fin n)} (hP : P ∈ systems (E := E) a b σ) {v i j} (h : IsPivot P v i j) :
    swapTails P i j v ∈ systems (E := E) a b (σ * swap i j) := by
  have hij : i ≠ j := h.1.ne
  simp only [systems, Fintype.mem_piFinset, paths, mem_filter, mem_univ, true_and] at hP ⊢
  intro l
  unfold swapTails
  by_cases hi : l = i
  · subst hi
    simp only [ite_true, Perm.mul_apply, swap_apply_left]
    exact isPath_swap (hP l) (hP j) h.2.1 h.2.2.1
  · by_cases hj : l = j
    · subst hj
      simp only [hi, ite_false, ite_true, Perm.mul_apply, swap_apply_right]
      exact isPath_swap (hP l) (hP i) h.2.2.1 h.2.1
    · simp only [hi, hj, ite_false, Perm.mul_apply, swap_apply_of_ne_of_ne hi hj]
      exact hP l

/-- The exchange pivot, when there is one. -/
noncomputable def piv (P : Fin k → Finset (Fin n)) : Option (Fin n × Fin k × Fin k) :=
  open Classical in
  if h : ∃ t : Fin n × Fin k × Fin k, IsPivot P t.1 t.2.1 t.2.2 then some h.choose else none

theorem piv_eq {P : Fin k → Finset (Fin n)} {v i j} (h : IsPivot P v i j) :
    piv P = some (v, i, j) := by
  have hex : ∃ t : Fin n × Fin k × Fin k, IsPivot P t.1 t.2.1 t.2.2 := ⟨(v, i, j), h⟩
  unfold piv
  split_ifs
  obtain ⟨h1, h2, h3⟩ := pivot_unique hex.choose_spec h
  exact congrArg some (Prod.ext h1 (Prod.ext h2 h3))

/-- The sign-reversing involution on path systems with a shared vertex. -/
noncomputable def flip (x : Σ _ : Perm (Fin k), Fin k → Finset (Fin n)) :
    Σ _ : Perm (Fin k), Fin k → Finset (Fin n) :=
  match piv x.2 with
  | some t => ⟨x.1 * swap t.2.1 t.2.2, swapTails x.2 t.2.1 t.2.2 t.1⟩
  | none => x

theorem flip_eq {σ : Perm (Fin k)} {P : Fin k → Finset (Fin n)} {v i j} (h : IsPivot P v i j) :
    flip ⟨σ, P⟩ = ⟨σ * swap i j, swapTails P i j v⟩ := by
  unfold flip
  simp only [piv_eq h]

/-- **Lindström–Gessel–Viennot.** -/
theorem lgv (a b : Fin k → Fin n) :
    (Matrix.of fun i j => (#(paths E (a i) (b j)) : ℤ)).det =
      ∑ σ : Perm (Fin k), (Perm.sign σ : ℤ) * #((systems (E := E) a b σ).filter Disj) := by
  classical
  rw [← Matrix.det_transpose, Matrix.det_apply']
  -- expand each product as a count of systems
  have hprod : ∀ σ : Perm (Fin k), ∏ i, (Matrix.of fun i j => (#(paths E (a i) (b j)) : ℤ)).transpose (σ i) i
      = #(systems (E := E) a b σ) := by
    intro σ
    simp only [Matrix.transpose_apply, Matrix.of_apply, systems, Fintype.card_piFinset,
      Nat.cast_prod]
  simp only [hprod, Int.cast_id]
  -- split each system set into disjoint and non-disjoint ones
  have hsplit : ∀ σ : Perm (Fin k), ((Perm.sign σ : ℤ) * #(systems (E := E) a b σ))
      = (Perm.sign σ : ℤ) * #((systems (E := E) a b σ).filter Disj)
        + ∑ _P ∈ (systems (E := E) a b σ).filter (fun P => ¬ Disj P), (Perm.sign σ : ℤ) := by
    intro σ
    rw [sum_const, nsmul_eq_mul, ← card_filter_add_card_filter_not (p := Disj)]
    push_cast; ring
  simp only [hsplit, sum_add_distrib]
  suffices h0 : ∑ σ : Perm (Fin k),
      ∑ _P ∈ (systems (E := E) a b σ).filter (fun P => ¬ Disj P), (Perm.sign σ : ℤ) = 0 by
    rw [h0, add_zero]
  refine Eq.trans (sum_sigma univ (fun σ : Perm (Fin k) =>
    (systems (E := E) a b σ).filter (fun P => ¬ Disj P))
    (fun x => (Perm.sign x.1 : ℤ))).symm ?_
  set Ω := univ.sigma fun σ : Perm (Fin k) => (systems (E := E) a b σ).filter (fun P => ¬ Disj P)
  have hpiv : ∀ x ∈ Ω, ∃ v i j, IsPivot x.2 v i j := fun x hx =>
    exists_pivot (mem_filter.mp (mem_sigma.mp hx).2).2
  refine sum_involution (fun x _ => flip x) ?_ ?_ ?_ ?_
  · intro x hx
    obtain ⟨v, i, j, hp⟩ := hpiv x hx
    rw [flip_eq hp]
    simp only [Perm.sign_mul, Perm.sign_swap hp.1.ne, Units.val_mul, Units.val_neg, Units.val_one]
    ring
  · intro x hx hne heq
    obtain ⟨v, i, j, hp⟩ := hpiv x hx
    rw [flip_eq hp] at heq
    have h1 := congrArg (fun y : (Σ _ : Perm (Fin k), Fin k → Finset (Fin n)) =>
      (Perm.sign y.1 : ℤ)) heq
    simp only [Perm.sign_mul, Perm.sign_swap hp.1.ne, Units.val_mul, Units.val_neg,
      Units.val_one] at h1
    apply hne
    linarith
  · intro x hx
    obtain ⟨v, i, j, hp⟩ := hpiv x hx
    rw [flip_eq hp]
    obtain ⟨_, hx2⟩ := mem_sigma.mp hx
    rw [mem_filter] at hx2
    exact mem_sigma.mpr ⟨mem_univ _, mem_filter.mpr ⟨swapTails_mem_systems hx2.1 hp,
      not_disj_of_isPivot (isPivot_swapTails hp)⟩⟩
  · intro x hx
    obtain ⟨v, i, j, hp⟩ := hpiv x hx
    rcases x with ⟨σ, P⟩
    simp only at hp
    rw [flip_eq hp, flip_eq (P := swapTails P i j v) (σ := σ * swap i j) (isPivot_swapTails hp)]
    simp only [mul_assoc, swap_mul_self, mul_one, swapTails_swapTails hp.1.ne]

/-- If only the identity admits vertex-disjoint systems, `det M` counts them. -/
theorem det_eq_card (a b : Fin k → Fin n)
    (h : ∀ σ : Perm (Fin k), σ ≠ 1 → (systems (E := E) a b σ).filter Disj = ∅) :
    (Matrix.of fun i j => (#(paths E (a i) (b j)) : ℤ)).det =
      #((systems (E := E) a b 1).filter Disj) := by
  rw [lgv, sum_eq_single (1 : Perm (Fin k))]
  · simp
  · intro σ _ hσ; rw [h σ hσ]; simp
  · intro h1; exact absurd (mem_univ _) h1

/-- The digraph with edges `0 → 2, 0 → 3, 1 → 2, 1 → 3`. -/
def sq4 : Fin 4 → Fin 4 → Prop := fun u v => u.val < 2 ∧ 2 ≤ v.val

instance : DecidableRel sq4 := fun u v => by unfold sq4; infer_instance

/-- Non-vacuity: for sources `0, 1` and sinks `2, 3` every entry of `M` is `1`, and each of the
two permutations has exactly one vertex-disjoint system; the signed count is `1 - 1 = 0`. -/
theorem example_square :
    (∀ i j : Fin 2, #(paths sq4 (![0, 1] i) (![2, 3] j)) = 1) ∧
    #((systems (E := sq4) ![0, 1] ![2, 3] 1).filter Disj) = 1 ∧
    #((systems (E := sq4) ![0, 1] ![2, 3] (swap 0 1)).filter Disj) = 1 := by
  decide +kernel

/-- Control: the sign is needed; the determinant (`0`) is not the unsigned number of
vertex-disjoint systems (`2`). -/
theorem sign_control :
    (Matrix.of fun i j : Fin 2 => (#(paths sq4 (![0, 1] i) (![2, 3] j)) : ℤ)).det ≠
      ∑ σ : Perm (Fin 2), (#((systems (E := sq4) ![0, 1] ![2, 3] σ).filter Disj) : ℤ) := by
  have h := example_square
  have hs : (∑ σ : Perm (Fin 2), #((systems (E := sq4) ![0, 1] ![2, 3] σ).filter Disj)) = 2 := by
    decide +kernel
  rw [← Nat.cast_sum, hs, Matrix.det_fin_two]
  simp only [Matrix.of_apply, h.1]
  norm_num

end GraphClassics.LGV
