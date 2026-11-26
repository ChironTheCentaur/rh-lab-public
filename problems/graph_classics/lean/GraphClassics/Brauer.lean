import Mathlib.Combinatorics.HalesJewett
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Push

/-!
# Brauer's theorem on progressions with their difference

For every finite colouring of `ℕ` and every `k` there are `a, d > 0` such that
`a, a + d, …, a + k d` and `d` all have one colour (Brauer 1928). It strengthens the theorem of
van der Waerden, and `k = 1` gives Schur's theorem (`a`, `d`, `a + d`).

* `GraphClassics.Brauer.vdW`: van der Waerden's theorem with a bound, read off Mathlib's
  Hales–Jewett theorem (`Combinatorics.Line.exists_mono_in_high_dimension`). Mathlib states only
  the unbounded form (`Combinatorics.exists_mono_homothetic_copy`) and lists the finitary version
  as a TODO in `Mathlib/Combinatorics/HalesJewett.lean`.
* `GraphClassics.Brauer.brauer_fin`, `brauer_bounded`: the bounded form, for `Fin r` colours and
  for any finite colour type.
* `GraphClassics.Brauer.brauer`: the theorem.
* `GraphClassics.Brauer.parity_example`: `2, 4, 6, 8` with difference `2` under parity.
* `GraphClassics.Brauer.id_control`: with infinitely many colours (the identity colouring) there
  is no configuration even for `k = 1`.

## Proof

Induction on the number `r + 1` of colours, with the bounded statement. Let `M₀` serve for `r`
colours and `N = max M₀ 1`. Van der Waerden gives a monochromatic progression
`A, A + D, …, A + (k + 1) N D` of colour `c`. If some `j D` with `1 ≤ j ≤ N` has colour `c`,
take `a = A`, `d = j D`. Otherwise `j ↦ χ (j D)` on `[1, N]` avoids `c`, so it is an `r`-colouring;
a configuration `a', d'` for it gives `a = a' D`, `d = d' D`.

The bound in `vdW` is the dimension of the Hales–Jewett cube times `L`: a monochromatic
combinatorial line in `{0, …, L}^ι` sums to a progression `b + s · #{moving coordinates}`, all
of whose terms are at most `|ι| · L`.
-/

open Finset

namespace GraphClassics.Brauer

/-- **Van der Waerden's theorem, finite form**, from Mathlib's Hales–Jewett theorem: for `L` and
a finite colour set there is `W` such that every colouring of `ℕ` has a monochromatic
progression `b, b + a, …, b + L a` with `a > 0` inside `[0, W]`. -/
theorem vdW (κ : Type) [Finite κ] (L : ℕ) :
    ∃ W, ∀ C : ℕ → κ, ∃ a b, 0 < a ∧ b + L * a ≤ W ∧ ∀ s ≤ L, C (b + s * a) = C b := by
  classical
  obtain ⟨ι, _, hι⟩ := Combinatorics.Line.exists_mono_in_high_dimension (Fin (L + 1)) κ
  refine ⟨Fintype.card ι * L, fun C => ?_⟩
  obtain ⟨l, c, hl⟩ := hι fun v => C (∑ i, (v i : ℕ))
  set s := univ.filter fun i => l.idxFun i = none
  set b := ∑ i ∈ sᶜ, (((l.idxFun i).getD 0 : Fin (L + 1)) : ℕ)
  have key : ∀ x : Fin (L + 1), ∑ i, (l x i : ℕ) = b + x * #s := by
    intro x
    rw [← sum_add_sum_compl s, add_comm]
    congr 1
    · refine sum_congr rfl fun i hi => ?_
      obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.mp (mem_filter.not.mp (mem_compl.mp hi) ∘
        fun h => ⟨mem_univ _, h⟩)
      simp [hy]
    · rw [sum_congr rfl fun i hi => show (l x i : ℕ) = x by
        simp [(mem_filter.mp hi).2]]
      simp [mul_comm]
  have hpos : 0 < #s := card_pos.mpr ⟨l.proper.choose, mem_filter.mpr ⟨mem_univ _,
    l.proper.choose_spec⟩⟩
  have hC : ∀ x : Fin (L + 1), C (b + x * #s) = c := fun x => by rw [← key]; exact hl x
  refine ⟨#s, b, hpos, ?_, fun t ht => ?_⟩
  · have h := key (Fin.last L)
    simp only [Fin.val_last] at h
    rw [← h]
    calc ∑ i, (l (Fin.last L) i : ℕ) ≤ ∑ _i : ι, L :=
          sum_le_sum fun i _ => Nat.lt_succ_iff.mp (l (Fin.last L) i).2
      _ = Fintype.card ι * L := by simp
  · have h1 := hC ⟨t, by omega⟩
    have h0 := hC 0
    rw [Fin.val_zero, Nat.zero_mul, Nat.add_zero] at h0
    exact h1.trans h0.symm

variable {κ : Type*}

/-- A Brauer configuration of length `k` in `[1, M]`: `a > 0`, `d > 0`, and the progression
`a, a + d, …, a + k d` has the colour of its difference `d`. -/
def IsBrauer (χ : ℕ → κ) (k M a d : ℕ) : Prop :=
  0 < a ∧ 0 < d ∧ a + k * d ≤ M ∧ d ≤ M ∧ ∀ i ≤ k, χ (a + i * d) = χ d

/-- **Brauer's theorem** for `r` colours, finite form, by induction on `r`. -/
theorem brauer_fin (k : ℕ) : ∀ r : ℕ, ∃ M, ∀ χ : ℕ → Fin r, ∃ a d, IsBrauer χ k M a d
  | 0 => ⟨0, fun χ => (χ 0).elim0⟩
  | r + 1 => by
    obtain ⟨M₀, hM₀⟩ := brauer_fin k r
    set N := max M₀ 1
    obtain ⟨W, hW⟩ := vdW (Fin (r + 1)) ((k + 1) * N)
    refine ⟨W + 1, fun χ => ?_⟩
    obtain ⟨D, b, hD, hbW, hmono⟩ := hW fun n => χ (n + 1)
    have hAP : ∀ s ≤ (k + 1) * N, χ (b + 1 + s * D) = χ (b + 1) := fun s hs => by
      have := hmono s hs
      rwa [show b + s * D + 1 = b + 1 + s * D by ring] at this
    have hND : N * D ≤ (k + 1) * N * D :=
      Nat.mul_le_mul_right D (Nat.le_mul_of_pos_left N (Nat.succ_pos k))
    by_cases hcase : ∃ j, 1 ≤ j ∧ j ≤ N ∧ χ (j * D) = χ (b + 1)
    · obtain ⟨j, hj1, hjN, hj⟩ := hcase
      have hjD : j * D ≤ N * D := Nat.mul_le_mul_right D hjN
      have hkj : k * (j * D) ≤ (k + 1) * N * D := by
        rw [← Nat.mul_assoc]
        exact Nat.mul_le_mul_right D (Nat.mul_le_mul (Nat.le_succ k) hjN)
      refine ⟨b + 1, j * D, by omega, Nat.mul_pos (by omega) hD, by omega, by omega,
        fun i hi => ?_⟩
      have hij : i * j ≤ (k + 1) * N := Nat.mul_le_mul (by omega) hjN
      rw [hj, ← Nat.mul_assoc]
      exact hAP _ hij
    · push Not at hcase
      set cl : ℕ → ℕ := fun j => min (max j 1) N
      have hcl : ∀ j, 1 ≤ cl j ∧ cl j ≤ N := fun j => by simp only [cl]; omega
      have hcl_id : ∀ j, 1 ≤ j → j ≤ N → cl j = j := fun j h1 h2 => by simp only [cl]; omega
      let χ' : ℕ → Fin r := fun j => (finSuccAboveEquiv (χ (b + 1))).symm
        ⟨χ (cl j * D), hcase _ (hcl j).1 (hcl j).2⟩
      obtain ⟨a, d, ha, hd, hakd, hdM, hmono'⟩ := hM₀ χ'
      have hM₀N : M₀ ≤ N := le_max_left _ _
      have hbound : (a + k * d) * D ≤ (k + 1) * N * D :=
        (Nat.mul_le_mul_right D (hakd.trans hM₀N)).trans hND
      have hdbound : d * D ≤ (k + 1) * N * D :=
        (Nat.mul_le_mul_right D (hdM.trans hM₀N)).trans hND
      refine ⟨a * D, d * D, Nat.mul_pos ha hD, Nat.mul_pos hd hD, ?_, by omega, fun i hi => ?_⟩
      · rw [show a * D + k * (d * D) = (a + k * d) * D by ring]; omega
      · have h := hmono' i hi
        simp only [χ', EmbeddingLike.apply_eq_iff_eq, Subtype.mk.injEq] at h
        have hikd : i * d ≤ k * d := Nat.mul_le_mul_right d hi
        rw [hcl_id _ (by omega) (by omega), hcl_id _ hd (by omega)] at h
        rw [show a * D + i * (d * D) = (a + i * d) * D by ring]
        exact h

/-- **Brauer's theorem** (1928), finite form: for `k` and a finite colour set there is `M` such
that every colouring of `ℕ` has `a, d > 0` with `a, a + d, …, a + k d` and `d` all of one colour,
inside `[1, M]`. -/
theorem brauer_bounded [Finite κ] (k : ℕ) : ∃ M, ∀ χ : ℕ → κ, ∃ a d, IsBrauer χ k M a d := by
  obtain ⟨r, ⟨e⟩⟩ := Finite.exists_equiv_fin κ
  obtain ⟨M, hM⟩ := brauer_fin k r
  refine ⟨M, fun χ => ?_⟩
  obtain ⟨a, d, ha, hd, h1, h2, h3⟩ := hM (e ∘ χ)
  exact ⟨a, d, ha, hd, h1, h2, fun i hi => e.injective (h3 i hi)⟩

/-- **Brauer's theorem** (1928): every finite colouring of `ℕ` has, for each `k`, a progression
`a, a + d, …, a + k d` with `a, d > 0`, all of the colour of `d`. -/
theorem brauer [Finite κ] (χ : ℕ → κ) (k : ℕ) :
    ∃ a d, 0 < a ∧ 0 < d ∧ ∀ i ≤ k, χ (a + i * d) = χ d := by
  obtain ⟨M, hM⟩ := brauer_bounded (κ := κ) k
  obtain ⟨a, d, ha, hd, -, -, h⟩ := hM χ
  exact ⟨a, d, ha, hd, h⟩

/-- Example: under the parity colouring, `2, 4, 6, 8` and their difference `2` are all even. -/
theorem parity_example : IsBrauer (fun n => n % 2) 3 8 2 2 := by
  refine ⟨by decide, by decide, by decide, by decide, ?_⟩
  decide

/-- Control: with infinitely many colours the theorem fails already for `k = 1`: under the
identity colouring, `χ (a + d) = χ d` forces `a = 0`. -/
theorem id_control : ¬ ∃ a d, 0 < a ∧ 0 < d ∧ ∀ i ≤ 1, (id : ℕ → ℕ) (a + i * d) = id d := by
  rintro ⟨a, d, ha, -, h⟩
  have := h 1 le_rfl
  simp only [id, one_mul] at this
  omega

end GraphClassics.Brauer
