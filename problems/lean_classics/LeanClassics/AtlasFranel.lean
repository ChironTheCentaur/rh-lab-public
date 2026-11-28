/- rh-lab attribution notice: this file contains text from another repository.
* two definitions and the statement of `franel_landau`, verbatim: from facebookresearch/atlas-lean (https://github.com/facebookresearch/atlas-lean), commit 50dd620b1ba52356e7fd879ce9dde94ecc4e6df0,
  files `WantedExt/NumberTheory/FranelLandauTheoremWanted.lean`, `MathlibExt/NumberTheory/Farey.lean`.
  Copyright (c) Meta Platforms, Inc. and affiliates. Licensed under atlas-lean's LICENSE, the Apache License, Version 2.0; see NOTICE at the repository root.
Everything else in this file is rh-lab's own (Apache-2.0). -/
import LeanClassics.Franel

/-!
# The atlas-lean statement of the Franel–Landau theorem

`facebookresearch/atlas-lean` (commit `50dd620b1ba5`) states Franel's criterion as the
`theorem_wanted MetaMathlibExt.franel_landau` (`WantedExt/NumberTheory/FranelLandauTheoremWanted.lean`), over the
definitions `Farey.fareyFinset` and `Farey.fareySeq` (`MathlibExt/NumberTheory/Farey.lean`). Atlas' Farey sequence
includes `0`, has length `L = Φ(N) + 1`, and compares the `k`-th term with `k/(L − 1)`; ours
(`LeanClassics.Farey.farey`, `r`, `D2`) runs over `(0, 1]` and compares `r_ν` with `(ν + 1)/Φ`. The extra term at
`k = 0` is `(0 − 0)² = 0`, and the rest are the same terms, so the two sums are equal for every `N`
(`atlasSum_eq_D2`).

The two definitions are copied below **verbatim** (only the enclosing namespace differs; `audit/atlas_defs.py`
checks the copy and the statement against the atlas source), and `franel_landau` is proved from
`LeanClassics.Franel.riemannHypothesis_iff_franel_bound`. This is a private comparator adapter: nothing is submitted
anywhere.

Incumbent: none found (GitHub code search 2026-11-26 for `franel_landau`, `fareySeq RiemannHypothesis`,
`Franel Landau RiemannHypothesis` in Lean: only the atlas wanted file and a `sorry` file in project-numina/LeanTriathlon).
-/

open scoped Rat Asymptotics

namespace LeanClassics.AtlasFranel

namespace Farey

def fareyFinset (n : ℕ) : Finset ℚ :=
  ((Finset.Icc 1 n).biUnion fun d : ℕ =>
    ((Finset.Icc 0 d).image fun a : ℕ => ((a : ℤ) /. (d : ℤ) : ℚ)))

def fareySeq (n : ℕ) : List ℚ :=
  (fareyFinset n).sort (· ≤ ·)

lemma mem_fareyFinset_iff (n : ℕ) (q : ℚ) :
    q ∈ fareyFinset n ↔ 0 ≤ q ∧ q ≤ 1 ∧ q.den ≤ n := by
  constructor
  · intro h
    simp only [fareyFinset, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_image] at h
    obtain ⟨d, ⟨hd1, hdn⟩, a, ⟨-, had⟩, rfl⟩ := h
    have hd0 : (0 : ℚ) < d := by exact_mod_cast hd1
    refine ⟨?_, ?_, ?_⟩
    · rw [Rat.divInt_eq_div]; push_cast; positivity
    · rw [Rat.divInt_eq_div, div_le_one (by exact_mod_cast hd0)]; exact_mod_cast had
    · have hdvd : (((a : ℤ) /. (d : ℤ) : ℚ)).den ∣ d := by
        exact_mod_cast Rat.den_dvd (a : ℤ) (d : ℤ)
      exact (Nat.le_of_dvd (by omega) hdvd).trans hdn
  · rintro ⟨h0, h1, hden⟩
    simp only [fareyFinset, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_image]
    have hnum : 0 ≤ q.num := Rat.num_nonneg.mpr h0
    have hle : q.num ≤ (q.den : ℤ) := Rat.num_le_denom_iff.mpr h1
    refine ⟨q.den, ⟨q.pos, hden⟩, q.num.natAbs, ⟨Nat.zero_le _, by omega⟩, ?_⟩
    have hc : ((q.num.natAbs : ℕ) : ℤ) = q.num := by omega
    rw [hc, Rat.num_divInt_den]

end Farey

open LeanClassics.Farey in
/-- `q ∈ farey N` (our Farey fractions in `(0, 1]`) iff `0 < q ≤ 1` and `den q ≤ N`. -/
lemma mem_farey_iff (N : ℕ) (q : ℚ) : q ∈ farey N ↔ 0 < q ∧ q ≤ 1 ∧ q.den ≤ N := by
  constructor
  · intro h
    obtain ⟨d, ⟨hd1, hdN⟩, a, ⟨⟨ha1, had⟩, hcop⟩, rfl⟩ := mem_farey.mp h
    have hd0 : (0 : ℚ) < d := by exact_mod_cast hd1
    refine ⟨by positivity, ?_, ?_⟩
    · rw [div_le_one hd0]; exact_mod_cast had
    · rw [LeanClassics.Franel.den_eq (by omega) hcop]; exact hdN
  · rintro ⟨h0, h1, hden⟩
    refine mem_farey.mpr ⟨q.den, ⟨q.pos, hden⟩, q.num.natAbs, ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
    · have := Rat.num_pos.mpr h0; omega
    · have h2 := Rat.num_le_denom_iff.mpr h1
      have h3 := Rat.num_pos.mpr h0
      omega
    · simpa [Int.natAbs_natCast] using q.reduced
    · rw [Nat.cast_natAbs, Int.cast_abs, abs_of_pos (by exact_mod_cast Rat.num_pos.mpr h0)]
      exact Rat.num_div_den q

/-- Atlas' Farey sequence is `0` followed by ours: as functions on `Fin (Φ N + 1)`, its sorted enumeration is
`Fin.cons 0 (r N)`. -/
lemma card_fareyFinset {N : ℕ} (hN : 1 ≤ N) :
    (Farey.fareyFinset N).card = LeanClassics.Farey.Φ N + 1 := by
  have hset : Farey.fareyFinset N = insert 0 (LeanClassics.Farey.farey N) := by
    ext q
    rw [Finset.mem_insert, Farey.mem_fareyFinset_iff, mem_farey_iff]
    constructor
    · rintro ⟨h0, h1, hd⟩
      rcases h0.eq_or_lt with h | h
      · exact Or.inl h.symm
      · exact Or.inr ⟨h, h1, hd⟩
    · rintro (rfl | ⟨h0, h1, hd⟩)
      · simpa using hN
      · exact ⟨h0.le, h1, hd⟩
  have h0 : (0 : ℚ) ∉ LeanClassics.Farey.farey N := fun h => lt_irrefl _ ((mem_farey_iff N 0).mp h).1
  rw [hset, Finset.card_insert_of_notMem h0]

lemma orderEmbOfFin_fareyFinset {N : ℕ} (hN : 1 ≤ N) :
    ((Farey.fareyFinset N).orderEmbOfFin (card_fareyFinset hN) : Fin _ → ℚ) =
      Fin.cons 0 (LeanClassics.Farey.r N) := by
  symm
  apply Finset.orderEmbOfFin_unique
  · intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa [Farey.mem_fareyFinset_iff] using hN
    · have hm : LeanClassics.Farey.r N j ∈ LeanClassics.Farey.farey N := by
        unfold LeanClassics.Farey.r; exact Finset.orderEmbOfFin_mem _ _ _
      obtain ⟨h0, h1, hd⟩ := (mem_farey_iff N _).mp hm
      simpa [Farey.mem_fareyFinset_iff] using ⟨h0.le, h1, hd⟩
  · have hpos : ∀ j, 0 < LeanClassics.Farey.r N j := fun j =>
      ((mem_farey_iff N _).mp (by unfold LeanClassics.Farey.r; exact Finset.orderEmbOfFin_mem _ _ _)).1
    have hmono : StrictMono (LeanClassics.Farey.r N) := by
      unfold LeanClassics.Farey.r; exact (Finset.orderEmbOfFin _ _).strictMono
    intro i j hij
    induction i using Fin.cases with
    | zero =>
      induction j using Fin.cases with
      | zero => exact absurd hij (lt_irrefl _)
      | succ j => simpa using hpos j
    | succ i =>
      induction j using Fin.cases with
      | zero => exact absurd hij (Fin.not_lt_zero _)
      | succ j => simpa using hmono (Fin.succ_lt_succ_iff.mp hij)

/-- Atlas' sum of squared Farey discrepancies, as it appears in `franel_landau`. -/
noncomputable def atlasSum (N : ℕ) : ℝ :=
  ∑ k : Fin (Farey.fareySeq N).length,
    ((((Farey.fareySeq N).get k : ℚ) : ℝ) -
      ((k : ℕ) : ℝ) / (((Farey.fareySeq N).length - 1 : ℕ) : ℝ)) ^ 2

/-- **Atlas' Franel sum is ours.** For every `N`, atlas' `∑_{k < L} (F_N(k) − k/(L − 1))²` equals
`LeanClassics.Farey.D2 N = ∑_ν (r_ν − (ν + 1)/Φ)²`. -/
theorem atlasSum_eq_D2 (N : ℕ) : atlasSum N = LeanClassics.Farey.D2 N := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have h0 : Farey.fareyFinset 0 = ∅ := by
      ext q; simp [Farey.mem_fareyFinset_iff]
    have hf : LeanClassics.Farey.farey 0 = ∅ := by
      ext q; simp [mem_farey_iff]
    have hL : (Farey.fareySeq 0).length = 0 := by
      simp [Farey.fareySeq, h0]
    have hΦ : LeanClassics.Farey.Φ 0 = 0 := by simp [LeanClassics.Farey.Φ, hf]
    unfold atlasSum LeanClassics.Farey.D2
    rw [Finset.sum_eq_zero (fun k _ => absurd k.2 (by omega)),
      Finset.sum_eq_zero (fun k _ => absurd k.2 (by omega))]
  have hcard := card_fareyFinset hN
  have hL : (Farey.fareySeq N).length = LeanClassics.Farey.Φ N + 1 := by
    rw [Farey.fareySeq, Finset.length_sort, hcard]
  have hget : ∀ k : Fin (Farey.fareySeq N).length,
      (Farey.fareySeq N).get k = (Fin.cons 0 (LeanClassics.Farey.r N) : Fin _ → ℚ) (Fin.cast hL k) := by
    intro k
    rw [← orderEmbOfFin_fareyFinset hN, Finset.orderEmbOfFin_apply]
    rfl
  unfold atlasSum
  simp_rw [hget]
  rw [Fintype.sum_equiv (finCongr hL) _
    (fun i : Fin (LeanClassics.Farey.Φ N + 1) =>
      ((((Fin.cons 0 (LeanClassics.Farey.r N) : Fin _ → ℚ) i : ℚ) : ℝ) -
        ((i : ℕ) : ℝ) / ((LeanClassics.Farey.Φ N : ℕ) : ℝ)) ^ 2)
    (fun k => by simp [hL])]
  rw [Fin.sum_univ_succ]
  simp [LeanClassics.Farey.D2]

/-- **Franel–Landau theorem** in atlas-lean's wording (`MetaMathlibExt.franel_landau`): RH holds iff for every
`ε > 0`, `∑_{k < L_N} (F_N(k) − k/(L_N − 1))² = O(N^{−1+ε})`. -/
theorem franel_landau :
    RiemannHypothesis ↔
      ∀ ε : ℝ, 0 < ε →
        (fun N : ℕ => ∑ k : Fin (Farey.fareySeq N).length,
          ((((Farey.fareySeq N).get k : ℚ) : ℝ) -
            ((k : ℕ) : ℝ) / (((Farey.fareySeq N).length - 1 : ℕ) : ℝ)) ^ 2)
            =O[Filter.atTop]
        (fun N : ℕ => (N : ℝ) ^ (-1 + ε)) := by
  have h : (fun N : ℕ => ∑ k : Fin (Farey.fareySeq N).length,
      ((((Farey.fareySeq N).get k : ℚ) : ℝ) -
        ((k : ℕ) : ℝ) / (((Farey.fareySeq N).length - 1 : ℕ) : ℝ)) ^ 2) =
      fun N : ℕ => LeanClassics.Farey.D2 N := funext atlasSum_eq_D2
  rw [h]
  exact LeanClassics.Franel.riemannHypothesis_iff_franel_bound

end LeanClassics.AtlasFranel
