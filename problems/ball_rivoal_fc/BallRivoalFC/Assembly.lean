/- rh-lab attribution notice: this file contains text from another repository.
* the statement of `RiemannZetaValues.infinite_irrational_at_odd`, verbatim: from google-deepmind/formal-conjectures (https://github.com/google-deepmind/formal-conjectures), commit ea8e3e198ded6fc73efb7f5653b74b28ac4ae1a8,
  file `FormalConjectures/Wikipedia/RiemannZetaValues.lean`.
  Copyright 2025-2026 The Formal Conjectures Authors (Google DeepMind). Licensed under the Apache License, Version 2.0; see NOTICE at the repository root.
Everything else in this file is rh-lab's own (Apache-2.0). -/
import BallRivoalFC.Endgame
import BallRivoalFC.SprangL15
import BallRivoalFC.HurwitzSum
import BallRivoalFC.PeakWidth

/-!
# Ball–Rivoal rung R8: `SprangForms m` for every `m`, hence FC's `infinite_irrational_at_odd`

Sprang, arXiv:1802.09410v1, §3 (Theorem 3.1). Fix `m`, `D = 2^{m+1}`, and an odd `s ≥ 3D + 1` with
`d_n^s r_n^{(D,j)} → 0` for every `j ≤ D` (R6). For each `n` pick a partial-fraction expansion `c_n` of `R_n^{(D)}`
(R2). For `β ≤ m`, `d = 2^{m−β}`, `u = 2^{β+1}` the linear form is `∑_{1 ≤ l < u} r_n^{(D, d l)}`:

* `q n = d_n^s`, `a n i = ∑_k c_{i,k}` on `oddIdx s` (R3 integrality), `b n β = ∑_l a_0^{(D, d l)}` (R3);
* `form_β(n) = ∑_l r_n^{(D, d l)}` by Lemma 15 (R4) and the Hurwitz sum (R4);
* `q · form → 0` by R6, `form / r_n^{(D,D)} → u − 1` by R7.
-/

namespace BallRivoalFC

open Filter Topology Finset

/-- An odd `s ≥ 3D + 1` at which R6's decay holds for every `j ≤ D`. -/
lemma exists_odd_good_s {D : ℕ} (hD : 1 ≤ D) :
    ∃ s, Odd s ∧ 3 * D + 1 ≤ s ∧
      ∀ j ≤ D, Tendsto (fun n => (dn n : ℝ) ^ s * sprangRn D n s j) atTop (𝓝 0) := by
  obtain ⟨N, hN⟩ := ((eventually_tendsto_dn_pow_mul_sprangRn hD).and
    (eventually_ge_atTop (3 * D + 1))).exists_forall_of_atTop
  obtain ⟨h1, h2⟩ := hN (2 * N + 1) (by omega)
  exact ⟨2 * N + 1, odd_two_mul_add_one N, h2, h1⟩

/-- A chosen integral partial-fraction expansion of `R_n^{(D)}` (R2). -/
noncomputable def sprangCoef (D n s : ℕ) (hD : 1 ≤ D) (hs : 3 * D ≤ s) : ℕ → ℕ → ℚ :=
  Classical.choose (isPF_sprangR (n := n) hD hs)

lemma sprangCoef_spec (D n s : ℕ) (hD : 1 ≤ D) (hs : 3 * D ≤ s) :
    ∀ t, Good n t → pfEval n s (sprangCoef D n s hD hs) t = sprangR D n s t :=
  (Classical.choose_spec (isPF_sprangR (n := n) hD hs)).2

/-- `D l` for `1 ≤ l < 2^{β+1}` with `d = 2^{m−β}` stays in `[1, 2^{m+1}]`. -/
lemma two_pow_mul_mem {m β l : ℕ} (hβ : β ≤ m) (hl : l ∈ Ico 1 (2 ^ (β + 1))) :
    1 ≤ 2 ^ (m - β) * l ∧ 2 ^ (m - β) * l ≤ 2 ^ (m + 1) := by
  obtain ⟨hl1, hl2⟩ := mem_Ico.mp hl
  refine ⟨Nat.one_le_iff_ne_zero.mpr (by positivity), ?_⟩
  calc 2 ^ (m - β) * l ≤ 2 ^ (m - β) * 2 ^ (β + 1) := Nat.mul_le_mul_left _ hl2.le
    _ = 2 ^ (m + 1) := by rw [← pow_add]; congr 1; omega

/-- Sprang's linear form at level `β`, summed over the shifts, equals `form` with Lemma 15's coefficients. -/
lemma sum_sprangRn_eq_form {m s n β : ℕ} (hs : 3 * 2 ^ (m + 1) ≤ s) (hsodd : Odd s) (hβ : β ≤ m)
    {c : ℕ → ℕ → ℚ} (hc : ∀ t, Good n t → pfEval n s c t = sprangR (2 ^ (m + 1)) n s t) :
    ∑ l ∈ Ico 1 (2 ^ (β + 1)), sprangRn (2 ^ (m + 1)) n s (2 ^ (m - β) * l) =
      form s (fun i => if i ∈ oddIdx s then (coefSum n c i : ℝ) else 0)
        (∑ l ∈ Ico 1 (2 ^ (β + 1)), (sprangA0 (2 ^ (m + 1)) n s (2 ^ (m - β) * l) c : ℝ)) β := by
  have hD : 1 ≤ 2 ^ (m + 1) := Nat.one_le_two_pow
  have hnD : Even (n * 2 ^ (m + 1)) :=
    (Nat.even_pow.mpr ⟨even_two, by omega⟩).mul_left n
  have hterm : ∀ l ∈ Ico 1 (2 ^ (β + 1)), sprangRn (2 ^ (m + 1)) n s (2 ^ (m - β) * l) =
      ∑ i ∈ oddIdx s, (coefSum n c i : ℝ) *
          hurwitzR i (((2 ^ (m - β) * l : ℕ) : ℝ) / ((2 ^ (m + 1) : ℕ) : ℝ)) +
        (sprangA0 (2 ^ (m + 1)) n s (2 ^ (m - β) * l) c : ℝ) := fun l hl =>
    (sprang_lemma15 hD hs hsodd hnD hc (two_pow_mul_mem hβ hl).1).tsum_eq
  rw [sum_congr rfl hterm, sum_add_distrib, sum_comm, form]
  congr 1
  refine sum_congr rfl fun i hi => ?_
  have hi2 : 2 ≤ i := by
    have := (mem_filter.mp hi).2.1; omega
  rw [← mul_sum, sum_hurwitzR_sprang hi2 hβ]
  simp only [hi, ↓reduceIte]
  ring

/-- **Sprang's linear forms** for `D = 2^{m+1}` (Sprang §§1–3). -/
theorem sprangForms (m : ℕ) : SprangForms m := by
  set D : ℕ := 2 ^ (m + 1) with hDdef
  have hD : 1 ≤ D := Nat.one_le_two_pow
  obtain ⟨s, hsodd, hs, hdecay⟩ := exists_odd_good_s hD
  have hs' : 3 * D ≤ s := by omega
  set c : ℕ → ℕ → ℕ → ℚ := fun n => sprangCoef D n s hD hs' with hcdef
  have hc : ∀ n, ∀ t, Good n t → pfEval n s (c n) t = sprangR D n s t := fun n =>
    sprangCoef_spec D n s hD hs'
  refine ⟨s, fun n => dn n ^ s,
    fun n i => if i ∈ oddIdx s then (coefSum n (c n) i : ℝ) else 0,
    fun n β => if 1 ≤ n ∧ β ≤ m then
      ∑ l ∈ Ico 1 (2 ^ (β + 1)), (sprangA0 D n s (2 ^ (m - β) * l) (c n) : ℝ) else 0,
    fun n => sprangRn D n s D, fun n => pow_pos (dn_pos n) s, ?_, ?_, ?_, ?_⟩
  · -- `q · a` integral
    intro n i
    by_cases hi : i ∈ oddIdx s
    · have hiI : i ∈ Icc 1 s := by
        obtain ⟨h1, h2⟩ := mem_filter.mp hi
        exact mem_Icc.mpr ⟨by omega, by have := mem_range.mp h1; omega⟩
      obtain ⟨z, hz⟩ := isZ_coefSum hD hs' (hc n) i hiI
      refine ⟨(dn n : ℤ) ^ i * z, ?_⟩
      simp only [hi, ↓reduceIte]
      have hle : i ≤ s := (mem_Icc.mp hiI).2
      have hq : ((dn n : ℚ) ^ s * coefSum n (c n) i) = (dn n : ℚ) ^ i * z := by
        rw [← hz, ← mul_assoc, ← pow_add, Nat.add_sub_cancel' hle]
      have := congrArg (fun x : ℚ => (x : ℝ)) hq
      push_cast at this ⊢
      exact this
    · exact ⟨0, by simp [hi]⟩
  · -- `q · b` integral
    intro n β
    by_cases hnb : 1 ≤ n ∧ β ≤ m
    · have hZ : IsZ ((dn n : ℚ) ^ s *
          ∑ l ∈ Ico 1 (2 ^ (β + 1)), sprangA0 D n s (2 ^ (m - β) * l) (c n)) := by
        rw [mul_sum]
        exact isZ_sum _ fun l hl => isZ_sprangA0 hD hs' hnb.1 (hc n) (two_pow_mul_mem hnb.2 hl).1
          (two_pow_mul_mem hnb.2 hl).2
      obtain ⟨z, hz⟩ := hZ
      refine ⟨z, ?_⟩
      simp only [hnb, and_self, ↓reduceIte]
      have := congrArg (fun x : ℚ => (x : ℝ)) hz
      push_cast at this ⊢
      exact this
    · exact ⟨0, by simp only [hnb, ↓reduceIte]; simp⟩
  · -- `q · form → 0`
    intro β hβ
    have hβm : β ≤ m := by omega
    have hT : Tendsto (fun n => ∑ l ∈ Ico 1 (2 ^ (β + 1)),
        (dn n : ℝ) ^ s * sprangRn D n s (2 ^ (m - β) * l)) atTop (𝓝 (∑ _l ∈ Ico 1 (2 ^ (β + 1)), (0 : ℝ))) :=
      tendsto_finsetSum _ fun l hl => hdecay _ (two_pow_mul_mem hβm hl).2
    rw [sum_const_zero] at hT
    refine hT.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [← mul_sum, sum_sprangRn_eq_form hs' hsodd hβm (hc n)]
    simp only [hn, hβm, and_self, ↓reduceIte]
    push_cast
    rfl
  · -- `form / ρ → 2^{β+1} − 1`
    intro β hβ
    have hβm : β ≤ m := by omega
    have hT : Tendsto (fun n => ∑ l ∈ Ico 1 (2 ^ (β + 1)),
        sprangRn D n s (2 ^ (m - β) * l) / sprangRn D n s D) atTop
        (𝓝 (∑ _l ∈ Ico 1 (2 ^ (β + 1)), (1 : ℝ))) :=
      tendsto_finsetSum _ fun l hl => tendsto_sprangRn_ratio hD (two_pow_mul_mem hβm hl).2 hs
    have hcard : ∑ _l ∈ Ico 1 (2 ^ (β + 1)), (1 : ℝ) = (2 : ℝ) ^ (β + 1) - 1 := by
      rw [sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one, Nat.cast_sub Nat.one_le_two_pow]
      push_cast; ring
    rw [hcard] at hT
    refine hT.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [← sum_div, sum_sprangRn_eq_form hs' hsodd hβm (hc n)]
    simp only [hn, hβm, and_self, ↓reduceIte]
    rfl

end BallRivoalFC

namespace RiemannZetaValues

open BallRivoalFC

/-- **Rivoal / Ball–Rivoal**: infinitely many odd zeta values are irrational. formal-conjectures' statement
`RiemannZetaValues.infinite_irrational_at_odd` (at `ea8e3e1`), verbatim, with no hypothesis. -/
theorem infinite_irrational_at_odd :
    { n : ℕ | ∃ x, Irrational x ∧ riemannZeta (2 * n + 1) = x }.Infinite :=
  infinite_irrational_at_odd_of_sprangForms sprangForms

end RiemannZetaValues
