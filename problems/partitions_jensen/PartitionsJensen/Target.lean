/- rh-lab attribution notice: this file contains text from another repository.
* two statements, verbatim apart from the namespace and `theorem_wanted` -> `theorem`: from facebookresearch/atlas-lean (https://github.com/facebookresearch/atlas-lean), commit fa0c80339f814f6d7e0018b1692f003bce57cb86,
  file `WantedExt/Combinatorics/Enumerative/JensenPolynomialsWrightCircleWanted.lean`.
  Copyright (c) Meta Platforms, Inc. and affiliates. Licensed under atlas-lean's LICENSE, the Apache License, Version 2.0; see NOTICE at the repository root.
Everything else in this file is rh-lab's own (Apache-2.0). -/
import PartitionsJensen.Count
import PartitionsJensen.Assembly
import PartitionsJensen.Bridge
import PartitionsJensen.PartsModCircle

/-!
# Rung R6: the atlas-lean colored-partitions target

`eventually_jensen_hyperbolic_coloredPartitions` below is the atlas-lean statement
(`target/JensenPolynomialsWrightCircleWanted.lean`, Bal–Haraldson–Males–Thompson, INTEGERS 25 (2025)
A36, Theorem 3 part 1), copied verbatim apart from the namespace and `theorem_wanted` → `theorem`.

Assembly:

* `coef_eq_cnt` (step 1, `Count.lean`): R5a's `coef r n` is the count `C_r(n)` of the statement;
* `coef_re_asymp` (R5b-3): `C_r(n) = c'_r · besselInt((r+1)/2, κ_r √(n − r/24)) · (1 + ρ(n))`,
  `|ρ(n)| ≤ e^{−c√n}` eventually;
* hence `log C_r(n) = log c'_r + coloredModel r n + log(1 + ρ(n))` with `|log(1 + ρ)| ≤ 2|ρ|`
  (`log_cnt_bound`), and `e^{−c√n} = o(n^{(1/2 − 2)d/2})` (`exp_neg_sqrt_isLittleO`);
* `eventually_card_roots_of_coloredModel` (R1–R3) gives `roots.card = natDegree`.

# Rung R7-6: the atlas-lean parts-mod-p target

`eventually_jensen_hyperbolic_partitions_parts_mod` (same file, Theorem 4 part 2), verbatim apart from
the namespace and `theorem_wanted` → `theorem`. Assembly:

* `card_filter_eq_bPM`: the atlas count is R7-5's `bPM p a m = #(restricted m (· % p = a))`, by `rfl`;
* `partsMod_asymp` (R7-5): `∃ c₀, ∀ J`, `b(n) = partsMain A s₀ q J n · (1 + ρ)`, `|ρ| ≤ C n^{c₀ − J/2}`;
  take `J = ⌈2c₀ + 3d/2⌉₊ + 1`, so `c₀ − J/2 < −3d/4`;
* `log b(n) − log partsMain(n) = log(1 + ρ)`, `|log(1 + ρ)| ≤ 2|ρ|` (`log_bPM_bound`), so the error is
  `O(n^{c₀ − J/2}) = o(n^{(1/2 − 2)d/2})`;
* `partsMain_model` (R7-1): `log partsMain ∈ S_{1/2}` every order, `(log partsMain)'' ≤ −c x^{−3/2}`, and
  `eventually_card_roots_of_InS` (R1–R2) gives `roots.card = natDegree`.
-/

open Filter Asymptotics Polynomial Topology

namespace PartitionsJensen

/-- R5b-3's asymptotic, for the count. -/
theorem cnt_asymp (r : ℕ) (hr : 1 ≤ r) : ∃ c > 0, ∀ᶠ n : ℕ in atTop, ∃ ρ : ℝ,
    |ρ| ≤ Real.exp (-(c * √n)) ∧
      (cnt r n : ℝ) = cPrime r * besselInt (((r : ℝ) + 1) / 2)
        (coloredKappa r * √((n : ℝ) - r / 24)) * (1 + ρ) := by
  obtain ⟨c, hc, h⟩ := coef_re_asymp r hr
  refine ⟨c, hc, h.mono fun n ⟨ρ, h1, h2⟩ => ⟨ρ, h1, ?_⟩⟩
  rw [← h2, coef_eq_cnt]
  simp

lemma tendsto_mul_sqrt_atTop {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ => c * √(n : ℝ)) atTop atTop :=
  (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop hc

/-- `log C_r(n) = log c'_r + coloredModel r n + O(e^{−c√n})`, and `C_r(n) > 0`, eventually. -/
theorem log_cnt_bound {r : ℕ} (hr : 1 ≤ r) : ∃ c > 0, ∀ᶠ n : ℕ in atTop, 0 < (cnt r n : ℝ) ∧
    |Real.log (cnt r n : ℝ) - (Real.log (cPrime r) + coloredModel r n)| ≤
      2 * Real.exp (-(c * √n)) := by
  obtain ⟨c, hc, h⟩ := cnt_asymp r hr
  have hsmall : ∀ᶠ n : ℕ in atTop, Real.exp (-(c * √n)) < 1 / 2 := by
    have := Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_mul_sqrt_atTop hc)
    exact (tendsto_order.1 this).2 (1 / 2) (by norm_num)
  refine ⟨c, hc, ?_⟩
  filter_upwards [h, hsmall] with n ⟨ρ, hρ, hn⟩ hs
  have hρ' : 1 / 2 ≤ 1 + ρ := by linarith [neg_abs_le ρ]
  have hP := cPrime_pos hr
  have hB := besselInt_pos (a := ((r : ℝ) + 1) / 2) (by positivity)
    (coloredKappa r * √((n : ℝ) - r / 24))
  have h1 : 0 < 1 + ρ := by linarith
  refine ⟨hn ▸ by positivity, ?_⟩
  have hM : coloredModel r n = Real.log (besselInt (((r : ℝ) + 1) / 2)
      (coloredKappa r * √((n : ℝ) - r / 24))) := rfl
  rw [hn, hM, Real.log_mul (by positivity) h1.ne', Real.log_mul hP.ne' hB.ne']
  have := abs_log_le_two_mul hρ'
  rw [add_sub_cancel_left] at this
  calc |Real.log (cPrime r) + Real.log (besselInt (((r : ℝ) + 1) / 2)
          (coloredKappa r * √((n : ℝ) - r / 24))) + Real.log (1 + ρ) -
        (Real.log (cPrime r) + Real.log (besselInt (((r : ℝ) + 1) / 2)
          (coloredKappa r * √((n : ℝ) - r / 24))))| = |Real.log (1 + ρ)| := by ring_nf
    _ ≤ 2 * |ρ| := this
    _ ≤ 2 * Real.exp (-(c * √n)) := by linarith

/-- `e^{−c√n} = o(n^e)` for every real `e`. -/
theorem exp_neg_sqrt_isLittleO {c : ℝ} (hc : 0 < c) (e : ℝ) :
    (fun n : ℕ => Real.exp (-(c * √(n : ℝ)))) =o[atTop] fun n : ℕ => (n : ℝ) ^ e := by
  have h := (isLittleO_exp_neg_mul_rpow_atTop hc (2 * e)).comp_tendsto
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  refine h.congr' (Eventually.of_forall fun n => by simp [Function.comp_def, neg_mul])
    (Eventually.of_forall fun n => ?_)
  simp only [Function.comp_apply]
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (Nat.cast_nonneg n)]
  ring_nf

/-- **Eventual hyperbolicity for colored partitions** (atlas-lean `MetaMathlibExt`,
`eventually_jensen_hyperbolic_coloredPartitions`; Bal, Haraldson, Males and Thompson, INTEGERS 25
(2025), A36, Theorem 3, part 1). Statement verbatim. -/
theorem eventually_jensen_hyperbolic_coloredPartitions {r : ℕ} (hr : 1 ≤ r)
    {d : ℕ} (hd : 1 ≤ d) :
    ∀ᶠ n in atTop,
      (∑ j ∈ Finset.range (d + 1), C ((d.choose j : ℝ) *
          ((∑ x ∈ Finset.Nat.antidiagonalTuple r (n + j),
            ∏ i, Fintype.card (Nat.Partition (x i)) : ℕ) : ℝ)) * X ^ j).roots.card =
        (∑ j ∈ Finset.range (d + 1), C ((d.choose j : ℝ) *
          ((∑ x ∈ Finset.Nat.antidiagonalTuple r (n + j),
            ∏ i, Fintype.card (Nat.Partition (x i)) : ℕ) : ℝ)) * X ^ j).natDegree := by
  obtain ⟨c, hc, h⟩ := log_cnt_bound hr
  have hε : (fun n : ℕ => Real.log (cnt r n : ℝ) - (Real.log (cPrime r) + coloredModel r n))
      =o[atTop] fun n : ℕ => (n : ℝ) ^ ((1 / 2 - 2 : ℝ) * d / 2) := by
    refine IsBigO.trans_isLittleO (g := fun n : ℕ => Real.exp (-(c * √(n : ℝ)))) ?_
      (exp_neg_sqrt_isLittleO hc _)
    refine IsBigO.of_bound 2 (h.mono fun n hn => ?_)
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact hn.2
  exact eventually_card_roots_of_coloredModel hr (α := fun n => (cnt r n : ℝ)) (d := d)
    (h.mono fun n hn => hn.1) hε

/-! ### R7-6: partitions into parts `≡ a (mod p)` -/

/-- The atlas-lean count is R7-5's `bPM`. -/
theorem card_filter_eq_bPM (p a m : ℕ) :
    (Finset.univ.filter fun π : Nat.Partition m => ∀ i ∈ π.parts, i % p = a).card = bPM p a m :=
  rfl

/-- `n^e → 0` for `e < 0`. -/
lemma tendsto_natCast_rpow_neg {e : ℝ} (he : e < 0) :
    Tendsto (fun n : ℕ => (n : ℝ) ^ e) atTop (𝓝 0) := by
  have := (tendsto_rpow_neg_atTop (y := -e) (by linarith)).comp tendsto_natCast_atTop_atTop
  refine this.congr fun n => ?_
  simp only [Function.comp_apply, neg_neg]

/-- R7-5's asymptotic in log form: eventually `b(n) > 0` and
`|log b(n) − log partsMain(n)| ≤ 2 C n^{c₀ − J/2}`. -/
theorem log_bPM_bound {p a : ℕ} {A s₀ e C : ℝ} {q : ℕ → ℝ} {J : ℕ} (he : e < 0)
    (hM : ∀ᶠ x : ℝ in atTop, 0 < partsMain A s₀ q J x)
    (h : ∀ᶠ n : ℕ in atTop, ∃ ρ : ℝ, |ρ| ≤ C * (n : ℝ) ^ e ∧
      (bPM p a n : ℝ) = partsMain A s₀ q J n * (1 + ρ)) :
    ∀ᶠ n : ℕ in atTop, 0 < (bPM p a n : ℝ) ∧
      |Real.log (bPM p a n : ℝ) - Real.log (partsMain A s₀ q J n)| ≤ 2 * (C * (n : ℝ) ^ e) := by
  have hsmall : ∀ᶠ n : ℕ in atTop, C * (n : ℝ) ^ e < 1 / 2 := by
    have := (tendsto_natCast_rpow_neg he).const_mul C
    rw [mul_zero] at this
    exact (tendsto_order.1 this).2 (1 / 2) (by norm_num)
  filter_upwards [h, hsmall, tendsto_natCast_atTop_atTop.eventually hM] with n ⟨ρ, hρ, hn⟩ hs hMn
  have hρ' : 1 / 2 ≤ 1 + ρ := by linarith [neg_abs_le ρ]
  have h1 : 0 < 1 + ρ := by linarith
  refine ⟨hn ▸ mul_pos hMn h1, ?_⟩
  rw [hn, Real.log_mul hMn.ne' h1.ne', add_sub_cancel_left]
  have := abs_log_le_two_mul hρ'
  rw [add_sub_cancel_left] at this
  linarith

/-- **Eventual hyperbolicity for partitions into parts `≡ a (mod p)`** (atlas-lean `MetaMathlibExt`,
`eventually_jensen_hyperbolic_partitions_parts_mod`; Bal, Haraldson, Males and Thompson, INTEGERS 25
(2025), A36, Theorem 4, part 2). Statement verbatim. -/
theorem eventually_jensen_hyperbolic_partitions_parts_mod {p a : ℕ}
    (hp : p.Prime) (ha : 1 ≤ a) (hap : a < p) {d : ℕ} (hd : 1 ≤ d) :
    ∀ᶠ n in atTop,
      (∑ j ∈ Finset.range (d + 1), C ((d.choose j : ℝ) *
          ((Finset.univ.filter fun π : Nat.Partition (n + j) =>
            ∀ i ∈ π.parts, i % p = a).card : ℝ)) * X ^ j).roots.card =
        (∑ j ∈ Finset.range (d + 1), C ((d.choose j : ℝ) *
          ((Finset.univ.filter fun π : Nat.Partition (n + j) =>
            ∀ i ∈ π.parts, i % p = a).card : ℝ)) * X ^ j).natDegree := by
  obtain ⟨c₀, hasymp⟩ := partsMod_asymp hp ha hap
  set J : ℕ := ⌈2 * c₀ + 3 * (d : ℝ) / 2⌉₊ + 1 with hJdef
  obtain ⟨q, hq, C', hC'⟩ := hasymp J
  have hJ : c₀ - (J : ℝ) / 2 < (1 / 2 - 2 : ℝ) * d / 2 := by
    have h1 : 2 * c₀ + 3 * (d : ℝ) / 2 ≤ ⌈2 * c₀ + 3 * (d : ℝ) / 2⌉₊ := Nat.le_ceil _
    have h2 : (J : ℝ) = ⌈2 * c₀ + 3 * (d : ℝ) / 2⌉₊ + 1 := by rw [hJdef]; push_cast; ring
    rw [h2]; linarith
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have he : c₀ - (J : ℝ) / 2 < 0 := by linarith
  obtain ⟨hMpos, hMin, c, hc, hconc⟩ := partsMain_model (pA_pos hp.pos) (pS p a) q hq J
  have hb := log_bPM_bound he hMpos hC'
  have hε : (fun n : ℕ => Real.log (bPM p a n : ℝ) - Real.log (partsMain (pA p) (pS p a) q J n))
      =o[atTop] fun n : ℕ => (n : ℝ) ^ ((1 / 2 - 2 : ℝ) * d / 2) := by
    refine IsBigO.trans_isLittleO (g := fun n : ℕ => (n : ℝ) ^ (c₀ - (J : ℝ) / 2)) ?_
      (isLittleO_natCast_rpow hJ)
    refine IsBigO.of_bound (2 * C') (hb.mono fun n hn => ?_)
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)]
    linarith [hn.2]
  exact eventually_card_roots_of_InS (α := fun n => (bPM p a n : ℝ)) (d := d)
    (hb.mono fun n hn => hn.1) (hMin d) (by norm_num) (by norm_num) hc hconc hε

end PartitionsJensen
