import Mathlib

/-!
# The one-sided law for the ground-state zeros: the finite algebra ( session 5)

Companion of `problems/connes_approximants/CRITERION_REPORT.md` and `TAIL_REPORT.md`. Notation there:
`S(z) = ∑ₙ ξₙ/(z − cₙ)`, `F(z) = sin(zL/2)·S(z)`; `t` is a zero of `F` with `S(±t) = 0`.

* `div_sq_sub_eq` (unconditional): if `S(t) = S(−t) = 0` then `S(z)/(z² − t²) = ∑ₙ (ξₙ/(cₙ² − t²))/(z − cₙ)`.
  So `F/(z² − t²)` is again in the span of the basis, with coefficients `ηₙ = ξₙ/(cₙ² − t²)`, and
  `⟨ξ, η⟩ = I(t) = ∑ₙ ξₙ²/(cₙ² − t²)` (the report's Lemma).
* `sum_neg_of_tail` (unconditional): the lattice split of `I(t)`: if the terms with `cₙ² > t²` sum to less than
  the absolute value of the terms with `cₙ² < t²` (and no `cₙ² = t²`), then `I(t) < 0`.
* `lt_of_criterion` (the criterion, from the identity as a HYPOTHESIS): for ordinates `γ` (monotone), nonnegative
  weights `w`, `K > 0`, if `K ∑' j, w j/(γ j² − t²) = R` (identity (*), which needs the explicit formula and RH;
  neither is proved here) and `R + K ∑_{j<k} w j/(t² − γ j²) < 0`, then `γ k < t`.

Nothing here is the identity (*) itself; that stays a hypothesis (`hid`).
-/

open Finset

namespace ConnesCvS.OneSided

/-- `S(z) = ∑ₙ ξₙ/(z − cₙ)` over a finite index set. -/
noncomputable def S {ι : Type*} (s : Finset ι) (ξ c : ι → ℂ) (z : ℂ) : ℂ :=
  ∑ n ∈ s, ξ n / (z - c n)

/-- One term of the partial-fraction expansion of `ξ/((z − c)(z² − t²))`. -/
lemma term_eq (ξ c t z : ℂ) (ht : t ≠ 0) (hc : c ^ 2 ≠ t ^ 2) (hz : z ≠ c) (hzt : z ^ 2 ≠ t ^ 2) :
    ξ / (z - c) / (z ^ 2 - t ^ 2) =
      ξ / (c ^ 2 - t ^ 2) / (z - c) + ξ / (t - c) / (2 * t * (z - t)) + ξ / (t + c) / (2 * t * (z + t)) := by
  have h1 : z - c ≠ 0 := sub_ne_zero.mpr hz
  have hct1 : t - c ≠ 0 := by
    intro h; apply hc; rw [show c = t by linear_combination -h]
  have hct2 : t + c ≠ 0 := by
    intro h; apply hc; rw [show c = -t by linear_combination h]; ring
  have hzt1 : z - t ≠ 0 := by
    intro h; apply hzt; rw [show z = t by linear_combination h]
  have hzt2 : z + t ≠ 0 := by
    intro h; apply hzt; rw [show z = -t by linear_combination h]; ring
  have hc2 : c ^ 2 - t ^ 2 ≠ 0 := sub_ne_zero.mpr hc
  have hz2 : z ^ 2 - t ^ 2 ≠ 0 := sub_ne_zero.mpr hzt
  field_simp
  ring

/-- **Partial fractions (unconditional).** If `S(t) = S(−t) = 0`, then `S(z)/(z² − t²)` is the `S` of the
coefficients `ξₙ/(cₙ² − t²)`: no terms at `±t` survive. -/
theorem div_sq_sub_eq {ι : Type*} (s : Finset ι) (ξ c : ι → ℂ) (t z : ℂ) (ht : t ≠ 0)
    (hc : ∀ n ∈ s, c n ^ 2 ≠ t ^ 2) (hz : ∀ n ∈ s, z ≠ c n) (hzt : z ^ 2 ≠ t ^ 2)
    (h₁ : S s ξ c t = 0) (h₂ : S s ξ c (-t) = 0) :
    S s ξ c z / (z ^ 2 - t ^ 2) = S s (fun n => ξ n / (c n ^ 2 - t ^ 2)) c z := by
  unfold S at *
  rw [Finset.sum_div]
  rw [Finset.sum_congr rfl (fun n hn => term_eq (ξ n) (c n) t z ht (hc n hn) (hz n hn) hzt)]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  have hA : ∑ n ∈ s, ξ n / (t - c n) / (2 * t * (z - t)) = 0 := by
    rw [← Finset.sum_div, h₁, zero_div]
  have hB : ∑ n ∈ s, ξ n / (t + c n) / (2 * t * (z + t)) = 0 := by
    rw [← Finset.sum_div]
    have : ∑ n ∈ s, ξ n / (t + c n) = -∑ n ∈ s, ξ n / (-t - c n) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl (fun n _ => ?_)
      rw [show -t - c n = -(t + c n) by ring, div_neg, neg_neg]
    rw [this, h₂, neg_zero, zero_div]
  rw [hA, hB, add_zero, add_zero]

/-- With `F = sin(zL/2)·S`, the same statement for `F` (the factor is common). -/
theorem F_div_sq_sub_eq {ι : Type*} (s : Finset ι) (ξ c : ι → ℂ) (L t z : ℂ) (ht : t ≠ 0)
    (hc : ∀ n ∈ s, c n ^ 2 ≠ t ^ 2) (hz : ∀ n ∈ s, z ≠ c n) (hzt : z ^ 2 ≠ t ^ 2)
    (h₁ : S s ξ c t = 0) (h₂ : S s ξ c (-t) = 0) :
    Complex.sin (z * L / 2) * S s ξ c z / (z ^ 2 - t ^ 2) =
      Complex.sin (z * L / 2) * S s (fun n => ξ n / (c n ^ 2 - t ^ 2)) c z := by
  rw [mul_div_assoc, div_sq_sub_eq s ξ c t z ht hc hz hzt h₁ h₂]

/-- **Lattice split (unconditional).** `I(t) = ∑ₙ wₙ/(cₙ² − t²)` is negative when the terms above `t` sum to less
than the terms at or below `t` contribute with the opposite sign (`wₙ = ξₙ²`; a term with `cₙ² = t²` is `0` in
Lean's division and sits on the right). -/
theorem sum_neg_of_tail {ι : Type*} (s : Finset ι) (w c : ι → ℝ) (t : ℝ)
    (htail : ∑ n ∈ s.filter (fun n => t ^ 2 < c n ^ 2), w n / (c n ^ 2 - t ^ 2) <
      ∑ n ∈ s.filter (fun n => ¬ t ^ 2 < c n ^ 2), w n / (t ^ 2 - c n ^ 2)) :
    ∑ n ∈ s, w n / (c n ^ 2 - t ^ 2) < 0 := by
  rw [← Finset.sum_filter_add_sum_filter_not s (fun n => t ^ 2 < c n ^ 2)]
  have : ∑ n ∈ s.filter (fun n => ¬ t ^ 2 < c n ^ 2), w n / (c n ^ 2 - t ^ 2) =
      -∑ n ∈ s.filter (fun n => ¬ t ^ 2 < c n ^ 2), w n / (t ^ 2 - c n ^ 2) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun n _ => ?_)
    rw [show c n ^ 2 - t ^ 2 = -(t ^ 2 - c n ^ 2) by ring, div_neg]
  rw [this]
  linarith

/-- **Criterion (identity (*) as a hypothesis).** Ordinates `γ` monotone, weights `w ≥ 0`
(`w j = (multiplicity)·F(γ j)²`), `K > 0` (`K = 8/L`), `t ≥ 0`. If `K ∑' j, w j/(γ j² − t²) = R` (`R = λ₁ I(t)`)
and `R + K ∑_{j<k} w j/(t² − γ j²) < 0`, then `γ k < t`. -/
theorem lt_of_criterion (γ w : ℕ → ℝ) (K R t : ℝ) (k : ℕ) (hγ : Monotone γ)
    (hw : ∀ j, 0 ≤ w j) (ht : 0 ≤ t) (hK : 0 < K)
    (hs : Summable (fun j => w j / (γ j ^ 2 - t ^ 2)))
    (hid : K * ∑' j, w j / (γ j ^ 2 - t ^ 2) = R)
    (hC : R + K * ∑ j ∈ range k, w j / (t ^ 2 - γ j ^ 2) < 0) :
    γ k < t := by
  by_contra hle0
  have hle : t ≤ γ k := not_lt.mp hle0
  set f : ℕ → ℝ := fun j => w j / (γ j ^ 2 - t ^ 2) with hf
  have htail : 0 ≤ ∑' j, f (j + k) := by
    refine tsum_nonneg (fun j => ?_)
    have h1 : t ≤ γ (j + k) := le_trans hle (hγ (Nat.le_add_left k j))
    have h2 : t ^ 2 ≤ γ (j + k) ^ 2 := pow_le_pow_left₀ ht h1 2
    exact div_nonneg (hw _) (sub_nonneg.mpr h2)
  have hsplit := hs.sum_add_tsum_nat_add k
  have hlow : ∑ j ∈ range k, f j = -∑ j ∈ range k, w j / (t ^ 2 - γ j ^ 2) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [hf]
    simp only
    rw [show γ j ^ 2 - t ^ 2 = -(t ^ 2 - γ j ^ 2) by ring, div_neg]
  have : -∑ j ∈ range k, w j / (t ^ 2 - γ j ^ 2) ≤ ∑' j, f j := by
    rw [← hsplit, hlow]; linarith
  have := mul_le_mul_of_nonneg_left this hK.le
  rw [hid] at this
  nlinarith

/-- **Non-vacuity of `lt_of_criterion`.** Its hypotheses hold together at an explicit instance (`γ j = j`, a single
unit weight at `j = 0`, `K = 1`, `t = 1/2`, `k = 0`), so the theorem is not true for want of an instance. -/
theorem criterion_hyps_satisfiable : ∃ (γ w : ℕ → ℝ) (K R t : ℝ), Monotone γ ∧ (∀ j, 0 ≤ w j) ∧ 0 ≤ t ∧ 0 < K ∧
    Summable (fun j => w j / (γ j ^ 2 - t ^ 2)) ∧ K * ∑' j, w j / (γ j ^ 2 - t ^ 2) = R ∧
    R + K * ∑ j ∈ range 0, w j / (t ^ 2 - γ j ^ 2) < 0 := by
  have hf : (fun j : ℕ => (if j = 0 then (1 : ℝ) else 0) / ((j : ℝ) ^ 2 - (1 / 2) ^ 2)) =
      fun j => if j = 0 then (-4 : ℝ) else 0 := by
    funext j
    split_ifs with h
    · subst h; norm_num
    · simp
  refine ⟨fun j => (j : ℝ), fun j => if j = 0 then 1 else 0, 1, -4, 1 / 2, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun a b h => Nat.cast_le.mpr h
  · intro j; show 0 ≤ (if j = 0 then (1 : ℝ) else 0); split_ifs <;> norm_num
  · norm_num
  · norm_num
  · rw [hf]; exact (hasSum_ite_eq 0 (-4 : ℝ)).summable
  · rw [hf, tsum_ite_eq]; norm_num
  · simp

end ConnesCvS.OneSided
