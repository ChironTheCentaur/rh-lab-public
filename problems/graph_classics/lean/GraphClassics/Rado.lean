import GraphClassics.Brauer
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Prime.Infinite

/-!
# Rado's theorem for a single equation

The equation `c₁ x₁ + ⋯ + cₙ xₙ = 0` with nonzero integer coefficients is partition regular
(every finite colouring of `ℕ` has a monochromatic solution in positive integers) if and only if
some nonempty set of the coefficients sums to `0` (Rado 1933). Schur's `x + y = z` is the case
`1, 1, −1`.

* `GraphClassics.Rado.config_fin`: Brauer's theorem with a multiplier: `a, a + d, …, a + k d`
  all have the colour of `s d`.
* `GraphClassics.Rado.regular_of_sum_eq_zero`: sufficiency.
* `GraphClassics.Rado.exists_sum_eq_zero_of_regular`: necessity.
* `GraphClassics.Rado.rado`: both.
* `GraphClassics.Rado.example_one_two`: `x + 2y = 3z` is partition regular.
* `GraphClassics.Rado.control_one_one`: `x + y = 3z` is not.

## Proof

Sufficiency: let `∑_{i ∈ I} cᵢ = 0`, `i₀ ∈ I`, `s = |c_{i₀}|` and `B = ∑_{i ∉ I} cᵢ`. Take a
configuration `a + t d` (`t ≤ 2|B|`) of the colour of `s d`, and put `x_{i₀} = a + (|B| − B ·
sign c_{i₀}) d`, `xᵢ = a + |B| d` for the other `i ∈ I`, and `xᵢ = s d` for `i ∉ I`.
Necessity: for a prime `p > ∑ |cᵢ|`, colour `x` by its last nonzero digit in base `p`. In a
monochromatic solution let `e` be the least `p`-adic valuation and `I` the indices attaining it;
dividing by `p^e` and reducing mod `p` gives `p ∣ ∑_{i ∈ I} cᵢ`, so the sum is `0`.
-/

open Finset

namespace GraphClassics.Rado

open GraphClassics.Brauer (vdW)

/-- A Brauer configuration with multiplier `s`: `a, a + d, …, a + k d` all have the colour of
`s d`, inside `[1, M]`. -/
def IsConfig (χ : ℕ → κ) (s k M a d : ℕ) : Prop :=
  0 < a ∧ 0 < d ∧ a + k * d ≤ M ∧ s * d ≤ M ∧ ∀ i ≤ k, χ (a + i * d) = χ (s * d)

/-- Brauer's theorem with a multiplier `s ≥ 1`, bounded form, by induction on the number of
colours. -/
theorem config_fin {s : ℕ} (hs : 0 < s) (k : ℕ) :
    ∀ r : ℕ, ∃ M, ∀ χ : ℕ → Fin r, ∃ a d, IsConfig χ s k M a d
  | 0 => ⟨0, fun χ => (χ 0).elim0⟩
  | r + 1 => by
    obtain ⟨M₀, hM₀⟩ := config_fin hs k r
    set N := max M₀ 1
    obtain ⟨W, hW⟩ := vdW (Fin (r + 1)) ((k + s) * N)
    refine ⟨W + 1, fun χ => ?_⟩
    obtain ⟨D, b, hD, hbW, hmono⟩ := hW fun n => χ (n + 1)
    have hAP : ∀ t ≤ (k + s) * N, χ (b + 1 + t * D) = χ (b + 1) := fun t ht => by
      have := hmono t ht
      rwa [show b + t * D + 1 = b + 1 + t * D by ring] at this
    have hM₀N : M₀ ≤ N := le_max_left _ _
    by_cases hcase : ∃ j, 1 ≤ j ∧ j ≤ N ∧ χ (j * (s * D)) = χ (b + 1)
    · obtain ⟨j, hj1, hjN, hj⟩ := hcase
      have h1 : k * (j * D) ≤ (k + s) * N * D := by
        rw [← Nat.mul_assoc]
        exact Nat.mul_le_mul_right D (Nat.mul_le_mul (Nat.le_add_right k s) hjN)
      have h2 : s * (j * D) ≤ (k + s) * N * D := by
        rw [← Nat.mul_assoc]
        exact Nat.mul_le_mul_right D (Nat.mul_le_mul (Nat.le_add_left s k) hjN)
      refine ⟨b + 1, j * D, by omega, Nat.mul_pos (by omega) hD, by omega, by omega,
        fun i hi => ?_⟩
      have hij : i * j ≤ (k + s) * N := Nat.mul_le_mul (by omega) hjN
      rw [show s * (j * D) = j * (s * D) by ring, hj, ← Nat.mul_assoc]
      exact hAP _ hij
    · push Not at hcase
      set cl : ℕ → ℕ := fun j => min (max j 1) N
      have hcl : ∀ j, 1 ≤ cl j ∧ cl j ≤ N := fun j => by simp only [cl]; omega
      have hcl_id : ∀ j, 1 ≤ j → j ≤ N → cl j = j := fun j h1 h2 => by simp only [cl]; omega
      let χ' : ℕ → Fin r := fun j => (finSuccAboveEquiv (χ (b + 1))).symm
        ⟨χ (cl j * (s * D)), hcase _ (hcl j).1 (hcl j).2⟩
      obtain ⟨a, d, ha, hd, hakd, hsd, hmono'⟩ := hM₀ χ'
      have hsN : N * (s * D) ≤ (k + s) * N * D := by
        rw [show N * (s * D) = s * N * D by ring]
        exact Nat.mul_le_mul_right D (Nat.mul_le_mul_right N (Nat.le_add_left s k))
      have hb1 : (a + k * d) * (s * D) ≤ (k + s) * N * D :=
        (Nat.mul_le_mul_right _ (hakd.trans hM₀N)).trans hsN
      have hb2 : (s * d) * (s * D) ≤ (k + s) * N * D :=
        (Nat.mul_le_mul_right _ (hsd.trans hM₀N)).trans hsN
      refine ⟨a * (s * D), d * (s * D), Nat.mul_pos ha (Nat.mul_pos hs hD),
        Nat.mul_pos hd (Nat.mul_pos hs hD), ?_, ?_, fun i hi => ?_⟩
      · rw [show a * (s * D) + k * (d * (s * D)) = (a + k * d) * (s * D) by ring]; omega
      · rw [show s * (d * (s * D)) = (s * d) * (s * D) by ring]; omega
      · have h := hmono' i hi
        simp only [χ', EmbeddingLike.apply_eq_iff_eq, Subtype.mk.injEq] at h
        have hikd : i * d ≤ k * d := Nat.mul_le_mul_right d hi
        have hsd1 : 1 ≤ s * d := Nat.mul_pos hs hd
        rw [hcl_id _ (by omega) (by omega), hcl_id _ hsd1 (by omega)] at h
        rw [show a * (s * D) + i * (d * (s * D)) = (a + i * d) * (s * D) by ring,
          show s * (d * (s * D)) = (s * d) * (s * D) by ring]
        exact h

variable {n : ℕ}

/-- The equation `∑ cᵢ xᵢ = 0` is partition regular: every finite colouring of `ℕ` has a
monochromatic solution in positive integers. -/
def PartitionRegular (c : Fin n → ℤ) : Prop :=
  ∀ (r : ℕ) (χ : ℕ → Fin r), ∃ x : Fin n → ℕ,
    (∀ i, 0 < x i) ∧ (∀ i j, χ (x i) = χ (x j)) ∧ ∑ i, c i * (x i : ℤ) = 0

/-- **Rado, sufficiency.** If the coefficients over a set `I` sum to `0` and `c i₀ ≠ 0` for
some `i₀ ∈ I`, the equation is partition regular. -/
theorem regular_of_sum_eq_zero (c : Fin n → ℤ) (I : Finset (Fin n)) {i₀ : Fin n} (hi₀ : i₀ ∈ I)
    (hc₀ : c i₀ ≠ 0) (hI : ∑ i ∈ I, c i = 0) : PartitionRegular c := by
  classical
  intro r χ
  set B := ∑ i ∈ Iᶜ, c i
  set s := (c i₀).natAbs
  have hs : 0 < s := Int.natAbs_pos.mpr hc₀
  set K := B.natAbs
  set sg := (c i₀).sign
  have hcs : sg * c i₀ = s := Int.sign_mul_self_eq_natAbs _
  have hsg : sg = 1 ∨ sg = -1 := by
    rcases lt_or_gt_of_ne hc₀ with h | h
    · exact Or.inr (Int.sign_eq_neg_one_of_neg h)
    · exact Or.inl (Int.sign_eq_one_of_pos h)
  have hK1 : B ≤ K := Int.le_natAbs
  have hK2 : -B ≤ K := by
    have := Int.le_natAbs (a := -B); rwa [Int.natAbs_neg] at this
  have ht0 : 0 ≤ (K : ℤ) - B * sg := by rcases hsg with h | h <;> rw [h] <;> linarith
  set t₀ := ((K : ℤ) - B * sg).toNat
  have ht : (t₀ : ℤ) = K - B * sg := Int.toNat_of_nonneg ht0
  have ht2 : t₀ ≤ 2 * K := by
    have : (t₀ : ℤ) ≤ 2 * K := by rw [ht]; rcases hsg with h | h <;> rw [h] <;> linarith
    exact_mod_cast this
  obtain ⟨M, hM⟩ := config_fin hs (2 * K) r
  obtain ⟨a, d, ha, hd, -, -, hmono⟩ := hM χ
  let x : Fin n → ℕ := fun i =>
    if i = i₀ then a + t₀ * d else if i ∈ I then a + K * d else s * d
  have hcol : ∀ i, χ (x i) = χ (s * d) := by
    intro i
    simp only [x]
    split_ifs
    · exact hmono _ ht2
    · exact hmono _ (by omega)
    · rfl
  refine ⟨x, fun i => ?_, fun i j => (hcol i).trans (hcol j).symm, ?_⟩
  · simp only [x]; split_ifs <;> positivity
  · rw [← sum_add_sum_compl I, ← add_sum_erase I _ hi₀]
    have h1 : ∑ i ∈ I.erase i₀, c i * (x i : ℤ) = (∑ i ∈ I.erase i₀, c i) * (a + K * d) := by
      rw [sum_mul]
      refine sum_congr rfl fun i hi => ?_
      obtain ⟨hne, hiI⟩ := mem_erase.mp hi
      simp [x, hne, hiI]
    have h2 : ∑ i ∈ Iᶜ, c i * (x i : ℤ) = B * (s * d) := by
      rw [sum_mul]
      refine sum_congr rfl fun i hi => ?_
      have hiI : i ∉ I := mem_compl.mp hi
      have hne : i ≠ i₀ := fun h => hiI (h ▸ hi₀)
      simp [x, hne, hiI]
    have h3 : ∑ i ∈ I.erase i₀, c i = - c i₀ := by
      have := add_sum_erase I c hi₀
      linarith
    rw [h1, h2, h3]
    simp only [x, ↓reduceIte]
    push_cast
    linear_combination (c i₀ * d) * ht - (B * d) * hcs

/-- **Rado, necessity.** A partition regular equation has a nonempty set of coefficients
summing to `0`. Colour `x` by the last nonzero digit of `x` in base `p`, for a prime `p` larger
than `∑ |cᵢ|`. -/
theorem exists_sum_eq_zero_of_regular (hn : 0 < n) (c : Fin n → ℤ) (h : PartitionRegular c) :
    ∃ I : Finset (Fin n), I.Nonempty ∧ ∑ i ∈ I, c i = 0 := by
  classical
  by_contra hno
  push Not at hno
  obtain ⟨p, hpS, hp⟩ := Nat.exists_infinite_primes (∑ i, (c i).natAbs + 1)
  have := Fact.mk hp
  let m : ℕ → ℕ := fun y => y / p ^ y.factorization p
  obtain ⟨x, hxpos, hxcol, hxsum⟩ := h p fun y => ⟨m y % p, Nat.mod_lt _ hp.pos⟩
  have hne : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  set v : Fin n → ℕ := fun i => (x i).factorization p
  set e := univ.inf' univ_nonempty v
  set I := univ.filter fun i => v i = e
  have hle : ∀ i, e ≤ v i := fun i => inf'_le _ (mem_univ i)
  obtain ⟨i₁, -, hi₁⟩ := exists_mem_eq_inf' univ_nonempty v
  have hI : I.Nonempty := ⟨i₁, mem_filter.mpr ⟨mem_univ _, hi₁.symm⟩⟩
  -- `xᵢ = p^e · p^(vᵢ - e) · mᵢ`
  have hx : ∀ i, (x i : ℤ) = (p : ℤ) ^ e * ((p : ℤ) ^ (v i - e) * m (x i)) := by
    intro i
    have h := Nat.ordProj_mul_ordCompl_eq_self (x i) p
    rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' (hle i)]
    exact_mod_cast h.symm
  have hsum : ∑ i, c i * ((p : ℤ) ^ (v i - e) * m (x i)) = 0 := by
    have hpe : (p : ℤ) ^ e ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp.ne_zero)
    refine (mul_eq_zero.mp ?_).resolve_left hpe
    rw [mul_sum, ← hxsum]
    refine sum_congr rfl fun i _ => ?_
    rw [hx i]; ring
  -- reduce mod `p`
  set j := m (x i₁) % p
  have hj : ∀ i, m (x i) % p = j := fun i => congrArg Fin.val (hxcol i i₁)
  have hjne : (j : ZMod p) ≠ 0 := by
    rw [ZMod.natCast_mod, Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_ordCompl hp (hxpos i₁).ne'
  have hmod : ((∑ i, c i * ((p : ℤ) ^ (v i - e) * m (x i)) : ℤ) : ZMod p) =
      (∑ i ∈ I, (c i : ZMod p)) * j := by
    push_cast
    rw [sum_mul, ← sum_filter_add_sum_filter_not univ fun i => v i = e]
    have h0 : ∑ i ∈ univ.filter (fun i => ¬ v i = e),
        (c i : ZMod p) * ((p : ZMod p) ^ (v i - e) * (m (x i) : ZMod p)) = 0 := by
      refine sum_eq_zero fun i hi => ?_
      have hlt : 0 < v i - e := by
        have := (mem_filter.mp hi).2; have := hle i; omega
      rw [ZMod.natCast_self, zero_pow hlt.ne', zero_mul, mul_zero]
    rw [h0, add_zero]
    refine sum_congr rfl fun i hi => ?_
    rw [(mem_filter.mp hi).2, Nat.sub_self, pow_zero, one_mul, ← ZMod.natCast_mod (m (x i)), hj]
  rw [hsum, Int.cast_zero] at hmod
  have hzero : ((∑ i ∈ I, c i : ℤ) : ZMod p) = 0 := by
    push_cast
    exact (mul_eq_zero.mp hmod.symm).resolve_right hjne
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hzero
  refine hno I hI (Int.eq_zero_of_abs_lt_dvd hzero ?_)
  calc |∑ i ∈ I, c i| ≤ ∑ i ∈ I, |c i| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, |c i| := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => abs_nonneg _
    _ < p := by
      have : ((∑ i, (c i).natAbs + 1 : ℕ) : ℤ) ≤ p := by exact_mod_cast hpS
      push_cast at this
      linarith

/-- **Rado's theorem** for one equation (1933): with nonzero coefficients and `n ≥ 1` unknowns,
`∑ cᵢ xᵢ = 0` is partition regular iff some nonempty set of the coefficients sums to `0`. -/
theorem rado (hn : 0 < n) (c : Fin n → ℤ) (hc : ∀ i, c i ≠ 0) :
    PartitionRegular c ↔ ∃ I : Finset (Fin n), I.Nonempty ∧ ∑ i ∈ I, c i = 0 := by
  refine ⟨exists_sum_eq_zero_of_regular hn c, fun ⟨I, ⟨i₀, hi₀⟩, hI⟩ => ?_⟩
  exact regular_of_sum_eq_zero c I hi₀ (hc i₀) hI

/-- Example: `x + 2y − 3z = 0` (coefficients `1, 2, −3` sum to `0`) is partition regular. -/
theorem example_one_two : PartitionRegular ![1, 2, -3] :=
  regular_of_sum_eq_zero _ univ (mem_univ 0) (by decide) (by decide)

/-- Control: `x + y − 3z = 0` is not partition regular, since no nonempty subset of `1, 1, −3`
sums to `0`. -/
theorem control_one_one : ¬ PartitionRegular ![1, 1, -3] := by
  rw [rado (by decide) _ (by decide)]
  decide

end GraphClassics.Rado
