import GraphClassics.HammingBound
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum.Prime

/-!
# Codes meeting the Hamming and Singleton bounds

Words, Hamming distance `dist` and ball volumes `vol` are those of `GraphClassics.HammingBound`.

* `GraphClassics.Codes.hamming_perfect` (Hamming 1950): for `r ≥ 0` the binary Hamming code, whose
  `n = 2^r − 1` positions are the nonzero vectors `v ∈ 𝔽₂^r` and whose words are the `x` with
  `∑ x_v v = 0`, has minimum distance at least `3` and is *perfect*: `|C| · (1 + n) = 2^n`, so it
  meets the Hamming bound with equality, and `|C| = 2^(n − r)`;
* `GraphClassics.Codes.reedSolomon_mds` (Reed–Solomon 1960): for distinct evaluation points
  `α₁, …, α_n` of a finite field `F` and `1 ≤ k ≤ n`, the words `(p(α₁), …, p(α_n))` with
  `deg p < k` form a code with `q^k` words and minimum distance at least `n − k + 1`, so it meets
  the Singleton bound `|C| ≤ q^(n − d + 1)` with equality (a maximum distance separable code).

## Proof

Hamming: two codewords at distance `1` or `2` would differ by `e_v` or `e_v + e_w` in the kernel,
giving `v = 0` or `v + w = 0`, i.e. `v = w`. Every word `y` lies within distance `1` of a codeword:
its syndrome `s = ∑ y_v v` is either `0` or itself a position, and flipping that position clears it.
So the radius-1 balls around codewords cover all `2^n` words; with the Hamming bound this is
equality. Reed–Solomon: two encodings agreeing in `k` positions give a polynomial of degree `< k`
with `k` roots, which is zero, so distinct messages differ in at least `n − k + 1` positions, and
messages are encoded injectively.
-/

namespace GraphClassics.Codes

open Finset GraphClassics.Hamming

section Hamming

variable (r : ℕ)

/-- The positions of the Hamming code: the nonzero vectors of `𝔽₂^r`. -/
abbrev Col := {v : Fin r → ZMod 2 // v ≠ 0}

/-- The syndrome `∑_v x_v v`. -/
def syn (x : Col r → ZMod 2) : Fin r → ZMod 2 := ∑ i, x i • (i : Fin r → ZMod 2)

/-- The binary Hamming code of length `2^r − 1`. -/
def hammingCode : Finset (Col r → ZMod 2) := univ.filter fun x => syn r x = 0

variable {r}

theorem zmod2_eq_one : ∀ a : ZMod 2, a ≠ 0 → a = 1 := by decide

theorem vec_add_self (v : Fin r → ZMod 2) : v + v = 0 := by
  funext k
  show v k + v k = 0
  generalize v k = a
  revert a
  decide

theorem card_col : Fintype.card (Col r) = 2 ^ r - 1 := by
  rw [Fintype.card_subtype, filter_ne', card_erase_of_mem (mem_univ _), card_univ,
    Fintype.card_fun, ZMod.card, Fintype.card_fin]

/-- The Hamming code has minimum distance at least `3`. -/
theorem hamming_dist {x y : Col r → ZMod 2} (hx : x ∈ hammingCode r) (hy : y ∈ hammingCode r)
    (hxy : x ≠ y) : 3 ≤ dist x y := by
  simp only [hammingCode, mem_filter, mem_univ, true_and] at hx hy
  set D := univ.filter fun i => x i ≠ y i with hD
  have hsum : ∑ i ∈ D, (i : Fin r → ZMod 2) = 0 := by
    have h0 : syn r x - syn r y = 0 := by rw [hx, hy, sub_zero]
    rw [syn, syn, ← sum_sub_distrib] at h0
    rw [hD, sum_filter]
    refine Eq.trans (sum_congr rfl fun i _ => ?_) h0
    by_cases h : x i = y i
    · simp [h]
    · simp only [ne_eq, h, not_false_eq_true, ite_true]
      rw [← sub_smul, zmod2_eq_one _ (sub_ne_zero.mpr h), one_smul]
  have hne : D.Nonempty := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hxy
    exact ⟨i, by simp [hD, hi]⟩
  show 3 ≤ #D
  by_contra hlt
  have hpos := hne.card_pos
  rcases (show #D = 1 ∨ #D = 2 by omega) with h1 | h2
  · obtain ⟨a, ha⟩ := card_eq_one.mp h1
    rw [ha, sum_singleton] at hsum
    exact a.2 hsum
  · obtain ⟨a, b, hab, hab'⟩ := card_eq_two.mp h2
    rw [hab', sum_pair hab] at hsum
    apply hab
    apply Subtype.ext
    have := congrArg (· + (b : Fin r → ZMod 2)) hsum
    simp only [zero_add, add_assoc, vec_add_self, add_zero] at this
    exact this

theorem syn_add (x y : Col r → ZMod 2) : syn r (x + y) = syn r x + syn r y := by
  simp only [syn, Pi.add_apply, add_smul, sum_add_distrib]

theorem syn_single (i₀ : Col r) : syn r (Pi.single i₀ 1) = i₀ := by
  rw [syn, sum_eq_single i₀]
  · simp
  · intro b _ hb
    rw [Pi.single_eq_of_ne hb, zero_smul]
  · simp

/-- Every word is within distance `1` of a Hamming codeword. -/
theorem hamming_covering (y : Col r → ZMod 2) : ∃ c ∈ hammingCode r, dist c y ≤ 1 := by
  by_cases hs : syn r y = 0
  · refine ⟨y, by simp [hammingCode, hs], ?_⟩
    simp [dist]
  · let i₀ : Col r := ⟨syn r y, hs⟩
    refine ⟨y + Pi.single i₀ 1, ?_, ?_⟩
    · simp only [hammingCode, mem_filter, mem_univ, true_and]
      rw [syn_add, syn_single]
      exact vec_add_self _
    · refine (card_le_card (t := {i₀}) fun i hi => ?_).trans (card_singleton _).le
      simp only [mem_filter, mem_univ, true_and, Pi.add_apply] at hi
      by_contra h
      rw [Pi.single_eq_of_ne (by simpa using h), add_zero] at hi
      exact hi rfl

/-- **Hamming codes are perfect**: `|C| · V(n, 1) = 2^n`, with minimum distance at least `3`. -/
theorem hamming_perfect :
    (∀ x ∈ hammingCode r, ∀ y ∈ hammingCode r, x ≠ y → 3 ≤ dist x y) ∧
      #(hammingCode r) * vol (Fintype.card (Col r)) 2 1 = 2 ^ Fintype.card (Col r) := by
  have hd : ∀ x ∈ hammingCode r, ∀ y ∈ hammingCode r, x ≠ y → 3 ≤ dist x y :=
    fun x hx y hy hxy => hamming_dist hx hy hxy
  refine ⟨hd, le_antisymm ?_ ?_⟩
  · have := card_mul_vol_le_of_two_mul_add_one_le_dist (hammingCode r) 1 hd
    rwa [ZMod.card] at this
  · have hcover : (univ : Finset (Col r → ZMod 2)) ⊆
        (hammingCode r).biUnion fun c => ball c 1 := by
      intro y _
      obtain ⟨c, hc, hcy⟩ := hamming_covering y
      exact mem_biUnion.mpr ⟨c, hc, by simp [ball, hcy]⟩
    have := (card_le_card hcover).trans card_biUnion_le
    rw [card_univ, Fintype.card_fun, ZMod.card, sum_congr rfl fun c _ => card_ball c 1,
      sum_const, smul_eq_mul, ZMod.card] at this
    exact this

theorem vol_one (n : ℕ) : vol n 2 1 = 1 + n := by
  simp [vol, sum_range_succ]

/-- The Hamming code of length `2^r − 1` has `2^(2^r − 1 − r)` words. -/
theorem card_hammingCode : #(hammingCode r) = 2 ^ (2 ^ r - 1 - r) := by
  have h := hamming_perfect (r := r).2
  rw [vol_one, card_col] at h
  have hr : r < 2 ^ r := Nat.lt_two_pow_self
  have h1 : 1 + (2 ^ r - 1) = 2 ^ r := by omega
  rw [h1, show 2 ^ r - 1 = (2 ^ r - 1 - r) + r by omega, pow_add] at h
  exact Nat.eq_of_mul_eq_mul_right (by positivity) h

/-- Example: the `[7, 4, 3]` Hamming code has 16 words. -/
theorem card_hammingCode_three : #(hammingCode 3) = 16 := by
  rw [card_hammingCode]
  norm_num

/-- Control: no binary code of length `4` is perfect for radius `1` (`5` does not divide `16`). -/
theorem not_perfect_four (C : Finset (Fin 4 → ZMod 2)) : #C * vol 4 2 1 ≠ 2 ^ 4 := by
  rw [vol_one]
  omega

end Hamming

section ReedSolomon

open Polynomial

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] {n k : ℕ}

/-- The polynomial `∑_{j < k} c_j X^j` of a message `c`. -/
noncomputable def poly (c : Fin k → F) : F[X] := ∑ j : Fin k, C (c j) * X ^ (j : ℕ)

/-- The Reed–Solomon encoding: evaluate the message polynomial at `α₁, …, α_n`. -/
noncomputable def enc (α : Fin n → F) (c : Fin k → F) : Fin n → F := fun i => (poly c).eval (α i)

/-- The Reed–Solomon code. -/
noncomputable def reedSolomon (α : Fin n → F) (k : ℕ) : Finset (Fin n → F) :=
  univ.image (enc (k := k) α)

omit [Fintype F] [DecidableEq F] in
theorem coeff_poly (c : Fin k → F) (j : Fin k) : (poly c).coeff j = c j := by
  rw [poly, finsetSum_coeff, sum_eq_single j]
  · simp
  · intro b _ hb
    rw [coeff_C_mul_X_pow]
    split_ifs with h
    · exact absurd (Fin.ext h.symm) hb
    · rfl
  · simp

omit [Fintype F] [DecidableEq F] in
theorem natDegree_poly_lt (hk : 1 ≤ k) (c : Fin k → F) : (poly c).natDegree < k := by
  have : (poly c).natDegree ≤ k - 1 := by
    apply natDegree_sum_le_of_forall_le
    intro j _
    exact (natDegree_C_mul_X_pow_le _ _).trans (by omega)
  omega

omit [Fintype F] [DecidableEq F] in
theorem poly_sub (c c' : Fin k → F) : poly c - poly c' = poly (c - c') := by
  simp only [poly, ← sum_sub_distrib, Pi.sub_apply, C_sub, sub_mul]

omit [Fintype F] in
theorem eq_of_agree (hk : 1 ≤ k) {α : Fin n → F} (hα : Function.Injective α) {c c' : Fin k → F}
    (S : Finset (Fin n)) (hS : k ≤ #S) (hagree : ∀ i ∈ S, enc α c i = enc α c' i) : c = c' := by
  have hz : poly (c - c') = 0 := by
    apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ (S.image α)
    · intro x hx
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
      rw [← poly_sub, eval_sub, sub_eq_zero]
      exact hagree i hi
    · rw [card_image_of_injective _ hα]
      exact (natDegree_poly_lt hk _).trans_le hS
  funext j
  have := coeff_poly (c - c') j
  rw [hz, coeff_zero, Pi.sub_apply] at this
  exact (sub_eq_zero.mp this.symm)

omit [Fintype F] in
/-- Distinct messages are encoded at distance at least `n − k + 1` (for `1 ≤ k ≤ n`). -/
theorem dist_enc (hk : 1 ≤ k) (hkn : k ≤ n) {α : Fin n → F} (hα : Function.Injective α) {c c' : Fin k → F}
    (hcc' : c ≠ c') : n - k + 1 ≤ dist (enc α c) (enc α c') := by
  have hsplit : #(univ.filter fun i => enc α c i = enc α c' i) + dist (enc α c) (enc α c') = n := by
    rw [dist, card_filter_add_card_filter_not, card_univ, Fintype.card_fin]
  have hlt : #(univ.filter fun i => enc α c i = enc α c' i) < k := by
    by_contra h
    exact hcc' (eq_of_agree hk hα (univ.filter fun i => enc α c i = enc α c' i) (by omega) fun i hi => (mem_filter.mp hi).2)
  omega

/-- **Reed–Solomon codes are MDS**: with `1 ≤ k ≤ n` distinct evaluation points, the code has `q^k`
words and minimum distance at least `n − k + 1`, so it meets the Singleton bound with equality. -/
theorem reedSolomon_mds (hk : 1 ≤ k) (hkn : k ≤ n) {α : Fin n → F} (hα : Function.Injective α) :
    (∀ w ∈ reedSolomon α k, ∀ w' ∈ reedSolomon α k, w ≠ w' → n - k + 1 ≤ dist w w') ∧
      #(reedSolomon α k) = Fintype.card F ^ k ∧
      #(reedSolomon α k) = Fintype.card F ^ (n - (n - k + 1) + 1) := by
  have hinj : Function.Injective (enc (k := k) α) := fun c c' h =>
    eq_of_agree hk hα univ (by rw [card_univ, Fintype.card_fin]; exact hkn)
      fun i _ => congrFun h i
  have hcard : #(reedSolomon α k) = Fintype.card F ^ k := by
    rw [reedSolomon, card_image_of_injective _ hinj, card_univ, Fintype.card_fun,
      Fintype.card_fin]
  refine ⟨?_, hcard, by rw [hcard]; congr 1; omega⟩
  intro w hw w' hw' hww'
  obtain ⟨c, -, rfl⟩ := mem_image.mp hw
  obtain ⟨c', -, rfl⟩ := mem_image.mp hw'
  exact dist_enc hk hkn hα fun h => hww' (h ▸ rfl)

instance fact_prime_five : Fact (Nat.Prime 5) := ⟨by norm_num⟩

/-- Example: a `[5, 3, 3]` Reed–Solomon code over `ZMod 5` with 125 words. -/
theorem reedSolomon_five :
    (∀ w ∈ reedSolomon (fun i : Fin 5 => ((i : ℕ) : ZMod 5)) 3,
      ∀ w' ∈ reedSolomon (fun i : Fin 5 => ((i : ℕ) : ZMod 5)) 3, w ≠ w' → 3 ≤ dist w w') ∧
      #(reedSolomon (fun i : Fin 5 => ((i : ℕ) : ZMod 5)) 3) = 125 := by
  have hα : Function.Injective (fun i : Fin 5 => ((i : ℕ) : ZMod 5)) := by decide
  obtain ⟨h1, h2, -⟩ := reedSolomon_mds (F := ZMod 5) (n := 5) (k := 3) (by norm_num) (by norm_num) hα
  refine ⟨h1, ?_⟩
  rw [h2, ZMod.card]
  rfl

/-- Control: with a repeated evaluation point the encoding is not injective: the messages
`(0, 1)` and `(0, 0)` both encode to `(0, 0)` when `α = (0, 0)`. -/
theorem enc_repeated_point :
    enc (F := ZMod 5) (fun _ : Fin 2 => 0) ![0, 1] = enc (fun _ : Fin 2 => 0) ![0, 0] := by
  funext i
  simp [enc, poly, Fin.sum_univ_two]

end ReedSolomon

end GraphClassics.Codes
