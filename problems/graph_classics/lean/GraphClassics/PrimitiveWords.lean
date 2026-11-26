import GraphClassics.Words
import Mathlib.Data.Fintype.BigOperators
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Data.List.Rotate
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.GroupAction.Defs

/-!
# Counting primitive words

A word is primitive when it is not a proper power (`GraphClassics.Words.IsPrimitive`). Let `P(n)`
be the number of primitive words of length `n` over a `k`-letter alphabet (`primCount k n`).

* `GraphClassics.PrimitiveWords.sum_primCount`: `∑_{d ∣ n} P(d) = k^n` for `n ≥ 1`;
* `GraphClassics.PrimitiveWords.primCount_eq`: by Möbius inversion,
  `P(n) = ∑_{d ∣ n} μ(d) k^(n/d)` (Gauss's count, the numerator of Witt's necklace formula);
* `GraphClassics.PrimitiveWords.primCount_two_four`: there are 12 primitive binary words of
  length 4.
* `GraphClassics.PrimitiveWords.lyndonCount_mul`: rotation (`ZMod n` acting on `List.Vector`)
  acts freely on primitive words and keeps them primitive, so the number `L(n)` of aperiodic
  necklaces (rotation classes of primitive words, i.e. Lyndon words) satisfies `n · L(n) = P(n)`;
* `GraphClassics.PrimitiveWords.lyndonCount_mul_eq` (Witt's necklace formula, Moreau 1872):
  `n · L(n) = ∑_{d ∣ n} μ(d) k^(n/d)`; and `lyndonCount_two_four`: `L(4) = 3` for `k = 2`.

## Proof

Every nonempty word is `r^j` for a unique primitive word `r` (`GraphClassics.Words`), and `|r|`
divides the length. So the words of length `n` whose primitive root has length `d ∣ n` correspond
to the primitive words of length `d` through `r ↦ r^(n/d)`, which gives the divisor sum. Mathlib's
Möbius inversion (`ArithmeticFunction.sum_eq_iff_sum_smul_moebius_eq`) inverts it. If a rotation
by `0 < j < n` fixed a primitive word `uv` (`|u| = j`), then `uv = vu`, so `u` and `v` are powers
of one word and so is `uv`, with exponent at least 2. Conversely `z^c` (`c ≥ 2`) is fixed by
rotation by `|z|`, and rotations commute, so a rotation of a primitive word is primitive. Each
class of primitive words is therefore a free orbit of size `n`.
-/

namespace GraphClassics.PrimitiveWords

open Finset List GraphClassics.Words

variable {α : Type*}

lemma length_pow (r : List α) (j : ℕ) : ((replicate j r).flatten).length = j * r.length := by
  simp [length_flatten, sum_replicate]

open Classical in
/-- The primitive root of a nonempty word. -/
noncomputable def root (w : List α) : List α :=
  if h : w ≠ [] then Classical.choose (exists_isPrimitive_pow w h) else []

lemma root_spec {w : List α} (hw : w ≠ []) :
    IsPrimitive (root w) ∧ ∃ j, w = (replicate j (root w)).flatten := by
  unfold root
  split_ifs
  obtain ⟨j, h1, h2⟩ := Classical.choose_spec (exists_isPrimitive_pow w hw)
  exact ⟨h1, j, h2⟩

/-- The primitive root of `r^j` (`r` primitive, `j ≥ 1`) is `r`. -/
lemma root_pow {r : List α} (hr : IsPrimitive r) {j : ℕ} (hj : 1 ≤ j) :
    root ((replicate j r).flatten) = r := by
  have hw : (replicate j r).flatten ≠ [] := by
    have h1 := length_pos_iff.2 hr.1
    have : 0 < ((replicate j r).flatten).length := by
      rw [length_pow]; exact Nat.mul_pos (by omega) h1
    exact ne_nil_of_length_pos this
  obtain ⟨hp, i, hi⟩ := root_spec hw
  have hi1 : 1 ≤ i := by
    rcases i with _ | i
    · rw [replicate_zero, flatten_nil] at hi; exact absurd hi hw
    · omega
  exact eq_of_isPrimitive_of_pow_eq hp hr hi1 hj hi.symm

open Classical in
/-- The number of primitive words of length `d` over `Fin k`. -/
noncomputable def primCount (k d : ℕ) : ℕ :=
  #{v : List.Vector (Fin k) d | IsPrimitive v.toList}

/-- **Every word of length `n ≥ 1` is a power of a primitive word of length dividing `n`**:
`∑_{d ∣ n} P(d) = k^n`. -/
theorem sum_primCount (k : ℕ) {n : ℕ} (hn : 0 < n) :
    ∑ d ∈ n.divisors, primCount k d = k ^ n := by
  classical
  have hne : ∀ v : List.Vector (Fin k) n, v.toList ≠ [] := fun v h => by
    have := congrArg List.length h
    rw [v.toList_length] at this
    simp at this
    omega
  have hcard : k ^ n = #(univ : Finset (List.Vector (Fin k) n)) := by
    rw [card_univ, card_vector, Fintype.card_fin]
  rw [hcard, card_eq_sum_card_fiberwise (f := fun v => (root v.toList).length) (t := n.divisors)
    fun v _ => ?_]
  · refine sum_congr rfl fun d hd => ?_
    have hdn : d ∣ n := Nat.dvd_of_mem_divisors hd
    have hd0 : 0 < d := Nat.pos_of_mem_divisors hd
    have hq : 1 ≤ n / d := Nat.div_pos (Nat.le_of_dvd hn hdn) hd0
    unfold primCount
    refine card_bij (fun r _ => (⟨(replicate (n / d) r.toList).flatten, by
      rw [length_pow, r.toList_length, Nat.div_mul_cancel hdn]⟩ : List.Vector (Fin k) n)) ?_ ?_ ?_
    · intro r hr
      replace hr : IsPrimitive r.toList := (Finset.mem_filter.mp hr).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      change (root (replicate (n / d) r.toList).flatten).length = d
      rw [root_pow hr hq, r.toList_length]
    · intro r hr s hs h
      replace hr : IsPrimitive r.toList := (Finset.mem_filter.mp hr).2
      replace hs : IsPrimitive s.toList := (Finset.mem_filter.mp hs).2
      have := congrArg List.Vector.toList h
      simp only [List.Vector.toList_mk] at this
      exact List.Vector.eq _ _ (eq_of_isPrimitive_of_pow_eq hr hs hq hq this)
    · intro v hv
      replace hv : (root v.toList).length = d := (Finset.mem_filter.mp hv).2
      obtain ⟨hp, j, hj⟩ := root_spec (hne v)
      have hlen := congrArg List.length hj
      rw [length_pow, v.toList_length, hv] at hlen
      have hjq : j = n / d := by
        rw [hlen, Nat.mul_div_cancel _ hd0]
      refine ⟨⟨root v.toList, hv⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩,
        List.Vector.eq _ _ ?_⟩
      rw [List.Vector.toList_mk, ← hjq]
      exact hj.symm
  · obtain ⟨-, j, hj⟩ := root_spec (hne v)
    have hlen := congrArg List.length hj
    rw [length_pow, v.toList_length] at hlen
    exact Nat.mem_divisors.mpr ⟨Dvd.intro_left _ hlen.symm, hn.ne'⟩

open ArithmeticFunction in
/-- **Gauss's count of primitive words**: `P(n) = ∑_{d ∣ n} μ(d) k^(n/d)` for `n ≥ 1`. -/
theorem primCount_eq (k : ℕ) {n : ℕ} (hn : 0 < n) :
    (primCount k n : ℤ) = ∑ d ∈ n.divisors, moebius d * (k : ℤ) ^ (n / d) := by
  have h := (sum_eq_iff_sum_smul_moebius_eq (f := fun d => (primCount k d : ℤ))
    (g := fun n => (k : ℤ) ^ n)).1 (fun m hm => by exact_mod_cast sum_primCount k hm) n hn
  rw [← h, Nat.sum_divisorsAntidiagonal (fun a b => (moebius a : ℤ) • (k : ℤ) ^ b)]
  simp only [smul_eq_mul]

/-- There are 12 primitive binary words of length 4 (all 16 but `0000`, `1111`, `0101`, `1010`). -/
theorem primCount_two_four : primCount 2 4 = 12 := by
  have h1 := sum_primCount 2 (n := 1) (by norm_num)
  have h2 := sum_primCount 2 (n := 2) (by norm_num)
  have h4 := sum_primCount 2 (n := 4) (by norm_num)
  rw [show (1 : ℕ).divisors = {1} by decide] at h1
  rw [show (2 : ℕ).divisors = {1, 2} by decide] at h2
  rw [show (4 : ℕ).divisors = {1, 2, 4} by decide] at h4
  simp only [Finset.sum_singleton] at h1
  rw [Finset.sum_insert (by decide), Finset.sum_singleton] at h2
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton] at h4
  omega

/-! ### Aperiodic necklaces (Lyndon words) -/

/-- Rotation of words of length `n`: `j +ᵥ v` is `v` rotated left by `j`. -/
instance rotAction (n : ℕ) [NeZero n] : AddAction (ZMod n) (List.Vector α n) where
  vadd j v := ⟨v.toList.rotate j.val, by rw [List.length_rotate, v.toList_length]⟩
  zero_vadd v := List.Vector.eq _ _ (by
    change v.toList.rotate (0 : ZMod n).val = v.toList
    rw [ZMod.val_zero, List.rotate_zero])
  add_vadd j₁ j₂ v := List.Vector.eq _ _ (by
    change v.toList.rotate (j₁ + j₂).val = (v.toList.rotate j₂.val).rotate j₁.val
    have h := List.rotate_mod v.toList (j₂.val + j₁.val)
    rw [v.toList_length] at h
    rw [List.rotate_rotate, ZMod.val_add, add_comm j₁.val, h])

lemma toList_vadd {n : ℕ} [NeZero n] (j : ZMod n) (v : List.Vector α n) :
    (j +ᵥ v).toList = v.toList.rotate j.val :=
  rfl

/-- Rotation acts freely on primitive words. -/
lemma eq_zero_of_vadd_eq {n : ℕ} [NeZero n] {v : List.Vector α n} (hv : IsPrimitive v.toList)
    {j : ZMod n} (h : j +ᵥ v = v) : j = 0 := by
  by_contra hj
  have hj0 : j.val ≠ 0 := fun h0 => hj ((ZMod.val_eq_zero j).mp h0)
  have hjn : j.val < n := ZMod.val_lt j
  have h' := congrArg List.Vector.toList h
  rw [toList_vadd, List.rotate_eq_drop_append_take (by rw [v.toList_length]; omega)] at h'
  have hcomm : v.toList.take j.val ++ v.toList.drop j.val =
      v.toList.drop j.val ++ v.toList.take j.val := by
    rw [List.take_append_drop]; exact h'.symm
  obtain ⟨z, a, b, ha, hb⟩ := exists_pow_of_append_comm _ _ hcomm
  have hw : v.toList = (replicate (a + b) z).flatten := by
    rw [← pow_append_pow, ← ha, ← hb, List.take_append_drop]
  have hab := hv.2 z (a + b) hw
  have hta : (v.toList.take j.val).length = j.val := by
    rw [List.length_take, v.toList_length]; omega
  have hdb : (v.toList.drop j.val).length = n - j.val := by
    rw [List.length_drop, v.toList_length]
  rcases Nat.add_eq_one_iff.mp hab with ⟨rfl, -⟩ | ⟨-, rfl⟩
  · rw [ha] at hta; simp at hta; omega
  · rw [hb] at hdb; simp at hdb; omega

/-- Rotating a primitive word gives a primitive word. -/
lemma isPrimitive_vadd {n : ℕ} [NeZero n] {v : List.Vector α n} (hv : IsPrimitive v.toList)
    (j : ZMod n) : IsPrimitive (j +ᵥ v).toList := by
  have hne : (j +ᵥ v).toList ≠ [] := by
    intro h
    have := congrArg List.length h
    rw [List.Vector.toList_length] at this
    exact NeZero.ne n (by simpa using this)
  by_contra hp
  obtain ⟨z, c, hzc, hc⟩ : ∃ z c, (j +ᵥ v).toList = (replicate c z).flatten ∧ c ≠ 1 := by
    by_contra h
    push Not at h
    exact hp ⟨hne, h⟩
  have hlen := congrArg List.length hzc
  rw [List.Vector.toList_length, length_pow] at hlen
  have hz : 0 < z.length := by
    rcases Nat.eq_zero_or_pos z.length with h | h
    · rw [h] at hlen; simp at hlen; exact absurd hlen (NeZero.ne n)
    · exact h
  have hc2 : 2 ≤ c := by
    rcases c with _ | _ | c
    · simp at hlen; exact absurd hlen (NeZero.ne n)
    · exact absurd rfl hc
    · omega
  have hzn : z.length < n := by
    rw [hlen]
    calc z.length < 2 * z.length := by omega
      _ ≤ c * z.length := Nat.mul_le_mul_right _ hc2
  -- rotation by `|z|` fixes `z^c`
  have hfix : (z.length : ZMod n) +ᵥ (j +ᵥ v) = j +ᵥ v := by
    refine List.Vector.eq _ _ ?_
    rw [toList_vadd, ZMod.val_natCast, Nat.mod_eq_of_lt hzn, hzc]
    obtain ⟨c', rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
    rw [replicate_succ, flatten_cons, List.rotate_append_length_eq]
    have := pow_append_comm z c' 1
    simpa using this
  have h2 : (z.length : ZMod n) +ᵥ v = v := by
    have := congrArg (fun w => (-j) +ᵥ w) hfix
    simp only [← add_vadd] at this
    rwa [add_comm (z.length : ZMod n) j, neg_add_cancel_left, neg_add_cancel, zero_vadd] at this
  have h3 := eq_zero_of_vadd_eq hv h2
  rw [ZMod.natCast_eq_zero_iff] at h3
  exact absurd (Nat.le_of_dvd hz h3) (by omega)

open Classical in
/-- The number of aperiodic necklaces (rotation classes of primitive words, i.e. Lyndon words)
of length `n` over `Fin k`. -/
noncomputable def lyndonCount (k n : ℕ) [NeZero n] : ℕ :=
  #((univ.filter fun v : List.Vector (Fin k) n => IsPrimitive v.toList).image
    (Quotient.mk (AddAction.orbitRel (ZMod n) (List.Vector (Fin k) n))))

/-- Each aperiodic necklace contains exactly `n` primitive words: `n · L(n) = P(n)`. -/
theorem lyndonCount_mul (k n : ℕ) [NeZero n] : lyndonCount k n * n = primCount k n := by
  classical
  set S := univ.filter fun v : List.Vector (Fin k) n => IsPrimitive v.toList
  let π := Quotient.mk (AddAction.orbitRel (ZMod n) (List.Vector (Fin k) n))
  have hP : primCount k n = #S := by unfold primCount; rfl
  rw [hP, card_eq_sum_card_image π S]
  unfold lyndonCount
  rw [← smul_eq_mul, ← sum_const]
  refine sum_congr rfl fun ω hω => ?_
  obtain ⟨w, hwS, rfl⟩ := mem_image.mp hω
  have hw : IsPrimitive w.toList := (mem_filter.mp hwS).2
  refine (ZMod.card n).symm.trans ?_
  rw [← card_univ]
  refine card_bij (fun j _ => j +ᵥ w) (fun j _ => ?_) (fun j₁ _ j₂ _ h => ?_) (fun v hv => ?_)
  · refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, isPrimitive_vadd hw j⟩, ?_⟩
    exact Quotient.sound ⟨j, rfl⟩
  · have : (j₁ - j₂) +ᵥ w = w := by
      rw [sub_eq_add_neg, add_comm, ← vadd_vadd, h, vadd_vadd, neg_add_cancel, zero_vadd]
    exact sub_eq_zero.mp (eq_zero_of_vadd_eq hw this)
  · obtain ⟨j, hj⟩ := Quotient.exact (mem_filter.mp hv).2
    exact ⟨j, mem_univ _, hj⟩

open ArithmeticFunction in
/-- **Witt's necklace formula** (Moreau 1872): the number `L(n)` of aperiodic necklaces of length
`n ≥ 1` in `k` colours satisfies `n · L(n) = ∑_{d ∣ n} μ(d) k^(n/d)`. -/
theorem lyndonCount_mul_eq (k n : ℕ) [NeZero n] :
    (lyndonCount k n * n : ℤ) = ∑ d ∈ n.divisors, moebius d * (k : ℤ) ^ (n / d) := by
  rw [← primCount_eq k (Nat.pos_of_ne_zero (NeZero.ne n))]
  exact_mod_cast lyndonCount_mul k n

/-- There are 3 binary Lyndon words of length 4 (`0001`, `0011`, `0111`). -/
theorem lyndonCount_two_four : lyndonCount 2 4 = 3 := by
  have := lyndonCount_mul 2 4
  rw [primCount_two_four] at this
  omega

end GraphClassics.PrimitiveWords
