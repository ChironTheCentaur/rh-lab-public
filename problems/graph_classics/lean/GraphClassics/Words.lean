import Mathlib.Data.List.PeriodicityLemma
import Mathlib.Data.List.Infix

/-!
# Commuting words and conjugate words (Lyndon–Schützenberger)

Words are `List α`, and the `k`-th power of a word `z` is `(List.replicate k z).flatten`.

* `GraphClassics.Words.append_comm_iff`: two words commute, `xy = yx`, exactly when they are powers
  of a common word;
* `GraphClassics.Words.append_comm_of_pow_eq`: if `x^m = y^n` with `m, n ≥ 1`, then `xy = yx`
  (so `x` and `y` are powers of a common word);
* `GraphClassics.Words.exists_isPrimitive_pow` and `GraphClassics.Words.eq_of_isPrimitive_of_pow_eq`:
  every nonempty word is a power of a primitive word, and that primitive word is unique;
* `GraphClassics.Words.conj_iff` (Lyndon–Schützenberger 1962): for `x ≠ []`, `xz = zy` exactly
  when `x = uv`, `y = vu` and `z = (uv)^k u` for some words `u`, `v` and some `k`.

## Proof

If `xy = yx` and `|x| ≤ |y|`, then `x` is a prefix of `y = x y'`, and cancelling `x` gives
`x y' = y' x`, so induction on `|x| + |y|` applies. For `x^m = y^n`, the word `w = x^m` has periods
`|x|` and `|y|`; when `m = 1` or `n = 1` the claim is immediate, and otherwise
`|w| ≥ |x| + |y|`, so Mathlib's periodicity lemma (Fine–Wilf, `List.HasPeriod.gcd`) gives the
period `d = gcd(|x|, |y|)`. Every letter of `xy` and of `yx` is then `w[i mod d]`. For
conjugates, if `|z| < |x|` then `z` is a prefix of `x = z v` and `y = v z`; otherwise `x` is a
prefix of `z = x z'` and `x z' = z' y`, and induction on `|z|` applies. A word that is not primitive is `z^k` with `k ≥ 2`, so
induction on length gives a primitive root, and two primitive roots of one word commute, so both
are powers of a common word, hence equal to it.
-/

namespace GraphClassics.Words

open List

variable {α : Type*}

/-- Powers of one word add up: `z^k z^l = z^(k + l)`. -/
lemma pow_append_pow (z : List α) (k l : ℕ) :
    (replicate k z).flatten ++ (replicate l z).flatten = (replicate (k + l) z).flatten := by
  rw [replicate_add, flatten_append]

/-- Two powers of a common word commute. -/
lemma pow_append_comm (z : List α) (k l : ℕ) :
    (replicate k z).flatten ++ (replicate l z).flatten =
      (replicate l z).flatten ++ (replicate k z).flatten := by
  rw [pow_append_pow, pow_append_pow, Nat.add_comm]

/-- **Commuting words are powers of a common word.** -/
theorem exists_pow_of_append_comm : ∀ (x y : List α), x ++ y = y ++ x →
    ∃ z : List α, ∃ k l : ℕ, x = (replicate k z).flatten ∧ y = (replicate l z).flatten
  | x, y, h => by
    by_cases hx : x = []
    · exact ⟨y, 0, 1, by simp [hx], by simp⟩
    by_cases hy : y = []
    · exact ⟨x, 1, 0, by simp, by simp [hy]⟩
    rcases le_total x.length y.length with hle | hle
    · have hpre : x <+: y := prefix_of_prefix_length_le (h ▸ prefix_append x y)
        (prefix_append y x) hle
      obtain ⟨y', rfl⟩ := hpre
      have h' : x ++ y' = y' ++ x := by
        simp only [append_assoc, append_cancel_left_eq] at h
        exact h
      have : y'.length < (x ++ y').length := by
        rw [length_append]
        have := length_pos_iff.2 hx
        omega
      obtain ⟨z, k, l, hk, hl⟩ := exists_pow_of_append_comm x y' h'
      exact ⟨z, k, k + l, hk, by rw [hk, hl, pow_append_pow]⟩
    · have hpre : y <+: x := prefix_of_prefix_length_le (h.symm ▸ prefix_append y x)
        (prefix_append x y) hle
      obtain ⟨x', rfl⟩ := hpre
      have h' : x' ++ y = y ++ x' := by
        simp only [append_assoc, append_cancel_left_eq] at h
        exact h
      have : x'.length < (y ++ x').length := by
        rw [length_append]
        have := length_pos_iff.2 hy
        omega
      obtain ⟨z, k, l, hk, hl⟩ := exists_pow_of_append_comm x' y h'
      exact ⟨z, l + k, l, by rw [hk, hl, pow_append_pow], hl⟩
termination_by x y => x.length + y.length

/-- **Two words commute exactly when they are powers of a common word.** -/
theorem append_comm_iff (x y : List α) :
    x ++ y = y ++ x ↔
      ∃ z : List α, ∃ k l : ℕ, x = (replicate k z).flatten ∧ y = (replicate l z).flatten := by
  refine ⟨exists_pow_of_append_comm x y, ?_⟩
  rintro ⟨z, k, l, rfl, rfl⟩
  exact pow_append_comm z k l

/-- A power `x^m` with `m ≥ 1` has period `|x|`. -/
lemma hasPeriod_pow (x : List α) (m : ℕ) : HasPeriod (replicate m x).flatten x.length := by
  rcases m with _ | m
  · simp
  have ht : take x.length (replicate (m + 1) x).flatten = x := by
    rw [replicate_succ, flatten_cons, take_left' rfl]
  have hc : x ++ (replicate (m + 1) x).flatten = (replicate (m + 1) x).flatten ++ x := by
    simpa using pow_append_comm x 1 (m + 1)
  rw [HasPeriod, ht, hc]
  exact prefix_append _ _

/-- In a word of period `d`, the prefixes of lengths divisible by `d` commute. -/
lemma take_append_take_comm {w : List α} {d a b : ℕ} (per : HasPeriod w d) (ha : d ∣ a)
    (hb : d ∣ b) (hab : a + b ≤ w.length) :
    take a w ++ take b w = take b w ++ take a w := by
  have key : ∀ a b, d ∣ a → a + b ≤ w.length → ∀ i < a + b,
      (take a w ++ take b w)[i]? = w[i % d]? := by
    intro a b ha hab i hi
    have hmod := (hasPeriod_iff_forall_getElem?_mod.1 per)
    by_cases hia : i < a
    · rw [getElem?_append_left (by simp; omega), getElem?_take_of_lt hia, hmod i (by omega)]
    · rw [getElem?_append_right (by simp; omega), length_take, Nat.min_eq_left (by omega),
        getElem?_take_of_lt (by omega), hmod (i - a) (by omega)]
      congr 1
      obtain ⟨c, rfl⟩ := ha
      rw [show i = i - d * c + d * c by omega, Nat.add_mul_mod_self_left]
      simp
  apply ext_getElem?
  intro i
  by_cases hi : i < a + b
  · rw [key a b ha hab i hi, key b a hb (by omega) i (by omega)]
  · rw [getElem?_eq_none (by simp; omega), getElem?_eq_none (by simp; omega)]

/-- **If `x^m = y^n` with `m, n ≥ 1`, then `x` and `y` commute.** -/
theorem append_comm_of_pow_eq {x y : List α} {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (h : (replicate m x).flatten = (replicate n y).flatten) : x ++ y = y ++ x := by
  rcases Nat.lt_or_ge m 2 with hm1 | hm2
  · obtain rfl : m = 1 := by omega
    simp only [replicate_one, flatten_singleton] at h
    subst h
    have := pow_append_comm y n 1
    simpa using this
  rcases Nat.lt_or_ge n 2 with hn1 | hn2
  · obtain rfl : n = 1 := by omega
    simp only [replicate_one, flatten_singleton] at h
    subst h
    have := pow_append_comm x 1 m
    simpa using this
  set w := (replicate m x).flatten with hw
  have hlx : w.length = m * x.length := by simp [hw, length_flatten, sum_replicate]
  have hly : w.length = n * y.length := by rw [h]; simp [length_flatten, sum_replicate]
  have px : HasPeriod w x.length := hasPeriod_pow x m
  have py : HasPeriod w y.length := h ▸ hasPeriod_pow y n
  have hlen : x.length + y.length ≤ w.length := by
    have h1 : 2 * x.length ≤ w.length := hlx ▸ Nat.mul_le_mul_right _ hm2
    have h2 : 2 * y.length ≤ w.length := hly ▸ Nat.mul_le_mul_right _ hn2
    omega
  have pd := px.gcd py (by omega)
  have hx : take x.length w = x := by
    rw [hw]
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    rw [replicate_succ, flatten_cons, take_left' rfl]
  have hy : take y.length w = y := by
    rw [h]
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    rw [replicate_succ, flatten_cons, take_left' rfl]
  have := take_append_take_comm pd (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _) hlen
  rwa [hx, hy] at this

/-- One direction of Lyndon–Schützenberger: `xz = zy` with `x ≠ []` forces the form
`x = uv`, `y = vu`, `z = (uv)^k u`. -/
theorem exists_of_conj : ∀ (x y z : List α), x ≠ [] → x ++ z = z ++ y →
    ∃ u v : List α, ∃ k : ℕ, x = u ++ v ∧ y = v ++ u ∧ z = (replicate k (u ++ v)).flatten ++ u
  | x, y, z, hx, h => by
    rcases Nat.lt_or_ge z.length x.length with hlt | hle
    · have hpre : z <+: x := prefix_of_prefix_length_le (h.symm ▸ prefix_append z y)
        (prefix_append x z) hlt.le
      obtain ⟨v, rfl⟩ := hpre
      refine ⟨z, v, 0, rfl, ?_, by simp⟩
      rw [append_assoc] at h
      exact (append_cancel_left h).symm
    · have hpre : x <+: z := prefix_of_prefix_length_le (prefix_append x z)
        (h ▸ prefix_append z y) hle
      obtain ⟨z', rfl⟩ := hpre
      have h' : x ++ z' = z' ++ y := by
        rw [append_assoc] at h
        exact append_cancel_left h
      have : z'.length < (x ++ z').length := by
        rw [length_append]
        have := length_pos_iff.2 hx
        omega
      obtain ⟨u, v, k, rfl, rfl, rfl⟩ := exists_of_conj x y z' hx h'
      refine ⟨u, v, k + 1, rfl, rfl, ?_⟩
      rw [replicate_succ, flatten_cons]
      simp only [append_assoc]
termination_by _ _ z => z.length

/-- **Lyndon–Schützenberger (1962)**: for `x ≠ []`, `xz = zy` exactly when `x = uv`, `y = vu` and
`z = (uv)^k u` for some words `u`, `v` and some `k`. -/
theorem conj_iff {x y z : List α} (hx : x ≠ []) :
    x ++ z = z ++ y ↔
      ∃ u v : List α, ∃ k : ℕ, x = u ++ v ∧ y = v ++ u ∧ z = (replicate k (u ++ v)).flatten ++ u := by
  refine ⟨exists_of_conj x y z hx, ?_⟩
  rintro ⟨u, v, k, rfl, rfl, rfl⟩
  have := pow_append_comm (u ++ v) 1 k
  simp only [replicate_one, flatten_singleton] at this
  rw [← append_assoc, this]
  simp only [append_assoc]

/-- Powers of powers: `(z^j)^k = z^(j k)`. -/
lemma pow_pow (z : List α) (j k : ℕ) :
    (replicate k (replicate j z).flatten).flatten = (replicate (j * k) z).flatten := by
  induction k with
  | zero => simp
  | succ k ih => rw [replicate_succ', flatten_append, ih, flatten_singleton, pow_append_pow,
      Nat.mul_succ]

/-- A word is **primitive** when it is nonempty and not a proper power of another word. -/
def IsPrimitive (w : List α) : Prop :=
  w ≠ [] ∧ ∀ (z : List α) (k : ℕ), w = (replicate k z).flatten → k = 1

/-- **Every nonempty word is a power of a primitive word.** -/
theorem exists_isPrimitive_pow : ∀ (w : List α), w ≠ [] →
    ∃ r : List α, ∃ k : ℕ, IsPrimitive r ∧ w = (replicate k r).flatten
  | w, hw => by
    by_cases hp : IsPrimitive w
    · exact ⟨w, 1, hp, by simp⟩
    obtain ⟨z, k, hzk, hk⟩ : ∃ z k, w = (replicate k z).flatten ∧ k ≠ 1 := by
      by_contra h
      push Not at h
      exact hp ⟨hw, h⟩
    have hk0 : k ≠ 0 := by rintro rfl; simp at hzk; exact hw hzk
    have hz : z ≠ [] := by rintro rfl; simp at hzk; exact hw hzk
    have hlen : w.length = k * z.length := by simp [hzk, length_flatten, sum_replicate]
    have : z.length < w.length := by
      have := length_pos_iff.2 hz
      rw [hlen]
      calc z.length < 2 * z.length := by omega
        _ ≤ k * z.length := Nat.mul_le_mul_right _ (by omega)
    obtain ⟨r, j, hr, rfl⟩ := exists_isPrimitive_pow z hz
    exact ⟨r, j * k, hr, by rw [hzk, pow_pow]⟩
termination_by w => w.length

/-- **The primitive root is unique**: if `r^k = s^l` with `r`, `s` primitive and `k, l ≥ 1`, then
`r = s`. -/
theorem eq_of_isPrimitive_of_pow_eq {r s : List α} {k l : ℕ} (hr : IsPrimitive r)
    (hs : IsPrimitive s) (hk : 1 ≤ k) (hl : 1 ≤ l)
    (h : (replicate k r).flatten = (replicate l s).flatten) : r = s := by
  obtain ⟨z, a, b, ha, hb⟩ := exists_pow_of_append_comm r s (append_comm_of_pow_eq hk hl h)
  have ha1 := hr.2 z a ha
  have hb1 := hs.2 z b hb
  subst ha1 hb1
  simp only [replicate_one, flatten_singleton] at ha hb
  rw [ha, hb]

end GraphClassics.Words
