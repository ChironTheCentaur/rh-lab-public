import GraphClassics.LongCycleGap
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Paths of every length in a cycle with a chord

Let `H` be the cycle `0, 1, …, n - 1` (vertices `ZMod n`) with one chord `{0, r}`,
`2 ≤ r ≤ n - 2`, and let the vertices be coloured with two colours, both used. Then for every
`ℓ` with `1 ≤ ℓ < n` there is a path of length `ℓ` whose ends have different colours, unless every
edge of `H` joins the two colours, that is `H` is bipartite with the colour classes as its sides
(Bondy–Simonovits 1974; Verstraëte 2000, Lemma 2): `GraphClassics.ThetaPaths.exists_path_or_bipartite`.

This is the path lemma behind the Bondy–Simonovits theorem on even cycles.

## Proof

Suppose some length `L` is missed and let `m` be the least length of a missing *arc* (a path along
the cycle). The colouring `c` is then `m`-periodic, `m ∣ n` (by Bézout, `c` is `gcd(m, n)`-periodic,
and a shorter period would contradict minimality), `2 ≤ m ≤ n / 2`, and every length not divisible by
`m` is an arc. So `L = t m` with `1 ≤ t ≤ n / m - 1`. Paths through the chord give these lengths:

* if `r ≤ m` (or symmetrically `r ≥ n - m`), an arc of length `m + r - 1` with differently coloured
  ends turns into the path `j, …, 0, r, r + 1, …, j + t m + r - 1`;
* if `m < r < n - m`, a path `j, …, 0, r, r - 1, …` or `j + m, …, 0, r, r + 1, …` of length `m` with
  differently coloured ends extends by blocks of `m` at both ends to every length `t m`. If no such
  path exists, the colouring satisfies `c (v + 2) = c v` on a window of `m` consecutive vertices, hence
  everywhere, so `m = 2`, the colours alternate along the cycle and the chord joins the two colours.

Paths are built as maps `p : ℕ → ℤ` read modulo `n`, whose values lie in a window of `n` consecutive
integers.
-/

set_option linter.unusedSectionVars false

namespace GraphClassics.ThetaPaths

open Finset SimpleGraph GraphClassics.Ore GraphClassics.LongCycle

/-- `p 0, …, p ℓ` (read modulo `n`) is a path of the cycle `ℤ / n` with the chord `{0, r}`. -/
structure ZPath (n r : ℕ) (p : ℕ → ℤ) (ℓ : ℕ) : Prop where
  adj : ∀ i < ℓ, p (i + 1) = p i + 1 ∨ p i = p (i + 1) + 1 ∨ (p i = 0 ∧ p (i + 1) = r) ∨
    (p i = r ∧ p (i + 1) = 0)
  inj : ∀ i ≤ ℓ, ∀ j ≤ ℓ, (p i : ZMod n) = (p j : ZMod n) → i = j

/-- A path of length `ℓ` whose ends get different colours. -/
def Good (n r : ℕ) (c : ℤ → Bool) (ℓ : ℕ) : Prop :=
  ∃ p, ZPath n r p ℓ ∧ c (p 0) ≠ c (p ℓ)

/-- Distinct integers in a window of `n` consecutive integers are distinct modulo `n`. -/
lemma inj_of_window {n : ℕ} {p : ℕ → ℤ} {ℓ : ℕ} (c₀ : ℤ)
    (hw : ∀ i ≤ ℓ, c₀ ≤ p i ∧ p i < c₀ + n) (hinj : ∀ i ≤ ℓ, ∀ j ≤ ℓ, p i = p j → i = j) :
    ∀ i ≤ ℓ, ∀ j ≤ ℓ, (p i : ZMod n) = (p j : ZMod n) → i = j := by
  intro i hi j hj h
  refine hinj i hi j hj ?_
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at h
  obtain ⟨k, hk⟩ := h
  have h1 := hw i hi
  have h2 := hw j hj
  rcases lt_trichotomy k 0 with hk0 | rfl | hk0
  · have : (n : ℤ) * k ≤ -n := by nlinarith
    omega
  · rw [mul_zero] at hk
    omega
  · have : (n : ℤ) ≤ n * k := by nlinarith
    omega

/-- Periodicity along multiples. -/
lemma periodic_mul {c : ℤ → Bool} {m : ℤ} (h : ∀ z, c (z + m) = c z) (z k : ℤ) :
    c (z + m * k) = c z := by
  induction k using Int.induction_on generalizing z with
  | zero => simp
  | succ k ih => rw [mul_add, mul_one, ← add_assoc, h, ih]
  | pred k ih =>
    have h1 := h (z + m * (-(k : ℤ) - 1))
    rw [show z + m * (-(k : ℤ) - 1) + m = z + m * -(k : ℤ) by ring, ih] at h1
    exact h1.symm

/-- An arc: `a, a + 1, …, a + ℓ`. -/
lemma good_arc {n r : ℕ} {c : ℤ → Bool} {ℓ : ℕ} (hℓ : ℓ < n) {a : ℤ} (ha : c a ≠ c (a + ℓ)) :
    Good n r c ℓ := by
  refine ⟨fun i => a + i, ⟨fun i _ => Or.inl (by push_cast; ring), ?_⟩, by simpa using ha⟩
  exact inj_of_window a (fun i hi => ⟨by omega, by omega⟩) (fun i _ j _ h => by simpa using h)

/-- Representatives of residues modulo `m` in `(-m, 0]`. -/
lemma exists_rep_neg {c : ℤ → Bool} {m : ℕ} (hm : 0 < m) (hper : ∀ z, c (z + m) = c z) (a : ℤ) :
    ∃ J : ℕ, J < m ∧ ∀ z, c (a + z) = c (-J + z) := by
  have h1 := Int.emod_nonneg (-a) (by omega : (m : ℤ) ≠ 0)
  have h2 := Int.emod_lt_of_pos (-a) (by omega : (0 : ℤ) < m)
  have h3 := Int.emod_add_mul_ediv (-a) m
  refine ⟨((-a) % m).toNat, by omega, fun z => ?_⟩
  have := periodic_mul hper (-(((-a) % m).toNat : ℤ) + z) (-((-a) / m))
  rw [← this]
  congr 1
  rw [Int.toNat_of_nonneg h1]
  linarith

/-- Representatives of residues modulo `m` in `[0, m)`. -/
lemma exists_rep_pos {c : ℤ → Bool} {m : ℕ} (hm : 0 < m) (hper : ∀ z, c (z + m) = c z) (a : ℤ) :
    ∃ J : ℕ, J < m ∧ ∀ z, c (a + z) = c (J + z) := by
  have h1 := Int.emod_nonneg a (by omega : (m : ℤ) ≠ 0)
  have h2 := Int.emod_lt_of_pos a (by omega : (0 : ℤ) < m)
  have h3 := Int.emod_add_mul_ediv a m
  refine ⟨(a % m).toNat, by omega, fun z => ?_⟩
  have := periodic_mul hper (((a % m).toNat : ℤ) + z) (a / m)
  rw [← this]
  congr 1
  rw [Int.toNat_of_nonneg h1]
  linarith

/-- Splitting `t - 1` blocks of `m` between two ends with room `X` and `Y`. -/
lemma exists_split {m X Y q t : ℕ} (hm : 0 < m) (hXY : X + Y + m + 1 = m * q) (ht : 1 ≤ t)
    (htq : t + 1 ≤ q) : ∃ a b, a + b + 1 = t ∧ a * m ≤ X ∧ b * m ≤ Y := by
  obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
  have hq : (s + 2) * m ≤ q * m := Nat.mul_le_mul_right _ (by omega)
  have hq' : s * m + 2 * m ≤ m * q := by rw [Nat.mul_comm m q]; nlinarith
  by_cases h : s * m ≤ X
  · exact ⟨s, 0, by omega, h, by simp⟩
  · have hD := Nat.div_mul_le_self X m
    have hX : X < X / m * m + m := by
      have := Nat.lt_div_mul_add (a := X) hm
      omega
    have hDs : X / m < s := by
      by_contra h'
      exact h ((Nat.mul_le_mul_right m (by omega : s ≤ X / m)).trans hD)
    refine ⟨X / m, s - X / m, by omega, hD, ?_⟩
    rw [Nat.sub_mul]
    have : X / m * m ≤ s * m := Nat.mul_le_mul_right _ hDs.le
    omega

/-- The short-chord path `-J, …, 0, r, r + 1, …` of length `m t`. -/
lemma good_short {n r m t J : ℕ} {c : ℤ → Bool} (hper : ∀ z, c (z + m) = c z) (hr2 : 2 ≤ r)
    (hrm : r ≤ m) (hJ : J < m) (ht : 1 ≤ t) (htn : m * t + m ≤ n)
    (hc : c (-J) ≠ c (-J + m + r - 1)) : Good n r c (m * t) := by
  have hmt : m ≤ m * t := Nat.le_mul_of_pos_right m ht
  refine ⟨fun i => if i ≤ J then (i : ℤ) - J else r + i - J - 1, ⟨fun i hi => ?_, ?_⟩, ?_⟩
  · split_ifs <;> omega
  · refine inj_of_window (-J) (fun i hi => ?_) (fun i hi j hj h => ?_)
    · split_ifs <;> omega
    · split_ifs at h <;> omega
  · have hnot : ¬ m * t ≤ J := by omega
    simp only [Nat.zero_le, ↓reduceIte, hnot]
    have := periodic_mul hper (-J + m + r - 1) ((t : ℤ) - 1)
    rw [show -(J : ℤ) + m + r - 1 + m * ((t : ℤ) - 1) = r + ((m * t : ℕ) : ℤ) - J - 1 by
      push_cast; ring] at this
    rw [this]
    simpa using hc

/-- The mirrored short-chord path `J, …, 0, r, r - 1, …` of length `m t`. -/
lemma good_short_rev {n r m t J : ℕ} {c : ℤ → Bool} (hper : ∀ z, c (z + m) = c z)
    (hnper : ∀ z, c (z + n) = c z) (hrn : r + 2 ≤ n) (hrm : n ≤ r + m) (hJ : J < m) (ht : 1 ≤ t)
    (htn : m * t + m ≤ n) (hc : c J ≠ c (J - m - (n - r : ℕ) + 1)) : Good n r c (m * t) := by
  have hmt : m ≤ m * t := Nat.le_mul_of_pos_right m ht
  refine ⟨fun i => if i ≤ J then (J : ℤ) - i else r - i + J + 1, ⟨fun i hi => ?_, ?_⟩, ?_⟩
  · split_ifs <;> omega
  · refine inj_of_window 0 (fun i hi => ?_) (fun i hi j hj h => ?_)
    · split_ifs <;> omega
    · split_ifs at h <;> omega
  · have hnot : ¬ m * t ≤ J := by omega
    simp only [Nat.zero_le, ↓reduceIte, hnot]
    have h1 := periodic_mul hper ((J : ℤ) - m - (n - r : ℕ) + 1) (1 - (t : ℤ))
    have h2 := hnper ((J : ℤ) - m - (n - r : ℕ) + 1 + m * (1 - (t : ℤ)))
    rw [h1] at h2
    rw [show (J : ℤ) - m - ((n - r : ℕ) : ℤ) + 1 + m * (1 - (t : ℤ)) + n =
      r - ((m * t : ℕ) : ℤ) + J + 1 by push_cast [Nat.cast_sub (by omega : r ≤ n)]; ring] at h2
    rw [h2]
    simpa using hc

/-- The long-chord path `-J - A, …, 0, r, r - 1, …` with `A = a m`. -/
lemma good_P1 {n r m J a b : ℕ} {c : ℤ → Bool} (hper : ∀ z, c (z + m) = c z) (hmr : m < r)
    (hJ : J < m) (ha : a * m + r + 1 + J ≤ n) (hb : b * m + m ≤ r + J)
    (hc : c (-J) ≠ c (r + J - m + 1)) : Good n r c (m * (1 + a + b)) := by
  have hℓ : m * (1 + a + b) = m + a * m + b * m := by ring
  rw [hℓ]
  set A := a * m with hA
  set B := b * m with hB
  refine ⟨fun i => if i ≤ J + A then (i : ℤ) - J - A else r - i + J + A + 1,
    ⟨fun i hi => ?_, ?_⟩, ?_⟩
  · split_ifs <;> omega
  · refine inj_of_window ((r : ℤ) - n + 1) (fun i hi => ?_) (fun i hi j hj h => ?_)
    · split_ifs <;> omega
    · split_ifs at h <;> omega
  · have hnot : ¬ m + A + B ≤ J + A := by omega
    simp only [Nat.zero_le, ↓reduceIte, hnot]
    have h1 := periodic_mul hper (-J) (-(a : ℤ))
    have h2 := periodic_mul hper (r + J - m + 1) (-(b : ℤ))
    rw [show -(J : ℤ) + m * -(a : ℤ) = (((0 : ℕ) : ℤ)) - J - (A : ℕ) by rw [hA]; push_cast; ring]
      at h1
    rw [show (r : ℤ) + J - m + 1 + m * -(b : ℤ) = r - ((m + A + B : ℕ) : ℤ) + J + (A : ℕ) + 1 by
      rw [hA, hB]; push_cast; ring] at h2
    rw [h1, h2]
    exact hc

/-- The long-chord path `m - J + A, …, 0, r, r + 1, …` with `A = a m`. -/
lemma good_P2 {n r m J a b : ℕ} {c : ℤ → Bool} (hper : ∀ z, c (z + m) = c z)
    (hJ1 : 1 ≤ J) (hJ : J ≤ m) (ha : a * m + m + 1 ≤ r + J) (hb : b * m + r + J ≤ n)
    (hc : c (-J) ≠ c (r + J - 1)) : Good n r c (m * (1 + a + b)) := by
  have hℓ : m * (1 + a + b) = m + a * m + b * m := by ring
  rw [hℓ]
  set A := a * m with hA
  set B := b * m with hB
  refine ⟨fun i => if i ≤ m - J + A then ((m - J + A : ℕ) : ℤ) - i
    else r + i - (m - J + A : ℕ) - 1, ⟨fun i hi => ?_, ?_⟩, ?_⟩
  · split_ifs <;> omega
  · refine inj_of_window 0 (fun i hi => ?_) (fun i hi j hj h => ?_)
    · split_ifs <;> omega
    · split_ifs at h <;> omega
  · have hnot : ¬ m + A + B ≤ m - J + A := by omega
    simp only [Nat.zero_le, ↓reduceIte, hnot]
    have h1 := periodic_mul hper (-J) (1 + (a : ℤ))
    have h2 := periodic_mul hper (r + J - 1) (b : ℤ)
    rw [show -(J : ℤ) + m * (1 + (a : ℤ)) = ((m - J + A : ℕ) : ℤ) - ((0 : ℕ) : ℤ) by
      rw [hA]; push_cast [Nat.cast_sub hJ]; ring] at h1
    rw [show (r : ℤ) + J - 1 + m * (b : ℤ) = r + ((m + A + B : ℕ) : ℤ) - (m - J + A : ℕ) - 1 by
      rw [hA, hB]; push_cast [Nat.cast_sub hJ]; ring] at h2
    rw [h1, h2]
    exact hc

/-- An arc of length `ℓ` (along the cycle) whose ends get different colours. -/
def Arc (c : ℤ → Bool) (ℓ : ℕ) : Prop := ∃ a : ℤ, c a ≠ c (a + ℓ)

lemma not_dvd_add_sub {m s : ℕ} (hs1 : 2 ≤ s) (hsm : s ≤ m) : ¬ m ∣ m + s - 1 := by
  intro h
  have h' : m ∣ s - 1 :=
    (Nat.dvd_add_right (dvd_refl m)).mp (by rwa [show m + (s - 1) = m + s - 1 by omega])
  have := Nat.le_of_dvd (by omega) h'
  omega

/-- The colouring forced when some length `L` is missed: the colours alternate along the cycle and
the chord joins the two colours. -/
lemma main {n r : ℕ} (hr2 : 2 ≤ r) (hrn : r + 2 ≤ n) {c : ℤ → Bool}
    (hnper : ∀ z, c (z + n) = c z) (hnc : ∃ z w, c z ≠ c w) {L : ℕ} (hL1 : 1 ≤ L) (hLn : L < n)
    (hnot : ¬ Good n r c L) : (∀ z, c z ≠ c (z + 1)) ∧ c 0 ≠ c r := by
  classical
  have hex : ∃ ℓ, 1 ≤ ℓ ∧ ¬ Arc c ℓ := ⟨L, hL1, fun ⟨a, ha⟩ => hnot (good_arc hLn ha)⟩
  obtain ⟨hm1, hnarc⟩ := Nat.find_spec hex
  set m := Nat.find hex with hmdef
  have hmin : ∀ ℓ, 1 ≤ ℓ → ℓ < m → Arc c ℓ := fun ℓ h1 h2 => by
    by_contra h
    exact Nat.find_min hex h2 ⟨h1, h⟩
  have hper : ∀ z, c (z + m) = c z := fun z => by
    by_contra h
    exact hnarc ⟨z, Ne.symm h⟩
  have harc : ∀ ℓ, ¬ m ∣ ℓ → Arc c ℓ := by
    intro ℓ hℓ
    have h1 : 1 ≤ ℓ % m := by
      rcases Nat.eq_zero_or_pos (ℓ % m) with h | h
      · exact absurd (Nat.dvd_of_mod_eq_zero h) hℓ
      · exact h
    obtain ⟨a, ha⟩ := hmin (ℓ % m) h1 (Nat.mod_lt _ (by omega))
    refine ⟨a, ?_⟩
    have e : (ℓ : ℤ) = ((ℓ % m : ℕ) : ℤ) + m * ((ℓ / m : ℕ) : ℤ) := by
      exact_mod_cast (Nat.mod_add_div ℓ m).symm
    rw [e, ← add_assoc, periodic_mul hper]
    exact ha
  have hmn : m ∣ n := by
    by_contra h
    obtain ⟨a, ha⟩ := harc n h
    exact ha (hnper a).symm
  have hm2 : 2 ≤ m := by
    by_contra h
    have hm : m = 1 := by omega
    obtain ⟨z, w, hzw⟩ := hnc
    have key : ∀ z, c z = c 0 := fun z => by
      have := periodic_mul hper 0 z
      rw [hm] at this
      simpa using this
    exact hzw ((key z).trans (key w).symm)
  have hLm : m ∣ L := by
    by_contra h
    obtain ⟨a, ha⟩ := harc L h
    exact hnot (good_arc hLn ha)
  obtain ⟨t, rfl⟩ := hLm
  obtain ⟨q, hq⟩ := hmn
  have ht1 : 1 ≤ t := by
    rcases Nat.eq_zero_or_pos t with h | h
    · simp [h] at hL1
    · exact h
  have htq : t + 1 ≤ q := by
    by_contra h
    have := Nat.mul_le_mul_left m (show q ≤ t by omega)
    omega
  have htn : m * t + m ≤ n := by
    have := Nat.mul_le_mul_left m htq
    rw [Nat.mul_add, Nat.mul_one] at this
    omega
  by_cases hA : r ≤ m
  · exfalso
    obtain ⟨a, ha⟩ := harc (m + r - 1) (not_dvd_add_sub hr2 hA)
    obtain ⟨J, hJ, hJc⟩ := exists_rep_neg (by omega) hper a
    have hc : c (-J) ≠ c (-J + m + r - 1) := by
      have e1 := hJc 0
      have e2 := hJc ((m + r - 1 : ℕ) : ℤ)
      rw [add_zero, add_zero] at e1
      rw [show (-(J : ℤ) + ((m + r - 1 : ℕ) : ℤ)) = -J + m + r - 1 by
        push_cast [show 1 ≤ m + r by omega]; ring] at e2
      rw [← e1, ← e2]
      exact ha
    exact hnot (good_short hper hr2 hA hJ ht1 htn hc)
  by_cases hB : n ≤ r + m
  · exfalso
    obtain ⟨b, hb⟩ := harc (m + (n - r) - 1) (not_dvd_add_sub (by omega) (by omega))
    obtain ⟨J, hJ, hJc⟩ := exists_rep_pos (by omega) hper (b + ((m + (n - r) - 1 : ℕ) : ℤ))
    have hc : c J ≠ c (J - m - (n - r : ℕ) + 1) := by
      have e1 := hJc 0
      have e2 := hJc (-((m + (n - r) - 1 : ℕ) : ℤ))
      rw [add_zero, add_zero] at e1
      rw [show b + ((m + (n - r) - 1 : ℕ) : ℤ) + -((m + (n - r) - 1 : ℕ) : ℤ) = b by ring,
        show (J : ℤ) + -((m + (n - r) - 1 : ℕ) : ℤ) = J - m - (n - r : ℕ) + 1 by
          push_cast [show 1 ≤ m + (n - r) by omega, show r ≤ n by omega]; ring] at e2
      rw [← e1, ← e2]
      exact Ne.symm hb
    exact hnot (good_short_rev hper hnper hrn hB hJ ht1 htn hc)
  push Not at hA hB
  by_cases hC1 : ∃ J < m, c (-J) ≠ c (r + J - m + 1)
  · exfalso
    obtain ⟨J, hJ, hc⟩ := hC1
    obtain ⟨a, b, hab, ha, hb⟩ := exists_split (m := m) (X := n - r - 1 - J) (Y := r + J - m)
      (by omega) (by omega) ht1 htq
    subst hab
    have := good_P1 (n := n) hper hA hJ (a := a) (b := b) (by omega) (by omega) hc
    rw [show 1 + a + b = a + b + 1 by ring] at this
    exact hnot this
  by_cases hC2 : ∃ J, 1 ≤ J ∧ J ≤ m ∧ c (-J) ≠ c (r + J - 1)
  · exfalso
    obtain ⟨J, hJ1, hJ, hc⟩ := hC2
    obtain ⟨a, b, hab, ha, hb⟩ := exists_split (m := m) (X := r + J - m - 1) (Y := n - r - J)
      (by omega) (by omega) ht1 htq
    subst hab
    have := good_P2 (n := n) hper hJ1 hJ (a := a) (b := b) (by omega) (by omega) hc
    rw [show 1 + a + b = a + b + 1 by ring] at this
    exact hnot this
  push Not at hC1 hC2
  have hwin : ∀ J < m, c (r + J - 1) = c (r + J + 1) := by
    intro J hJ
    rcases Nat.eq_zero_or_pos J with rfl | hJ0
    · have e1 := hC1 0 (by omega)
      have e2 := hC2 m (by omega) le_rfl
      calc c (r + ((0 : ℕ) : ℤ) - 1) = c ((r - 1) + m) := ((congrArg c (by ring)).trans (hper ((r : ℤ) - 1))).symm
        _ = c (r + m - 1) := congrArg c (by ring)
        _ = c (-(m : ℤ)) := e2.symm
        _ = c (-(m : ℤ) + m) := (hper _).symm
        _ = c (-((0 : ℕ) : ℤ)) := congrArg c (by simp)
        _ = c (r + ((0 : ℕ) : ℤ) - m + 1) := e1
        _ = c (r + ((0 : ℕ) : ℤ) - m + 1 + m) := (hper _).symm
        _ = c (r + ((0 : ℕ) : ℤ) + 1) := congrArg c (by ring)
    · calc c (r + J - 1) = c (-J) := (hC2 J hJ0 hJ.le).symm
        _ = c (r + J - m + 1) := hC1 J hJ
        _ = c (r + J - m + 1 + m) := (hper _).symm
        _ = c (r + J + 1) := congrArg c (by ring)
  have h2per : ∀ u, c (u + 2) = c u := by
    intro u
    obtain ⟨J, hJ, hJc⟩ := exists_rep_pos (by omega) hper (u - ((r : ℤ) - 1))
    calc c (u + 2) = c (u - ((r : ℤ) - 1) + ((r : ℤ) - 1 + 2)) := congrArg c (by ring)
      _ = c (J + ((r : ℤ) - 1 + 2)) := hJc _
      _ = c (r + J + 1) := congrArg c (by ring)
      _ = c (r + J - 1) := (hwin J hJ).symm
      _ = c (J + ((r : ℤ) - 1)) := congrArg c (by ring)
      _ = c (u - ((r : ℤ) - 1) + ((r : ℤ) - 1)) := (hJc _).symm
      _ = c u := congrArg c (by ring)
  have hm2b : m = 2 := by
    by_contra h
    obtain ⟨a, ha⟩ := hmin 2 (by norm_num) (by omega)
    exact ha (by push_cast; exact (h2per a).symm)
  have h2perb : ∀ z, c (z + ((2 : ℕ) : ℤ)) = c z := fun z => by push_cast; exact h2per z
  have hrep : ∀ z, (c z = c 0 ∧ c (z + 1) = c 1) ∨ (c z = c 1 ∧ c (z + 1) = c 0) := by
    intro z
    obtain ⟨J, hJ, hJc⟩ := exists_rep_pos (by norm_num) h2perb z
    have e1 := hJc 0
    have e2 := hJc 1
    rw [add_zero, add_zero] at e1
    rcases (by omega : J = 0 ∨ J = 1) with rfl | rfl
    · left
      simp only [Nat.cast_zero, zero_add] at e1 e2
      exact ⟨e1, e2⟩
    · right
      simp only [Nat.cast_one] at e1 e2
      rw [show (1 : ℤ) + 1 = 0 + 2 by norm_num, h2per] at e2
      exact ⟨e1, e2⟩
  have h01 : c 0 ≠ c 1 := by
    obtain ⟨a, ha⟩ := hmin 1 le_rfl (by omega)
    intro h
    rcases hrep a with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;>
      exact ha (by rw [Nat.cast_one, e1, e2, h])
  have halt : ∀ z, c z ≠ c (z + 1) := by
    intro z
    rcases hrep z with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [e1, e2]
    · exact h01
    · exact Ne.symm h01
  refine ⟨halt, fun h => ?_⟩
  have e := hC2 1 le_rfl (by omega)
  simp only [Nat.cast_one, add_sub_cancel_right] at e
  exact halt (-1) (by rw [show (-1 : ℤ) + 1 = 0 by norm_num, h, e])

/-- The cycle `0, 1, …, n - 1` (vertices `ZMod n`) with the chord `{0, r}`. -/
def thetaGraph (n r : ℕ) : SimpleGraph (ZMod n) :=
  SimpleGraph.fromRel fun x y => y = x + 1 ∨ (x = 0 ∧ y = r)

lemma isIdxPath_of_zpath {n r : ℕ} {p : ℕ → ℤ} {ℓ : ℕ} (h : ZPath n r p ℓ) :
    IsIdxPath (thetaGraph n r) (fun i => (p i : ZMod n)) ℓ := by
  refine ⟨h.inj, fun i hi => ?_⟩
  rw [thetaGraph, SimpleGraph.fromRel_adj]
  dsimp only
  refine ⟨fun e => by have := h.inj i hi.le (i + 1) hi e; omega, ?_⟩
  rcases h.adj i hi with e | e | ⟨e1, e2⟩ | ⟨e1, e2⟩
  · left; left; rw [e]; push_cast; rfl
  · right; left; rw [e]; push_cast; rfl
  · left; right; exact ⟨by rw [e1]; simp, by rw [e2]; simp⟩
  · right; right; exact ⟨by rw [e2]; simp, by rw [e1]; simp⟩

lemma exists_walk_of_zpath {n r : ℕ} [NeZero n] {p : ℕ → ℤ} {ℓ : ℕ} (h : ZPath n r p ℓ) :
    ∃ q : (thetaGraph n r).Walk (p 0 : ZMod n) (p ℓ : ZMod n), q.IsPath ∧ q.length = ℓ := by
  classical
  obtain ⟨⟨hnd, hch⟩, hh, hl⟩ := pathL_seg (isIdxPath_of_zpath h) (Nat.zero_le ℓ) le_rfl
  set l := seg (fun i => (p i : ZMod n)) 0 (ℓ + 1 - 0) with hldef
  have hlen : l.length = ℓ + 1 := by rw [hldef, length_seg]; rfl
  have hne : l ≠ [] := by
    intro e
    rw [e] at hlen
    simp at hlen
  have e1 : l.head hne = (p 0 : ZMod n) := by
    rw [List.head?_eq_some_head hne] at hh
    exact Option.some.inj hh
  have e2 : l.getLast hne = (p ℓ : ZMod n) := by
    rw [List.getLast?_eq_some_getLast hne] at hl
    exact Option.some.inj hl
  refine ⟨(Walk.ofSupport l hne hch).copy e1 e2, ?_, ?_⟩
  · rw [Walk.isPath_copy, Walk.isPath_def, Walk.support_ofSupport]
    exact hnd
  · rw [Walk.length_copy, Walk.length_ofSupport, hlen]
    rfl

end GraphClassics.ThetaPaths

open GraphClassics.ThetaPaths in
/-- **Paths of every length in a cycle with a chord** (Bondy–Simonovits 1974; Verstraëte 2000,
Lemma 2). Colour the vertices of the cycle `ℤ / n` with the chord `{0, r}` (`2 ≤ r ≤ n - 2`) with two
colours, both used. Either every edge joins the two colours, or for every `1 ≤ ℓ < n` there is a path
of length `ℓ` whose ends have different colours. -/
theorem GraphClassics.ThetaPaths.exists_path_or_bipartite (n r : ℕ) [NeZero n] (hr2 : 2 ≤ r)
    (hrn : r + 2 ≤ n) (χ : ZMod n → Bool) (hA : ∃ v, χ v = true) (hB : ∃ v, χ v = false) :
    (∀ x y, (thetaGraph n r).Adj x y → χ x ≠ χ y) ∨
      ∀ ℓ, 1 ≤ ℓ → ℓ < n → ∃ x y, ∃ p : (thetaGraph n r).Walk x y,
        p.IsPath ∧ p.length = ℓ ∧ χ x ≠ χ y := by
  by_cases h : ∀ ℓ, 1 ≤ ℓ → ℓ < n → ∃ x y, ∃ p : (thetaGraph n r).Walk x y,
      p.IsPath ∧ p.length = ℓ ∧ χ x ≠ χ y
  · exact Or.inr h
  left
  simp only [not_forall, not_exists, not_and, not_not] at h
  obtain ⟨L, hL1, hLn, hL⟩ := h
  set c : ℤ → Bool := fun z => χ (z : ZMod n) with hc
  have hval : ∀ v : ZMod n, c (v.val : ℤ) = χ v := fun v => by
    rw [hc]
    dsimp only
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  have hnper : ∀ z, c (z + n) = c z := fun z => by
    rw [hc]
    dsimp only
    rw [Int.cast_add, Int.cast_natCast, ZMod.natCast_self, add_zero]
  have hnc : ∃ z w, c z ≠ c w := by
    obtain ⟨v, hv⟩ := hA
    obtain ⟨w, hw⟩ := hB
    exact ⟨v.val, w.val, by rw [hval, hval, hv, hw]; decide⟩
  have hnot : ¬ Good n r c L := by
    rintro ⟨p, hp, hcp⟩
    obtain ⟨q, hq, hql⟩ := exists_walk_of_zpath hp
    exact hcp (hL _ _ q hq hql)
  obtain ⟨halt, h0r⟩ := main hr2 hrn hnper hnc hL1 hLn hnot
  intro x y hxy
  rw [thetaGraph, SimpleGraph.fromRel_adj] at hxy
  obtain ⟨-, (e | ⟨e1, e2⟩) | (e | ⟨e1, e2⟩)⟩ := hxy
  · have := halt (x.val : ℤ)
    rwa [hval, show c ((x.val : ℤ) + 1) = χ y by rw [hc, e]; push_cast; rw [ZMod.natCast_zmod_val]]
      at this
  · subst e1 e2
    have : c 0 = χ 0 := by rw [hc]; simp
    have h' : c r = χ r := by rw [hc]; simp
    rwa [this, h'] at h0r
  · have := halt (y.val : ℤ)
    rw [hval, show c ((y.val : ℤ) + 1) = χ x by rw [hc, e]; push_cast; rw [ZMod.natCast_zmod_val]]
      at this
    exact Ne.symm this
  · subst e1 e2
    have : c 0 = χ 0 := by rw [hc]; simp
    have h' : c r = χ r := by rw [hc]; simp
    rw [this, h'] at h0r
    exact Ne.symm h0r
