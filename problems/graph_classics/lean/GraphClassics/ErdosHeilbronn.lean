import Mathlib.Combinatorics.Nullstellensatz
import Mathlib.Algebra.Field.ZMod

open MvPolynomial Finset

namespace GraphClassics.ErdosHeilbronn

variable {p : ℕ}

local notation "Y" => (X 0 + X 1 : MvPolynomial (Fin 2) (ZMod p))

lemma single_add_single_eq {a b a' b' : ℕ} :
    (Finsupp.single (0 : Fin 2) a + Finsupp.single 1 b =
      Finsupp.single 0 a' + Finsupp.single 1 b') ↔ a = a' ∧ b = b' := by
  constructor
  · intro h
    have h0 := DFunLike.congr_fun h 0
    have h1 := DFunLike.congr_fun h 1
    simp at h0 h1
    exact ⟨h0, h1⟩
  · rintro ⟨rfl, rfl⟩; rfl

lemma X0_pow_mul_X1_pow (a b : ℕ) :
    (X 0 ^ a * X 1 ^ b : MvPolynomial (Fin 2) (ZMod p)) =
      monomial (Finsupp.single 0 a + Finsupp.single 1 b) 1 := by
  rw [X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul_monomial, one_mul]

lemma coeff_main (m a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) (hab : a + b = m + 1) :
    ((X 0 - X 1) * Y ^ m : MvPolynomial (Fin 2) (ZMod p)).coeff
      (Finsupp.single 0 a + Finsupp.single 1 b) =
      (m.choose (a - 1) : ZMod p) - m.choose a := by
  rw [add_pow, Finset.mul_sum, coeff_sum]
  have key : ∀ j ∈ range (m + 1),
      ((X 0 - X 1) * (X 0 ^ j * X 1 ^ (m - j) * (m.choose j : MvPolynomial (Fin 2) (ZMod p)))).coeff
        (Finsupp.single 0 a + Finsupp.single 1 b) =
      (if j = a - 1 then (m.choose j : ZMod p) else 0) - (if j = a then (m.choose j : ZMod p) else 0) := by
    intro j hj
    rw [mem_range] at hj
    have e1 : (X 0 - X 1) * (X 0 ^ j * X 1 ^ (m - j) * (m.choose j : MvPolynomial (Fin 2) (ZMod p))) =
        C (m.choose j : ZMod p) * (X 0 ^ (j + 1) * X 1 ^ (m - j)) -
          C (m.choose j : ZMod p) * (X 0 ^ j * X 1 ^ (m - j + 1)) := by
      rw [← map_natCast (C : ZMod p →+* MvPolynomial (Fin 2) (ZMod p))]
      ring
    rw [e1, coeff_sub, coeff_C_mul, coeff_C_mul, X0_pow_mul_X1_pow, X0_pow_mul_X1_pow,
      coeff_monomial, coeff_monomial]
    simp only [single_add_single_eq]
    split_ifs <;> first | omega | simp
  rw [sum_congr rfl key, sum_sub_distrib, sum_ite_eq', sum_ite_eq']
  have h1 : a - 1 ∈ range (m + 1) := by rw [mem_range]; omega
  have h2 : a ∈ range (m + 1) := by rw [mem_range]; omega
  simp only [h1, h2, ↓reduceIte]

lemma totalDegree_Y [Fact p.Prime] : (Y : MvPolynomial (Fin 2) (ZMod p)).totalDegree ≤ 1 := by
  refine (totalDegree_add _ _).trans ?_
  rw [totalDegree_X, totalDegree_X, max_self]

lemma totalDegree_Y_pow [Fact p.Prime] (n : ℕ) :
    ((Y : MvPolynomial (Fin 2) (ZMod p)) ^ n).totalDegree ≤ n :=
  (totalDegree_pow _ _).trans (by nlinarith [totalDegree_Y (p := p)])

/-- `∏ (Y - c)` is `Y ^ #S` plus terms of smaller total degree. -/
lemma prod_decomp [Fact p.Prime] (S : Finset (ZMod p)) :
    ∃ h : MvPolynomial (Fin 2) (ZMod p),
      ∏ c ∈ S, (Y - C c) = Y ^ #S + h ∧ (h = 0 ∨ h.totalDegree < #S) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨0, by simp, Or.inl rfl⟩
  | insert c S hc ih =>
    obtain ⟨h, hh, hdeg⟩ := ih
    refine ⟨Y * h - C c * Y ^ #S - C c * h, ?_, Or.inr ?_⟩
    · rw [prod_insert hc, hh, card_insert_of_notMem hc]; ring
    · rw [card_insert_of_notMem hc, Nat.lt_succ_iff]
      have hYh : (Y * h).totalDegree ≤ #S := by
        rcases hdeg with rfl | hlt
        · simp
        · exact (totalDegree_mul _ _).trans (by have := totalDegree_Y (p := p); omega)
      have hCY : (C c * Y ^ #S).totalDegree ≤ #S :=
        (totalDegree_mul _ _).trans (by rw [totalDegree_C, zero_add]; exact totalDegree_Y_pow _)
      have hCh : (C c * h).totalDegree ≤ #S := by
        refine (totalDegree_mul _ _).trans ?_
        rw [totalDegree_C, zero_add]
        rcases hdeg with rfl | hlt
        · simp
        · omega
      refine (totalDegree_sub _ _).trans (max_le ((totalDegree_sub _ _).trans (max_le hYh hCY)) hCh)

lemma not_dvd_factorial (hp : p.Prime) : ∀ n < p, ¬ p ∣ n.factorial
  | 0, _, h => hp.one_lt.ne' (Nat.eq_one_of_dvd_one h)
  | n + 1, hn, h => by
    rw [Nat.factorial_succ] at h
    rcases (Nat.Prime.dvd_mul hp).1 h with h' | h'
    · exact absurd (Nat.le_of_dvd (Nat.succ_pos n) h') (by omega)
    · exact not_dvd_factorial hp n (by omega) h'

/-- The Alon–Nathanson–Ruzsa coefficient `C(m, a-1) - C(m, a)` (with `m = a + b - 1`) is a unit
mod `p` when `a ≠ b` and `m < p`: times `a! b!` it is `m! (a - b)`. -/
lemma choose_sub_choose_ne_zero [Fact p.Prime] (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) (hab : a ≠ b)
    (hap : a < p) (hbp : b < p) (hm : a + b - 1 < p) :
    ((a + b - 1).choose (a - 1) : ZMod p) - (a + b - 1).choose a ≠ 0 := by
  obtain ⟨a, rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
  have hm' : a + 1 + (b + 1) - 1 = a + b + 1 := by omega
  rw [hm', Nat.add_sub_cancel] at *
  intro H
  have e1 := Nat.choose_mul_factorial_mul_factorial (n := a + b + 1) (k := a) (by omega)
  have e2 := Nat.choose_mul_factorial_mul_factorial (n := a + b + 1) (k := a + 1) (by omega)
  rw [show a + b + 1 - a = b + 1 by omega] at e1
  rw [show a + b + 1 - (a + 1) = b by omega] at e2
  have e1' : ((a + b + 1).choose a : ZMod p) * a.factorial * (b + 1).factorial =
      (a + b + 1).factorial := by rw [← Nat.cast_mul, ← Nat.cast_mul, e1]
  have e2' : ((a + b + 1).choose (a + 1) : ZMod p) * (a + 1).factorial * b.factorial =
      (a + b + 1).factorial := by rw [← Nat.cast_mul, ← Nat.cast_mul, e2]
  have fa : ((a + 1).factorial : ZMod p) = (a + 1 : ℕ) * a.factorial := by
    rw [Nat.factorial_succ]; push_cast; ring
  have gb : ((b + 1).factorial : ZMod p) = (b + 1 : ℕ) * b.factorial := by
    rw [Nat.factorial_succ]; push_cast; ring
  have key : ((a + b + 1).factorial : ZMod p) * (((a + 1 : ℕ) : ZMod p) - ((b + 1 : ℕ) : ZMod p)) = 0 := by
    calc ((a + b + 1).factorial : ZMod p) * (((a + 1 : ℕ) : ZMod p) - ((b + 1 : ℕ) : ZMod p))
        = ((a + 1 : ℕ) : ZMod p) * (a + b + 1).factorial -
            ((b + 1 : ℕ) : ZMod p) * (a + b + 1).factorial := by ring
      _ = ((a + 1 : ℕ) : ZMod p) * (((a + b + 1).choose a : ZMod p) * a.factorial * (b + 1).factorial) -
            ((b + 1 : ℕ) : ZMod p) *
              (((a + b + 1).choose (a + 1) : ZMod p) * (a + 1).factorial * b.factorial) := by
          rw [e1', e2']
      _ = ((a + 1).factorial : ZMod p) * (b + 1).factorial *
            (((a + b + 1).choose a : ZMod p) - (a + b + 1).choose (a + 1)) := by
          rw [fa, gb]; ring
      _ = 0 := by rw [H, mul_zero]
  rcases mul_eq_zero.1 key with h | h
  · rw [ZMod.natCast_eq_zero_iff] at h
    exact not_dvd_factorial Fact.out _ (by omega) h
  · have := congrArg ZMod.val (sub_eq_zero.1 h)
    rw [ZMod.val_cast_of_lt hap, ZMod.val_cast_of_lt hbp] at this
    omega

/-- The restricted sumset `A ∔ B = {a + b : a ∈ A, b ∈ B, a ≠ b}`. -/
def restrictedSumset (A B : Finset (ZMod p)) : Finset (ZMod p) :=
  ((A ×ˢ B).filter (fun x => x.1 ≠ x.2)).image (fun x => x.1 + x.2)

lemma mem_restrictedSumset {A B : Finset (ZMod p)} {x y : ZMod p} (hx : x ∈ A) (hy : y ∈ B)
    (hxy : x ≠ y) : x + y ∈ restrictedSumset A B :=
  mem_image.2 ⟨(x, y), mem_filter.2 ⟨mem_product.2 ⟨hx, hy⟩, hxy⟩, rfl⟩

lemma card_erase_le_restrictedSumset_right {A B : Finset (ZMod p)} {x : ZMod p} (hx : x ∈ A) :
    #(B.erase x) ≤ #(restrictedSumset A B) := by
  rw [← card_image_of_injective _ (add_right_injective x)]
  refine card_le_card fun z hz => ?_
  obtain ⟨y, hy, rfl⟩ := mem_image.1 hz
  exact mem_restrictedSumset hx (mem_of_mem_erase hy) (Ne.symm (ne_of_mem_erase hy))

lemma card_erase_le_restrictedSumset_left {A B : Finset (ZMod p)} {y : ZMod p} (hy : y ∈ B) :
    #(A.erase y) ≤ #(restrictedSumset A B) := by
  rw [← card_image_of_injective _ (add_left_injective y)]
  refine card_le_card fun z hz => ?_
  obtain ⟨x, hx, rfl⟩ := mem_image.1 hz
  exact mem_restrictedSumset (mem_of_mem_erase hx) hy (ne_of_mem_erase hx)

/-- **Alon–Nathanson–Ruzsa** (1995): for nonempty `A, B ⊆ ℤ/p` with `#A ≠ #B` and
`#A + #B ≤ p + 2`, the restricted sumset has at least `#A + #B - 2` elements.
Proof by Alon's Combinatorial Nullstellensatz (Mathlib's
`combinatorial_nullstellensatz_exists_eval_nonzero`). -/
theorem card_restrictedSumset_of_card_ne [Fact p.Prime] (A B : Finset (ZMod p))
    (hA : A.Nonempty) (hB : B.Nonempty) (hne : #A ≠ #B) (hp : #A + #B ≤ p + 2) :
    #A + #B - 2 ≤ #(restrictedSumset A B) := by
  classical
  have hAp : #A ≤ p := by simpa [ZMod.card] using card_le_univ A
  have hBp : #B ≤ p := by simpa [ZMod.card] using card_le_univ B
  -- the degenerate cases `#A = 1` or `#B = 1`
  by_cases hA1 : #A = 1
  · obtain ⟨x, hx⟩ := hA
    have := card_erase_le_restrictedSumset_right (B := B) hx
    have := pred_card_le_card_erase (s := B) (a := x)
    omega
  by_cases hB1 : #B = 1
  · obtain ⟨y, hy⟩ := hB
    have := card_erase_le_restrictedSumset_left (A := A) hy
    have := pred_card_le_card_erase (s := A) (a := y)
    omega
  have hA2 : 2 ≤ #A := by have := hA.card_pos; omega
  have hB2 : 2 ≤ #B := by have := hB.card_pos; omega
  set a := #A - 1 with ha_def
  set b := #B - 1 with hb_def
  set m := a + b - 1 with hm_def
  by_contra hlt
  rw [not_le] at hlt
  -- pad the sumset to a set `S` of size exactly `m`
  obtain ⟨S, hRS, -, hS⟩ := exists_subsuperset_card_eq (subset_univ (restrictedSumset A B))
    (n := m) (by omega) (by rw [card_univ, ZMod.card]; omega)
  obtain ⟨h, hh, hdeg⟩ := prod_decomp S
  set f : MvPolynomial (Fin 2) (ZMod p) := (X 0 - X 1) * ∏ c ∈ S, (Y - C c) with hf
  set t : Fin 2 →₀ ℕ := Finsupp.single 0 a + Finsupp.single 1 b with ht
  have htdeg : t.degree = m + 1 := by
    rw [ht, map_add, Finsupp.degree_single, Finsupp.degree_single]; omega
  have hD : (X 0 - X 1 : MvPolynomial (Fin 2) (ZMod p)).totalDegree ≤ 1 := by
    refine (totalDegree_sub _ _).trans ?_
    rw [totalDegree_X, totalDegree_X, max_self]
  have hlow : ((X 0 - X 1) * h).totalDegree < t.degree := by
    rw [htdeg]
    rcases hdeg with rfl | hlt'
    · simp
    · exact lt_of_le_of_lt (totalDegree_mul _ _) (by omega)
  have hadd : ∀ x y : MvPolynomial (Fin 2) (ZMod p), (x + y).coeff t = x.coeff t + y.coeff t :=
    fun x y => map_add (coeffAddMonoidHom t) x y
  have hcoeff : f.coeff t = ((m.choose (a - 1) : ZMod p) - m.choose a) := by
    rw [hf, hh, hS, mul_add, hadd, coeff_main m a b (by omega) (by omega) (by omega),
      coeff_eq_zero_of_totalDegree_lt (by rw [← Finsupp.degree_apply]; exact hlow), add_zero]
  have hcoeff0 : f.coeff t ≠ 0 := by
    rw [hcoeff, hm_def]
    exact choose_sub_choose_ne_zero a b (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega)
  have htot : f.totalDegree = t.degree := by
    apply le_antisymm
    · rw [hf, hh, htdeg, mul_add]
      refine (totalDegree_add _ _).trans (max_le ?_ (by rw [← htdeg]; exact hlow.le))
      refine (totalDegree_mul _ _).trans ?_
      have := totalDegree_Y_pow (p := p) #S
      omega
    · rw [Finsupp.degree_apply]
      exact le_totalDegree (mem_support_iff.2 hcoeff0)
  obtain ⟨s, hs, hne0⟩ := combinatorial_nullstellensatz_exists_eval_nonzero f t hcoeff0 htot
    (fun i => if i = 0 then A else B) (by
      intro i
      fin_cases i
      · simp [ht]; omega
      · simp [ht]; omega)
  have h0 : s 0 ∈ A := by simpa using hs 0
  have h1 : s 1 ∈ B := by simpa using hs 1
  rw [hf, eval_mul, mul_ne_zero_iff, eval_prod] at hne0
  obtain ⟨hdiff, hprod⟩ := hne0
  have hdiff' : s 0 ≠ s 1 := by
    intro e; apply hdiff; simp [e]
  apply hprod
  apply prod_eq_zero (hRS (mem_restrictedSumset h0 h1 hdiff'))
  simp

lemma restrictedSumset_mono {A A' B B' : Finset (ZMod p)} (hA : A' ⊆ A) (hB : B' ⊆ B) :
    restrictedSumset A' B' ⊆ restrictedSumset A B := by
  intro z hz
  obtain ⟨⟨x, y⟩, hxy, rfl⟩ := mem_image.1 hz
  rw [mem_filter, mem_product] at hxy
  exact mem_restrictedSumset (hA hxy.1.1) (hB hxy.1.2) hxy.2

/-- **Alon–Nathanson–Ruzsa**, full form: for nonempty `A, B ⊆ ℤ/p` with `#A ≠ #B`,
`#(A ∔ B) ≥ min(p, #A + #B - 2)`. -/
theorem card_restrictedSumset_ge_min [Fact p.Prime] (A B : Finset (ZMod p))
    (hA : A.Nonempty) (hB : B.Nonempty) (hne : #A ≠ #B) :
    min p (#A + #B - 2) ≤ #(restrictedSumset A B) := by
  classical
  by_cases hp : #A + #B ≤ p + 2
  · exact (min_le_right _ _).trans (card_restrictedSumset_of_card_ne A B hA hB hne hp)
  have hAp : #A ≤ p := by simpa [ZMod.card] using card_le_univ A
  have hBp : #B ≤ p := by simpa [ZMod.card] using card_le_univ B
  have hodd : p % 2 = 1 := by
    rcases (Fact.out : p.Prime).eq_two_or_odd with h2 | h
    · subst h2; omega
    · exact h
  obtain ⟨B', hB'B, hB'⟩ := exists_subset_card_eq (s := B) (n := p + 2 - #A) (by omega)
  have hB'ne : B'.Nonempty := by rw [← card_pos]; omega
  refine (min_le_left _ _).trans ?_
  have := card_restrictedSumset_of_card_ne A B' hA hB'ne (by omega) (by omega)
  have := card_le_card (restrictedSumset_mono (subset_refl A) hB'B)
  omega

/-- **Erdős–Heilbronn conjecture** (Dias da Silva–Hamidoune 1994; this proof Alon–Nathanson–
Ruzsa 1995): for nonempty `A ⊆ ℤ/p`, the set of sums of two distinct elements of `A` has at
least `min(p, 2 #A - 3)` elements. -/
theorem erdos_heilbronn [Fact p.Prime] (A : Finset (ZMod p)) (hA : A.Nonempty) :
    min p (2 * #A - 3) ≤ #(restrictedSumset A A) := by
  classical
  by_cases h1 : #A = 1
  · rw [h1]; simp
  obtain ⟨x, hx⟩ := hA
  have hcard := card_erase_of_mem hx
  have hpos := card_pos.2 ⟨x, hx⟩
  have hne : (A.erase x).Nonempty := by rw [← card_pos]; omega
  have := card_restrictedSumset_ge_min A (A.erase x) ⟨x, hx⟩ hne (by omega)
  have := card_le_card (restrictedSumset_mono (subset_refl A) (erase_subset x A))
  rw [hcard] at *
  omega

/-- The bound is attained by arithmetic progressions: `{0,1,2} ∔ {0,1,2} = {1,2,3}` in `ℤ/7`. -/
example : #(restrictedSumset ({0, 1, 2} : Finset (ZMod 7)) {0, 1, 2}) = 2 * 3 - 3 := by decide

end GraphClassics.ErdosHeilbronn
