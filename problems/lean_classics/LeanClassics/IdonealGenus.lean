/-
**Genus bound for idoneal n, by direct counting** (idoneal full chain, session F2).

`genusBound_holds : IdonealList.GenusBound`: if n is idoneal (every reduced primitive form of discriminant −4n is
ambiguous: b = 0, a = b or a = c), then h(−4n) = `formClassNumber n` ≤ 2^(r+1), r the number of odd primes of n.

No genus theory: the ambiguous reduced forms are counted directly (the count behind Cox, Prop. 3.11).
* b = 0: ac = n with gcd(a, c) = 1 and a < c (n ≥ 2), so a is a *unitary* divisor of n below its cofactor.
* a = b or a = c (b = 2k ≠ 0): n = uv with (u, v) = (k, 2c − k) resp. (a − k, a + k), 0 < u < v; the shape is
  determined by v ≥ 3u resp. v ≤ 3u (v = 3u contradicts primitivity), and the form by (u, v). For n odd, u is a unitary
  divisor of n below its cofactor; for n even, u and v are even and u/2 is a unitary divisor of n/4 below its cofactor.
* `two_mul_card_lowUnitary_le`: there are at most 2^(ω(M) − 1) unitary divisors x of M with x < M/x (a unitary divisor
  is determined by its prime support, and x ↦ M/x pairs those below with those above).
Each family is ≤ 2^r since ω(n), ω(n/4) ≤ r + 1, so h(−4n) ≤ 2^(r+1). The bound is attained (n ≡ 0 mod 8).
-/
import LeanClassics.IdonealList

open Finset

set_option linter.unusedVariables false

noncomputable section

namespace LeanClassics.IdonealGenus

open LeanClassics.IdonealList

/-! ### Unitary divisors -/

/-- The unitary divisors x of M (gcd(x, M/x) = 1) with x < M/x. -/
def lowUnitary (M : ℕ) : Finset ℕ := M.divisors.filter fun x => Nat.Coprime x (M / x) ∧ x < M / x

theorem factorization_unitary {M x : ℕ} (hM : M ≠ 0) (hx : x ∣ M) (hc : Nat.Coprime x (M / x)) (p : ℕ) :
    x.factorization p = if p ∈ x.primeFactors then M.factorization p else 0 := by
  have hx0 : x ≠ 0 := fun h => hM (Nat.eq_zero_of_zero_dvd (h ▸ hx))
  have hy0 : M / x ≠ 0 := by
    intro h
    rw [Nat.div_eq_zero_iff] at h
    rcases h with h | h
    · exact hx0 h
    · exact absurd (Nat.le_of_dvd (Nat.pos_of_ne_zero hM) hx) (not_le.mpr h)
  have hMxy : M = x * (M / x) := (Nat.mul_div_cancel' hx).symm
  split_ifs with hp
  · have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hpx : p ∣ x := Nat.dvd_of_mem_primeFactors hp
    have hpy : ¬ p ∣ M / x := by
      intro h
      have h1 := Nat.dvd_gcd hpx h
      rw [Nat.Coprime.gcd_eq_one hc] at h1
      exact hpp.one_lt.ne' (Nat.dvd_one.mp h1)
    have hfy : (M / x).factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd hpy
    conv_rhs => rw [hMxy, Nat.factorization_mul hx0 hy0]
    simp [hfy]
  · rw [← Nat.support_factorization] at hp
    exact Finsupp.notMem_support_iff.mp hp

theorem unitary_eq_of_primeFactors_eq {M x x' : ℕ} (hM : M ≠ 0) (hx : x ∣ M) (hx' : x' ∣ M)
    (hc : Nat.Coprime x (M / x)) (hc' : Nat.Coprime x' (M / x')) (h : x.primeFactors = x'.primeFactors) :
    x = x' := by
  have hx0 : x ≠ 0 := fun h0 => hM (Nat.eq_zero_of_zero_dvd (h0 ▸ hx))
  have hx0' : x' ≠ 0 := fun h0 => hM (Nat.eq_zero_of_zero_dvd (h0 ▸ hx'))
  refine Nat.eq_of_factorization_eq hx0 hx0' fun p => ?_
  rw [factorization_unitary hM hx hc, factorization_unitary hM hx' hc', h]

/-- **At most 2^(ω(M) − 1) unitary divisors below their cofactor**: 2 · #lowUnitary M ≤ 2^ω(M). -/
theorem two_mul_card_lowUnitary_le {M : ℕ} (hM : M ≠ 0) :
    2 * (lowUnitary M).card ≤ 2 ^ M.primeFactors.card := by
  classical
  set U : Finset ℕ := M.divisors.filter fun x => Nat.Coprime x (M / x) with hU
  set H : Finset ℕ := U.filter fun x => M / x < x with hH
  have hUcard : U.card ≤ 2 ^ M.primeFactors.card := by
    rw [← Finset.card_powerset]
    refine Finset.card_le_card_of_injOn Nat.primeFactors (fun x hx => ?_) (fun x hx x' hx' h => ?_)
    · rw [hU, Finset.mem_coe, Finset.mem_filter, Nat.mem_divisors] at hx
      exact Finset.mem_powerset.mpr (Nat.primeFactors_mono hx.1.1 hM)
    · rw [hU, Finset.mem_coe, Finset.mem_filter, Nat.mem_divisors] at hx hx'
      exact unitary_eq_of_primeFactors_eq hM hx.1.1 hx'.1.1 hx.2 hx'.2 h
  have hLH : (lowUnitary M).card ≤ H.card := by
    refine Finset.card_le_card_of_injOn (fun x => M / x) (fun x hx => ?_) (fun x hx x' hx' h => ?_)
    · simp only [lowUnitary, Finset.mem_coe, Finset.mem_filter, Nat.mem_divisors] at hx
      have hdd : M / (M / x) = x := Nat.div_div_self hx.1.1 hM
      simp only [hH, hU, Finset.mem_coe, Finset.mem_filter, Nat.mem_divisors, hdd]
      exact ⟨⟨⟨Nat.div_dvd_of_dvd hx.1.1, hM⟩, hx.2.1.symm⟩, hx.2.2⟩
    · simp only [lowUnitary, Finset.mem_coe, Finset.mem_filter, Nat.mem_divisors] at hx hx'
      have e1 : M / (M / x) = x := Nat.div_div_self hx.1.1 hM
      have e2 : M / (M / x') = x' := Nat.div_div_self hx'.1.1 hM
      simp only at h
      rw [← e1, ← e2, h]
  have hdisj : Disjoint (lowUnitary M) H := by
    rw [Finset.disjoint_left]
    intro x hx hxH
    simp only [lowUnitary, Finset.mem_filter] at hx
    simp only [hH, Finset.mem_filter] at hxH
    exact absurd hx.2.2 (not_lt.mpr hxH.2.le)
  have hsub : lowUnitary M ∪ H ⊆ U := by
    intro x hx
    rcases Finset.mem_union.mp hx with h | h
    · simp only [lowUnitary, Finset.mem_filter] at h
      simp only [hU, Finset.mem_filter]
      exact ⟨h.1, h.2.1⟩
    · simp only [hH, Finset.mem_filter] at h
      exact h.1
  have := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdisj] at this
  omega

/-! ### Reduced forms: basic facts -/

theorem dvd_one_of_prim {a b c d : ℤ} (h : Int.gcd (Int.gcd a b) c = 1) (ha : d ∣ a) (hb : d ∣ b)
    (hc : d ∣ c) : d ∣ 1 := by
  have h1 : d.natAbs ∣ Int.gcd a b := Int.dvd_gcd (Int.natAbs_dvd.mpr ha) (Int.natAbs_dvd.mpr hb)
  have h2 : d.natAbs ∣ Int.gcd (Int.gcd a b) c :=
    Int.dvd_gcd (Int.natCast_dvd_natCast.mpr h1) (Int.natAbs_dvd.mpr hc)
  rw [h] at h2
  exact Int.natAbs_dvd_natAbs.mp (by simpa using h2)

theorem red_pos {n : ℕ} {a b c : ℤ} (hn : 1 ≤ n) (hr : IsReducedForm n a b c) : 0 < a := by
  obtain ⟨hd, hba, hac, -, -⟩ := hr
  have ha0 : 0 ≤ a := le_trans (abs_nonneg b) hba
  rcases ha0.lt_or_eq with h | h
  · exact h
  · exfalso
    have hb : b = 0 := abs_eq_zero.mp (le_antisymm (h ▸ hba) (abs_nonneg b))
    subst hb
    rw [← h] at hd
    have : (n : ℤ) = 0 := by linarith
    omega

theorem red_b_even {n : ℕ} {a b c : ℤ} (hr : IsReducedForm n a b c) : ∃ k, b = 2 * k := by
  rcases Int.even_or_odd b with ⟨m, hm⟩ | ⟨m, hm⟩
  · exact ⟨m, by omega⟩
  · exfalso
    have hd := hr.1
    rw [hm] at hd
    have h1 : (1 : ℤ) = 4 * (a * c - n - m ^ 2 - m) := by linear_combination hd
    have h4 : (4 : ℤ) ∣ 1 := ⟨_, h1⟩
    norm_num at h4

/-! ### The forms with b ≠ 0: n = u·v -/

/-- u for an ambiguous form with b = 2k ≠ 0: k if a = b, a − k if a = c. -/
def uOf (a b c : ℤ) : ℤ := if a = b then b / 2 else a - b / 2

/-- v: 2c − k if a = b, a + k if a = c. -/
def vOf (a b c : ℤ) : ℤ := if a = b then 2 * c - b / 2 else a + b / 2

/-- The two shapes with b = 2k ≠ 0, with all the facts used below. -/
theorem bc_shape {n : ℕ} {a b c : ℤ} (hn : 1 ≤ n) (hr : IsReducedForm n a b c) (hb : b ≠ 0)
    (hamb : a = b ∨ a = c) : ∃ k : ℤ, b = 2 * k ∧ 0 < k ∧
      ((a = b ∧ uOf a b c = k ∧ vOf a b c = 2 * c - k ∧ 2 * k < c) ∨
       (a = c ∧ a ≠ b ∧ uOf a b c = a - k ∧ vOf a b c = a + k ∧ 2 * k < a)) := by
  have ha := red_pos hn hr
  obtain ⟨hd, hba, hac, hsgn, hg⟩ := hr
  obtain ⟨k, rfl⟩ := red_b_even ⟨hd, hba, hac, hsgn, hg⟩
  have hk2 : (2 * k) / 2 = k := by omega
  have hnot : ¬ (a = 2 * k ∧ a = c) := by
    rintro ⟨h1, h2⟩
    have h := dvd_one_of_prim hg (dvd_refl a) (h1 ▸ dvd_refl a) (h2 ▸ dvd_refl a)
    have : a ≤ 1 := Int.le_of_dvd one_pos h
    omega
  rcases hamb with hB | hC
  · have hk : 0 < k := by omega
    have hcne : a ≠ c := fun h => hnot ⟨hB, h⟩
    refine ⟨k, rfl, hk, Or.inl ⟨hB, ?_, ?_, ?_⟩⟩
    · simp [uOf, hB, hk2]
    · simp [vOf, hB, hk2]
    · omega
  · have hbne : a ≠ 2 * k := fun h => hnot ⟨h, hC⟩
    have hb0 : 0 ≤ 2 * k := hsgn (Or.inr hC)
    have hk : 0 < k := by omega
    have habs : |2 * k| = 2 * k := abs_of_nonneg hb0
    refine ⟨k, rfl, hk, Or.inr ⟨hC, hbne, ?_, ?_, ?_⟩⟩
    · simp [uOf, hbne, hk2]
    · simp [vOf, hbne, hk2]
    · rw [habs] at hba
      omega

theorem bc_uv {n : ℕ} {a b c : ℤ} (hn : 1 ≤ n) (hr : IsReducedForm n a b c) (hb : b ≠ 0)
    (hamb : a = b ∨ a = c) : uOf a b c * vOf a b c = n ∧ 0 < uOf a b c ∧ uOf a b c < vOf a b c := by
  have hd := hr.1
  obtain ⟨k, rfl, hk, hB | hC⟩ := bc_shape hn hr hb hamb
  · obtain ⟨hab, hu, hv, hlt⟩ := hB
    rw [hu, hv]
    subst hab
    have h4 : 4 * (k * (2 * c - k)) = 4 * (n : ℤ) := by linear_combination -hd
    exact ⟨by linarith, hk, by linarith⟩
  · obtain ⟨hac, -, hu, hv, hlt⟩ := hC
    rw [hu, hv]
    subst hac
    have h4 : 4 * ((a - k) * (a + k)) = 4 * (n : ℤ) := by linear_combination -hd
    exact ⟨by linarith, by linarith, by linarith⟩

/-- **Injectivity**: an ambiguous reduced form with b ≠ 0 is determined by u. -/
theorem bc_inj {n : ℕ} {a b c a' b' c' : ℤ} (hn : 1 ≤ n) (hr : IsReducedForm n a b c)
    (hr' : IsReducedForm n a' b' c') (hb : b ≠ 0) (hb' : b' ≠ 0) (hamb : a = b ∨ a = c)
    (hamb' : a' = b' ∨ a' = c') (hu : uOf a b c = uOf a' b' c') : (a, b, c) = (a', b', c') := by
  obtain ⟨huv, hu0, -⟩ := bc_uv hn hr hb hamb
  obtain ⟨huv', -, -⟩ := bc_uv hn hr' hb' hamb'
  have hv : vOf a b c = vOf a' b' c' := by
    rw [← hu] at huv'
    exact mul_left_cancel₀ hu0.ne' (huv.trans huv'.symm)
  obtain ⟨k, rfl, hk, hB | hC⟩ := bc_shape hn hr hb hamb <;>
    obtain ⟨k', rfl, hk', hB' | hC'⟩ := bc_shape hn hr' hb' hamb'
  · obtain ⟨hab, hu1, hv1, -⟩ := hB
    obtain ⟨hab', hu1', hv1', -⟩ := hB'
    rw [hu1, hu1'] at hu
    rw [hv1, hv1'] at hv
    subst hab hab'
    simp only [Prod.mk.injEq]
    omega
  · obtain ⟨hab, hu1, hv1, hlt⟩ := hB
    obtain ⟨hac', -, hu1', hv1', hlt'⟩ := hC'
    rw [hu1, hu1'] at hu
    rw [hv1, hv1'] at hv
    omega
  · obtain ⟨hac, -, hu1, hv1, hlt⟩ := hC
    obtain ⟨hab', hu1', hv1', hlt'⟩ := hB'
    rw [hu1, hu1'] at hu
    rw [hv1, hv1'] at hv
    omega
  · obtain ⟨hac, -, hu1, hv1, -⟩ := hC
    obtain ⟨hac', -, hu1', hv1', -⟩ := hC'
    rw [hu1, hu1'] at hu
    rw [hv1, hv1'] at hv
    subst hac hac'
    simp only [Prod.mk.injEq]
    omega

theorem gcd_eq_one_of_dvd_one {x y : ℤ} (h : (Int.gcd x y : ℤ) ∣ 1) : Int.gcd x y = 1 :=
  Nat.dvd_one.mp (Int.natCast_dvd_natCast.mp (by simpa using h))

/-- n odd: gcd(u, v) = 1. -/
theorem bc_coprime_odd {n : ℕ} {a b c : ℤ} (hn : 1 ≤ n) (hodd : Odd (n : ℤ)) (hr : IsReducedForm n a b c)
    (hb : b ≠ 0) (hamb : a = b ∨ a = c) : Int.gcd (uOf a b c) (vOf a b c) = 1 := by
  obtain ⟨huv, -, -⟩ := bc_uv hn hr hb hamb
  apply gcd_eq_one_of_dvd_one
  set d : ℤ := (Int.gcd (uOf a b c) (vOf a b c) : ℤ) with hd
  have hdu : d ∣ uOf a b c := Int.gcd_dvd_left _ _
  have hdv : d ∣ vOf a b c := Int.gcd_dvd_right _ _
  have hdn : d ∣ (n : ℤ) := huv ▸ dvd_mul_of_dvd_left hdu _
  have hdodd : Odd d := by
    rcases Int.even_or_odd d with he | ho
    · obtain ⟨e, he'⟩ := hdn
      exact absurd (he' ▸ he.mul_right e) (Int.not_even_iff_odd.mpr hodd)
    · exact ho
  obtain ⟨m, hm⟩ := hdodd
  have hcop : IsCoprime d 2 := ⟨1, -m, by rw [hm]; ring⟩
  have hg := hr.2.2.2.2
  obtain ⟨k, rfl, hk, hB | hC⟩ := bc_shape hn hr hb hamb
  · obtain ⟨hab, hu1, hv1, -⟩ := hB
    rw [hu1] at hdu
    rw [hv1] at hdv
    have h2c : d ∣ c * 2 := by
      have := dvd_add hdv hdu
      rwa [show 2 * c - k + k = c * 2 by ring] at this
    have hc : d ∣ c := hcop.dvd_of_dvd_mul_right h2c
    have hb2 : d ∣ 2 * k := dvd_mul_of_dvd_right hdu 2
    exact dvd_one_of_prim hg (hab ▸ hb2) hb2 hc
  · obtain ⟨hac, -, hu1, hv1, -⟩ := hC
    rw [hu1] at hdu
    rw [hv1] at hdv
    have h2a : d ∣ a * 2 := by
      have := dvd_add hdu hdv
      rwa [show a - k + (a + k) = a * 2 by ring] at this
    have ha : d ∣ a := hcop.dvd_of_dvd_mul_right h2a
    have hb2 : d ∣ 2 * k := by
      have := dvd_sub hdv hdu
      rwa [show a + k - (a - k) = 2 * k by ring] at this
    exact dvd_one_of_prim hg ha hb2 (hac ▸ ha)

/-- n even: u = 2x, v = 2y with gcd(x, y) = 1. -/
theorem bc_even {n : ℕ} {a b c : ℤ} (hn : 1 ≤ n) (heven : Even (n : ℤ)) (hr : IsReducedForm n a b c)
    (hb : b ≠ 0) (hamb : a = b ∨ a = c) :
    uOf a b c = 2 * (uOf a b c / 2) ∧ vOf a b c = 2 * (vOf a b c / 2) ∧
      Int.gcd (uOf a b c / 2) (vOf a b c / 2) = 1 := by
  obtain ⟨huv, -, -⟩ := bc_uv hn hr hb hamb
  have hg := hr.2.2.2.2
  obtain ⟨k, rfl, hk, hB | hC⟩ := bc_shape hn hr hb hamb
  · obtain ⟨hab, hu1, hv1, -⟩ := hB
    rw [hu1, hv1] at huv ⊢
    obtain ⟨j, rfl⟩ : ∃ j, k = 2 * j := by
      rcases Int.even_or_odd k with ⟨j, hj⟩ | hko
      · exact ⟨j, by omega⟩
      · exfalso
        have h1 : Odd (2 * c - k) := (even_two_mul c).sub_odd hko
        have h2 : Odd ((n : ℤ)) := huv ▸ hko.mul h1
        exact (Int.not_even_iff_odd.mpr h2) heven
    have e1 : 2 * j / 2 = j := by omega
    have e2 : (2 * c - 2 * j) / 2 = c - j := by omega
    refine ⟨by omega, by omega, ?_⟩
    rw [e1, e2]
    apply gcd_eq_one_of_dvd_one
    have hdj : (Int.gcd j (c - j) : ℤ) ∣ j := Int.gcd_dvd_left _ _
    have hdc' : (Int.gcd j (c - j) : ℤ) ∣ c - j := Int.gcd_dvd_right _ _
    have hdc : (Int.gcd j (c - j) : ℤ) ∣ c := by
      have := dvd_add hdc' hdj
      rwa [show c - j + j = c by ring] at this
    have hb2 : (Int.gcd j (c - j) : ℤ) ∣ 2 * (2 * j) := dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hdj 2) 2
    exact dvd_one_of_prim hg (hab ▸ hb2) hb2 hdc
  · obtain ⟨hac, -, hu1, hv1, -⟩ := hC
    rw [hu1, hv1] at huv ⊢
    have hao : Odd a := by
      rcases Int.even_or_odd a with ⟨m, hm⟩ | ho
      · exfalso
        have h2a : (2 : ℤ) ∣ a := ⟨m, by omega⟩
        have h1 := dvd_one_of_prim hg h2a (dvd_mul_right 2 k) (hac ▸ h2a)
        norm_num at h1
      · exact ho
    have hko : Odd k := by
      rcases Int.even_or_odd k with hke | hko
      · exfalso
        have h1 : Odd (a - k) := hao.sub_even hke
        have h2 : Odd (a + k) := hao.add_even hke
        have h3 : Odd ((n : ℤ)) := huv ▸ h1.mul h2
        exact (Int.not_even_iff_odd.mpr h3) heven
      · exact hko
    obtain ⟨m, rfl⟩ := hao
    obtain ⟨l, rfl⟩ := hko
    have e1 : (2 * m + 1 - (2 * l + 1)) / 2 = m - l := by omega
    have e2 : (2 * m + 1 + (2 * l + 1)) / 2 = m + l + 1 := by omega
    refine ⟨by omega, by omega, ?_⟩
    rw [e1, e2]
    apply gcd_eq_one_of_dvd_one
    have hd1 : (Int.gcd (m - l) (m + l + 1) : ℤ) ∣ m - l := Int.gcd_dvd_left _ _
    have hd2 : (Int.gcd (m - l) (m + l + 1) : ℤ) ∣ m + l + 1 := Int.gcd_dvd_right _ _
    have ha : (Int.gcd (m - l) (m + l + 1) : ℤ) ∣ 2 * m + 1 := by
      have := dvd_add hd1 hd2
      rwa [show m - l + (m + l + 1) = 2 * m + 1 by ring] at this
    have hkk : (Int.gcd (m - l) (m + l + 1) : ℤ) ∣ 2 * l + 1 := by
      have := dvd_sub hd2 hd1
      rwa [show m + l + 1 - (m - l) = 2 * l + 1 by ring] at this
    exact dvd_one_of_prim hg ha (dvd_mul_of_dvd_right hkk 2) (hac ▸ ha)

theorem bc_four_dvd {n : ℕ} {a b c : ℤ} (hn : 1 ≤ n) (heven : Even (n : ℤ)) (hr : IsReducedForm n a b c)
    (hb : b ≠ 0) (hamb : a = b ∨ a = c) : 4 ∣ n := by
  obtain ⟨huv, -, -⟩ := bc_uv hn hr hb hamb
  obtain ⟨hu2, hv2, -⟩ := bc_even hn heven hr hb hamb
  obtain ⟨x, hx⟩ : ∃ x, uOf a b c = 2 * x := ⟨_, hu2⟩
  obtain ⟨y, hy⟩ : ∃ y, vOf a b c = 2 * y := ⟨_, hv2⟩
  rw [hx, hy] at huv
  have h : ((4 : ℕ) : ℤ) ∣ (n : ℤ) := ⟨x * y, by push_cast; linear_combination -huv⟩
  exact Int.natCast_dvd_natCast.mp h

/-! ### Counting -/

theorem mem_lowUnitary_of {M : ℕ} {x y : ℤ} (hx : 0 < x) (hxy : x < y) (hM : x * y = M)
    (hg : Int.gcd x y = 1) : x.natAbs ∈ lowUnitary M := by
  have hy : 0 < y := by linarith
  have hMn : M = x.natAbs * y.natAbs := by
    have : ((x.natAbs * y.natAbs : ℕ) : ℤ) = M := by
      simp only [Nat.cast_mul, Int.natCast_natAbs, abs_of_pos hx, abs_of_pos hy]
      exact hM
    exact_mod_cast this.symm
  have hx0 : 0 < x.natAbs := Int.natAbs_pos.mpr hx.ne'
  have hy0 : 0 < y.natAbs := Int.natAbs_pos.mpr hy.ne'
  have hdiv : M / x.natAbs = y.natAbs := by rw [hMn, Nat.mul_div_cancel_left _ hx0]
  have hM0 : M ≠ 0 := by rw [hMn]; exact Nat.mul_ne_zero hx0.ne' hy0.ne'
  simp only [lowUnitary, Finset.mem_filter, Nat.mem_divisors, hdiv]
  exact ⟨⟨⟨y.natAbs, hMn⟩, hM0⟩, hg, Int.natAbs_lt_natAbs_of_nonneg_of_lt hx.le hxy⟩

/-- The forms with b = 0 inject into `lowUnitary n` via a (n ≥ 2). -/
theorem card_A_le {n : ℕ} (hn : 2 ≤ n) :
    {t : ℤ × ℤ × ℤ | IsReducedForm n t.1 t.2.1 t.2.2 ∧ t.2.1 = 0}.ncard ≤ (lowUnitary n).card := by
  rw [← Set.ncard_coe_finset]
  refine Set.ncard_le_ncard_of_injOn (fun t => t.1.natAbs) ?_ ?_ (Finset.finite_toSet _)
  · rintro ⟨a, b, c⟩ ⟨hr, hb⟩
    simp only at hr hb
    subst hb
    have ha := red_pos (by omega) hr
    obtain ⟨hd, hba, hac, -, hg⟩ := hr
    have hn' : a * c = n := by linarith
    have hlt : a < c := by
      rcases hac.lt_or_eq with h | h
      · exact h
      · exfalso
        have h1 := dvd_one_of_prim hg (dvd_refl a) (dvd_zero a) (h ▸ dvd_refl a)
        have : a ≤ 1 := Int.le_of_dvd one_pos h1
        subst h
        have : a = 1 := by omega
        subst this
        omega
    have hgc : Int.gcd a c = 1 := gcd_eq_one_of_dvd_one
      (dvd_one_of_prim hg (Int.gcd_dvd_left _ _) (dvd_zero _) (Int.gcd_dvd_right _ _))
    exact Finset.mem_coe.mpr (mem_lowUnitary_of ha hlt hn' hgc)
  · rintro ⟨a, b, c⟩ ⟨hr, hb⟩ ⟨a', b', c'⟩ ⟨hr', hb'⟩ h
    simp only at hr hb hr' hb' h
    subst hb hb'
    have ha := red_pos (by omega) hr
    have ha' := red_pos (by omega) hr'
    have hae : a = a' := by
      rcases Int.natAbs_eq_natAbs_iff.mp h with h1 | h1
      · exact h1
      · omega
    subst hae
    have h1 : a * c = n := by linarith [hr.1]
    have h2 : a * c' = n := by linarith [hr'.1]
    have hce : c = c' := mul_left_cancel₀ ha.ne' (h1.trans h2.symm)
    rw [hce]

/-- n odd: the forms with b ≠ 0 inject into `lowUnitary n` via u. -/
theorem card_BC_le_odd {n : ℕ} (hn : 1 ≤ n) (hodd : Odd (n : ℤ))
    (hamb : ∀ a b c : ℤ, IsReducedForm n a b c → b = 0 ∨ a = b ∨ a = c) :
    {t : ℤ × ℤ × ℤ | IsReducedForm n t.1 t.2.1 t.2.2 ∧ t.2.1 ≠ 0}.ncard ≤ (lowUnitary n).card := by
  rw [← Set.ncard_coe_finset]
  have hamb' : ∀ a b c : ℤ, IsReducedForm n a b c → b ≠ 0 → a = b ∨ a = c := fun a b c hr hb =>
    (hamb a b c hr).resolve_left hb
  refine Set.ncard_le_ncard_of_injOn (fun t => (uOf t.1 t.2.1 t.2.2).natAbs) ?_ ?_ (Finset.finite_toSet _)
  · rintro ⟨a, b, c⟩ ⟨hr, hb⟩
    simp only at hr hb ⊢
    obtain ⟨huv, hu0, hlt⟩ := bc_uv hn hr hb (hamb' a b c hr hb)
    exact Finset.mem_coe.mpr
      (mem_lowUnitary_of hu0 hlt huv (bc_coprime_odd hn hodd hr hb (hamb' a b c hr hb)))
  · rintro ⟨a, b, c⟩ ⟨hr, hb⟩ ⟨a', b', c'⟩ ⟨hr', hb'⟩ h
    simp only at hr hb hr' hb' h
    have hu0 := (bc_uv hn hr hb (hamb' a b c hr hb)).2.1
    have hu0' := (bc_uv hn hr' hb' (hamb' a' b' c' hr' hb')).2.1
    have hue : uOf a b c = uOf a' b' c' := by
      rcases Int.natAbs_eq_natAbs_iff.mp h with h1 | h1
      · exact h1
      · omega
    exact bc_inj hn hr hr' hb hb' (hamb' a b c hr hb) (hamb' a' b' c' hr' hb') hue

/-- n even: the forms with b ≠ 0 inject into `lowUnitary (n/4)` via u/2. -/
theorem card_BC_le_even {n : ℕ} (hn : 1 ≤ n) (heven : Even (n : ℤ))
    (hamb : ∀ a b c : ℤ, IsReducedForm n a b c → b = 0 ∨ a = b ∨ a = c) :
    {t : ℤ × ℤ × ℤ | IsReducedForm n t.1 t.2.1 t.2.2 ∧ t.2.1 ≠ 0}.ncard ≤ (lowUnitary (n / 4)).card := by
  rw [← Set.ncard_coe_finset]
  have hamb' : ∀ a b c : ℤ, IsReducedForm n a b c → b ≠ 0 → a = b ∨ a = c := fun a b c hr hb =>
    (hamb a b c hr).resolve_left hb
  refine Set.ncard_le_ncard_of_injOn (fun t => (uOf t.1 t.2.1 t.2.2 / 2).natAbs) ?_ ?_
    (Finset.finite_toSet _)
  · rintro ⟨a, b, c⟩ ⟨hr, hb⟩
    simp only at hr hb ⊢
    obtain ⟨huv, hu0, hlt⟩ := bc_uv hn hr hb (hamb' a b c hr hb)
    obtain ⟨hu2, hv2, hg⟩ := bc_even hn heven hr hb (hamb' a b c hr hb)
    obtain ⟨x, hx⟩ : ∃ x, uOf a b c = 2 * x := ⟨_, hu2⟩
    obtain ⟨y, hy⟩ : ∃ y, vOf a b c = 2 * y := ⟨_, hv2⟩
    have hxd : uOf a b c / 2 = x := by omega
    have hyd : vOf a b c / 2 = y := by omega
    rw [hxd, hyd] at hg
    rw [hxd]
    rw [hx, hy] at huv
    have hx0 : 0 < x := by omega
    have hxy : x < y := by omega
    have hM : x * y = ((n / 4 : ℕ) : ℤ) := by
      rw [Int.natCast_div, ← huv, show 2 * x * (2 * y) = 4 * (x * y) by ring]
      push_cast
      rw [Int.mul_ediv_cancel_left _ (by norm_num)]
    exact Finset.mem_coe.mpr (mem_lowUnitary_of hx0 hxy hM hg)
  · rintro ⟨a, b, c⟩ ⟨hr, hb⟩ ⟨a', b', c'⟩ ⟨hr', hb'⟩ h
    simp only at hr hb hr' hb' h
    have hu0 := (bc_uv hn hr hb (hamb' a b c hr hb)).2.1
    have hu0' := (bc_uv hn hr' hb' (hamb' a' b' c' hr' hb')).2.1
    have hu2 := (bc_even hn heven hr hb (hamb' a b c hr hb)).1
    have hu2' := (bc_even hn heven hr' hb' (hamb' a' b' c' hr' hb')).1
    have hxe : uOf a b c / 2 = uOf a' b' c' / 2 := by
      rcases Int.natAbs_eq_natAbs_iff.mp h with h1 | h1
      · exact h1
      · omega
    have hue : uOf a b c = uOf a' b' c' := by rw [hu2, hu2', hxe]
    exact bc_inj hn hr hr' hb hb' (hamb' a b c hr hb) (hamb' a' b' c' hr' hb') hue

theorem primeFactors_card_le (n : ℕ) : n.primeFactors.card ≤ oddPrimeCount n + 1 := by
  have hsub : n.primeFactors ⊆ insert 2 (n.primeFactors.filter (· ≠ 2)) := by
    intro p hp
    by_cases h : p = 2
    · simp [h]
    · simp [hp, h]
  calc n.primeFactors.card ≤ (insert 2 (n.primeFactors.filter (· ≠ 2))).card := Finset.card_le_card hsub
    _ ≤ (n.primeFactors.filter (· ≠ 2)).card + 1 := Finset.card_insert_le _ _
    _ = oddPrimeCount n + 1 := rfl

theorem card_lowUnitary_le {M r : ℕ} (hω : M.primeFactors.card ≤ r + 1) : (lowUnitary M).card ≤ 2 ^ r := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp [lowUnitary]
  have h1 := two_mul_card_lowUnitary_le hM.ne'
  have h2 : 2 ^ M.primeFactors.card ≤ 2 ^ (r + 1) := Nat.pow_le_pow_right (by norm_num) hω
  rw [pow_succ] at h2
  generalize 2 ^ r = P at h2
  omega

theorem formClassNumber_one_le : formClassNumber 1 ≤ 1 := by
  unfold formClassNumber
  have hsub : {t : ℤ × ℤ × ℤ | IsReducedForm 1 t.1 t.2.1 t.2.2} ⊆ {((1 : ℤ), (0 : ℤ), (1 : ℤ))} := by
    rintro ⟨a, b, c⟩ hr
    simp only [Set.mem_ofPred_eq] at hr
    have ha := red_pos le_rfl hr
    obtain ⟨k, rfl⟩ := red_b_even hr
    obtain ⟨hd, hba, hac, -, -⟩ := hr
    have hk2 : (2 * k) ^ 2 ≤ a ^ 2 := sq_le_sq' (abs_le.mp hba).1 (abs_le.mp hba).2
    push_cast at hd
    have ha1 : a ≤ 1 := by nlinarith
    have ha1' : a = 1 := by omega
    subst ha1'
    have hk0 : k = 0 := by nlinarith
    subst hk0
    have hc : c = 1 := by linarith
    subst hc
    simp
  calc ({t : ℤ × ℤ × ℤ | IsReducedForm 1 t.1 t.2.1 t.2.2}).ncard
      ≤ ({((1 : ℤ), (0 : ℤ), (1 : ℤ))} : Set (ℤ × ℤ × ℤ)).ncard :=
        Set.ncard_le_ncard hsub (Set.finite_singleton _)
    _ = 1 := Set.ncard_singleton _

/-- **The genus bound, proved**: if n is idoneal then h(−4n) ≤ 2^(r(n)+1). -/
theorem genusBound_holds : GenusBound := by
  intro n hn
  obtain ⟨hn0, hamb⟩ := hn
  rcases Nat.lt_or_ge n 2 with hlt | h2
  · have h1 : n = 1 := by omega
    subst h1
    exact formClassNumber_one_le.trans Nat.one_le_two_pow
  unfold formClassNumber
  have hsplit : {t : ℤ × ℤ × ℤ | IsReducedForm n t.1 t.2.1 t.2.2}
      = {t : ℤ × ℤ × ℤ | IsReducedForm n t.1 t.2.1 t.2.2 ∧ t.2.1 = 0}
        ∪ {t : ℤ × ℤ × ℤ | IsReducedForm n t.1 t.2.1 t.2.2 ∧ t.2.1 ≠ 0} := by
    ext t
    simp only [Set.mem_ofPred_eq, Set.mem_union]
    by_cases h : t.2.1 = 0 <;> simp [h]
  rw [hsplit]
  refine (Set.ncard_union_le _ _).trans ?_
  have hA := (card_A_le h2).trans (card_lowUnitary_le (primeFactors_card_le n))
  have hBC : {t : ℤ × ℤ × ℤ | IsReducedForm n t.1 t.2.1 t.2.2 ∧ t.2.1 ≠ 0}.ncard ≤ 2 ^ oddPrimeCount n := by
    rcases Int.even_or_odd (n : ℤ) with he | ho
    · by_cases h4 : 4 ∣ n
      · refine (card_BC_le_even (by omega) he hamb).trans (card_lowUnitary_le ?_)
        exact (Finset.card_le_card (Nat.primeFactors_mono (Nat.div_dvd_of_dvd h4) (by omega))).trans
          (primeFactors_card_le n)
      · have hempty : {t : ℤ × ℤ × ℤ | IsReducedForm n t.1 t.2.1 t.2.2 ∧ t.2.1 ≠ 0} = ∅ := by
          ext ⟨a, b, c⟩
          simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
          intro hr hb
          exact h4 (bc_four_dvd (by omega) he hr hb ((hamb a b c hr).resolve_left hb))
        rw [hempty, Set.ncard_empty]
        exact Nat.zero_le _
    · exact (card_BC_le_odd (by omega) ho hamb).trans (card_lowUnitary_le (primeFactors_card_le n))
  rw [pow_succ]
  generalize 2 ^ oddPrimeCount n = P at hA hBC ⊢
  omega

/-- `idoneal_lt_d0` with the genus input discharged. -/
theorem idoneal_lt_d0_of_cnf (H : LeanClassics.SiegelExplicit.OAIDirichletSevenEighths)
    (hCNF : ClassNumberFormulaForms) (hN : IdonealNumericCover) {n : ℕ} (hn : IsIdoneal n) :
    (n : ℝ) < LeanClassics.IdonealConsts.d0 :=
  idoneal_lt_d0 H hCNF genusBound_holds hN hn

/-- `idoneal_mem_list65` with the genus input discharged. -/
theorem idoneal_mem_list65_of_cnf (H : LeanClassics.SiegelExplicit.OAIDirichletSevenEighths)
    (hCNF : ClassNumberFormulaForms) (hN : IdonealNumericCover) (hS : IdonealSearchCertificate)
    {n : ℕ} (hn : IsIdoneal n) : n ∈ LeanClassics.IdonealConsts.idonealList65 :=
  idoneal_mem_list65 H hCNF genusBound_holds hN hS hn

end LeanClassics.IdonealGenus
