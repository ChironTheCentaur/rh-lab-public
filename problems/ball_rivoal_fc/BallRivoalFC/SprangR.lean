import BallRivoalFC.PartialFrac

/-!
# Rung R3: Sprang's `R_n^{(D)}`, integrality and symmetry (Sprang Lemmas 1.2–1.3)

Sprang, arXiv:1802.09410v1, §1 pp. 3–4. Mathlib only; no hypotheses.

* `factorial_dvd_pow_mul_prod`: `n! ∣ Dⁿ ∏_{m<n} (a + mD)` for natural `D` and integer `a` (p-adic count:
  `p ∣ D` uses `v_p(n!) ≤ n`; `p ∤ D` inverts `D` mod `p^{v_p(n!)}`).
* `sprang_lemma12` (**Lemma 1.2**): `n!/gcd(Dⁿ,n!) ∣ ∏_{j=k}^{n+k−1} (Dj + i)` for all integers `k, i`.
* `lagrange_div`, `isPF_linprod`: `∏_{m<n}(αt+β_m)/∏_{j=0}^{n}(t+j)` has an integral expansion of level `1` when
  `n! ∣ ∏_m(−αk+β_m)` for each pole `k`; coefficients `(−1)^k binom(n,k) ∏_m(−αk+β_m)/n!`.
* `isPF_facA` … `isPF_facT`: Sprang's six level-1 factors (p. 4); the twisted ones by Lemma 1.2's core.
* `numer_split`, `sprangR_eq_prod`: the factorisation of `R_n^{(D)}` into `s` of them.
* `isPF_sprangR`, `sprang_lemma13_integral` (**Lemma 1.3, integrality**): level `s` (not `s+1`), so
  `d_n^{s−i} a_{i,k} ∈ ℤ` for every expansion.
* `sprangR_reflect`: `R(−n−t) = (−1)^{3Dn+1+(n+1)(s+1)} R(t)`.
* `sprang_lemma13_symm` (**Lemma 1.3, symmetry**, any `s`): `a_{i,k} = (−1)^{3Dn+1+(n+1)(s+1)} (−1)^i a_{i,n−k}`;
  `sprang_lemma13_symm_odd`: Sprang's printed form `(−1)^{i−1}(−1)^{nD}` for odd `s` (his Lemma 2.1 takes `s` odd).
  For even `s` with `n` even the printed sign is wrong (`D = 3, n = 2, s = 10`, `controls/sprangR_examples.py`).
* `exR`, `exR2`: worked examples (`D = 1, n = 2, s = 3` and `D = 2, n = 1, s = 6`); the exponent `s − i` is sharp
  (`exR_wrong_exponent`) and the opposite symmetry sign is false (`exR_wrong_sign`, `exR2_wrong_sign`).

Not here: **Lemma 1.4** (deferred to R4). As printed (all `k, l ≤ n`) it is false: in every case tested it fails at
some `k = 0, l = n` (there `t₀ = n + j/D` is not a zero of `R`), and only there; the range Lemma 1.5 uses, `l ≤ k`,
passes (`controls/sprangR_examples.py`).
-/

namespace BallRivoalFC

open Finset Filter Topology Polynomial
open scoped Nat

/-! ## Lemma 1.2 -/

/-- Core divisibility: `n! ∣ Dⁿ · ∏_{m<n} (a + m D)` for every natural `D` and integer `a`. -/
theorem factorial_dvd_pow_mul_prod (D n : ℕ) (a : ℤ) :
    ((n ! : ℕ) : ℤ) ∣ (D : ℤ) ^ n * ∏ m ∈ range n, (a + m * D) := by
  set X : ℤ := (D : ℤ) ^ n * ∏ m ∈ range n, (a + m * D) with hX
  rcases eq_or_ne X 0 with h0 | h0
  · rw [h0]; exact dvd_zero _
  rw [Int.natCast_dvd]
  have hXn : X.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr h0
  refine (Nat.factorization_prime_le_iff_dvd (Nat.factorial_ne_zero n) hXn).mp fun p hp => ?_
  rw [← hp.pow_dvd_iff_le_factorization hXn, ← Int.natCast_dvd, Nat.cast_pow]
  set e := (n !).factorization p with he
  by_cases hpD : p ∣ D
  · have hen : e ≤ n := by
      have := Fact.mk hp
      rw [he, Nat.factorization_def _ hp]
      exact padicValNat_factorial_le (p := p) n
    refine dvd_trans ?_ (dvd_mul_right _ _)
    refine dvd_trans (pow_dvd_pow _ hen) ?_
    exact pow_dvd_pow_of_dvd (Int.natCast_dvd_natCast.mpr hpD) n
  · have hcop : Nat.Coprime D (p ^ e) :=
      Nat.Coprime.pow_right e ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpD).symm
    have : NeZero (p ^ e) := ⟨pow_ne_zero _ hp.ne_zero⟩
    rw [show ((p : ℤ) ^ e) = ((p ^ e : ℕ) : ℤ) by push_cast; rfl, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
    set c : ℕ := ((a : ZMod (p ^ e)) * (D : ZMod (p ^ e))⁻¹).val with hc
    have hDinv : (D : ZMod (p ^ e)) * (D : ZMod (p ^ e))⁻¹ = 1 := ZMod.coe_mul_inv_eq_one D hcop
    have ha : (a : ZMod (p ^ e)) = D * c := by
      rw [hc, ZMod.natCast_zmod_val, ← mul_assoc, mul_comm (D : ZMod (p ^ e)), mul_assoc, hDinv,
        mul_one]
    have hfac : ((c.ascFactorial n : ℕ) : ZMod (p ^ e)) = 0 := by
      rw [ZMod.natCast_eq_zero_iff]
      exact dvd_trans (Nat.ordProj_dvd _ _) (Nat.factorial_dvd_ascFactorial c n)
    rw [Nat.ascFactorial_eq_prod_range, Nat.cast_prod] at hfac
    rw [hX]
    push_cast
    rw [ha]
    have : ∏ m ∈ range n, ((D : ZMod (p ^ e)) * c + m * D) =
        (D : ZMod (p ^ e)) ^ n * ∏ m ∈ range n, ((c + m : ℕ) : ZMod (p ^ e)) := by
      rw [show (D : ZMod (p ^ e)) ^ n = ∏ _m ∈ range n, (D : ZMod (p ^ e)) by simp,
        ← prod_mul_distrib]
      refine prod_congr rfl fun m _ => ?_
      push_cast; ring
    rw [this, hfac, mul_zero, mul_zero]

/-- **Sprang Lemma 1.2.** For every natural `D` (Sprang takes `D ≥ 1`; `D = 0` is also true), `n!/gcd(Dⁿ, n!)` divides `∏_{j=k}^{n+k−1} (D j + i)` for all integers `k, i`. -/
theorem sprang_lemma12 (D n : ℕ) (k i : ℤ) :
    (((n ! / Nat.gcd (D ^ n) (n !) : ℕ)) : ℤ) ∣ ∏ m ∈ range n, ((D : ℤ) * (k + m) + i) := by
  set g := Nat.gcd (D ^ n) (n !) with hg
  have hgpos : 0 < g := Nat.gcd_pos_of_pos_right _ (Nat.factorial_pos n)
  have h1 := factorial_dvd_pow_mul_prod D n (D * k + i)
  have hprod : ∏ m ∈ range n, ((D * k + i : ℤ) + m * D) = ∏ m ∈ range n, ((D : ℤ) * (k + m) + i) :=
    prod_congr rfl fun m _ => by ring
  rw [hprod] at h1
  have hn : n ! = (n ! / g) * g := (Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)).symm
  have hd : D ^ n = (D ^ n / g) * g := (Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)).symm
  rw [hn, show (D : ℤ) ^ n = ((D ^ n : ℕ) : ℤ) by push_cast; rfl, hd] at h1
  rw [Nat.cast_mul, Nat.cast_mul] at h1
  have h2 : ((n ! / g : ℕ) : ℤ) ∣ ((D ^ n / g : ℕ) : ℤ) * ∏ m ∈ range n, ((D : ℤ) * (k + m) + i) := by
    have hg0 : (g : ℤ) ≠ 0 := by exact_mod_cast hgpos.ne'
    rw [show ((D ^ n / g : ℕ) : ℤ) * (g : ℤ) * ∏ m ∈ range n, ((D : ℤ) * (k + m) + i) =
      (((D ^ n / g : ℕ) : ℤ) * ∏ m ∈ range n, ((D : ℤ) * (k + m) + i)) * g by ring,
      ] at h1
    exact (mul_dvd_mul_iff_right hg0).mp h1
  refine Int.dvd_of_dvd_mul_right_of_gcd_one h2 ?_
  have := Nat.coprime_div_gcd_div_gcd (m := D ^ n) (n := n !) hgpos
  rw [Int.gcd_natCast_natCast]
  exact this.symm

/-! ## Lagrange interpolation over the poles `{0, …, n}` -/

/-- `∏_{j ≤ n, j ≠ k} (j − k) = (−1)^k k! (n−k)!`. -/
lemma prod_erase_sub (k : ℕ) : ∀ n, k ≤ n →
    ∏ j ∈ (range (n + 1)).erase k, ((j : ℚ) - k) = (-1) ^ k * k ! * (n - k)! := by
  intro n hkn
  induction n, hkn using Nat.le_induction with
  | base =>
    rw [range_add_one, erase_insert notMem_range_self, Nat.sub_self, Nat.factorial_zero,
      Nat.cast_one, mul_one, ← prod_range_reflect]
    have : ∀ j ∈ range k, (((k - 1 - j : ℕ) : ℚ) - k) = (-1) * ((j : ℚ) + 1) := by
      intro j hj
      have hj := mem_range.mp hj
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
      push_cast; ring
    rw [prod_congr rfl this, prod_mul_distrib, prod_const, card_range]
    congr 1
    rw [← Finset.prod_range_add_one_eq_factorial]
    push_cast; rfl
  | succ n hkn ih =>
    rw [range_add_one, erase_insert_of_ne (by omega), prod_insert (by simp), ih,
      show n + 1 - k = (n - k) + 1 by omega, Nat.factorial_succ]
    push_cast
    rw [Nat.cast_sub hkn]
    ring

lemma prod_erase_sub_ne_zero (n k : ℕ) :
    ∏ j ∈ (range (n + 1)).erase k, ((j : ℝ) - k) ≠ 0 := by
  rw [prod_ne_zero_iff]
  intro j hj
  rw [sub_ne_zero]
  exact_mod_cast (mem_erase.mp hj).1

/-- **Lagrange.** For a real polynomial `P` of degree `≤ n` and a good `t`,
`P(t)/∏_{j=0}^{n}(t+j) = ∑_k P(−k)/∏_{j≠k}(j−k) · 1/(t+k)`. -/
theorem lagrange_div (n : ℕ) (P : ℝ[X]) (hP : P.natDegree ≤ n) (t : ℝ) (ht : Good n t) :
    P.eval t / ∏ j ∈ range (n + 1), (t + j) =
      ∑ k ∈ range (n + 1),
        (P.eval (-(k : ℝ)) / ∏ j ∈ (range (n + 1)).erase k, ((j : ℝ) - k)) / (t + k) := by
  set c : ℕ → ℝ := fun k => P.eval (-(k : ℝ)) / ∏ j ∈ (range (n + 1)).erase k, ((j : ℝ) - k) with hc
  set Q : ℝ[X] := ∑ k ∈ range (n + 1), C (c k) * ∏ j ∈ (range (n + 1)).erase k, (X + C (j : ℝ)) with hQ
  have hQdeg : Q.natDegree ≤ n := by
    refine (natDegree_sum_le _ _).trans ?_
    refine Finset.sup_le fun k hk => ?_
    refine (natDegree_C_mul_le _ _).trans ((natDegree_prod_le _ _).trans ?_)
    simp only [natDegree_X_add_C, sum_const, smul_eq_mul, mul_one]
    rw [card_erase_of_mem hk, card_range]; omega
  have hPQ : P = Q := by
    refine eq_of_degree_sub_lt_of_eval_finset_eq ((range (n + 1)).image fun k : ℕ => -(k : ℝ)) ?_ ?_
    · rw [card_image_of_injective _ (fun a b h => by simpa using h), card_range]
      refine lt_of_le_of_lt (degree_le_of_natDegree_le ((natDegree_sub_le _ _).trans
        (max_le hP hQdeg))) ?_
      exact_mod_cast Nat.lt_succ_self n
    · intro x hx
      obtain ⟨k, hk, rfl⟩ := mem_image.mp hx
      rw [hQ, eval_finsetSum, sum_eq_single k]
      · rw [eval_mul, eval_C, eval_prod]
        have : ∏ j ∈ (range (n + 1)).erase k, eval (-(k : ℝ)) (X + C (j : ℝ)) =
            ∏ j ∈ (range (n + 1)).erase k, ((j : ℝ) - k) :=
          prod_congr rfl fun j _ => by simp; ring
        rw [this, hc]
        field_simp [prod_erase_sub_ne_zero n k]
      · intro k' _ hne
        rw [eval_mul, eval_prod, prod_eq_zero (i := k) (mem_erase.mpr ⟨Ne.symm hne, hk⟩) (by simp),
          mul_zero]
      · intro h; exact absurd hk h
  rw [show P.eval t = Q.eval t by rw [hPQ], hQ, eval_finsetSum, sum_div]
  refine sum_congr rfl fun k hk => ?_
  rw [eval_mul, eval_C, eval_prod, ← mul_prod_erase _ _ hk]
  have hE : ∏ j ∈ (range (n + 1)).erase k, eval t (X + C (j : ℝ)) ≠ 0 := by
    rw [prod_ne_zero_iff]
    intro j hj
    simpa using ht j (mem_of_mem_erase hj)
  have hk' : t + k ≠ 0 := ht k hk
  rw [hc]
  simp only [eval_add, eval_X, eval_C] at hE ⊢
  field_simp

/-- A product of `n` linear factors `∏_{m<n} (α t + β_m)` over `∏_{j=0}^{n} (t+j)` has an integral expansion of level
`1` as soon as `n! ∣ ∏_{m<n} (−α k + β_m)` for every `k ≤ n`: its coefficients are
`(−1)^k binom(n,k) · ∏_m (−α k + β_m) / n!`. -/
theorem isPF_linprod (n : ℕ) (α : ℚ) (β : ℕ → ℚ)
    (hint : ∀ k ≤ n, IsZ ((∏ m ∈ range n, (α * (-(k : ℚ)) + β m)) / n !)) :
    IsPF n 1 (fun t => (∏ m ∈ range n, ((α : ℝ) * t + β m)) / ∏ j ∈ range (n + 1), (t + j)) := by
  set P : ℝ[X] := ∏ m ∈ range n, (C (α : ℝ) * X + C (β m : ℝ)) with hP
  have hPdeg : P.natDegree ≤ n := by
    refine (natDegree_prod_le _ _).trans ?_
    refine (sum_le_sum fun m _ => natDegree_linear_le).trans ?_
    simp
  set c : ℕ → ℕ → ℚ := fun _ k =>
    (∏ m ∈ range n, (α * (-(k : ℚ)) + β m)) / ∏ j ∈ (range (n + 1)).erase k, ((j : ℚ) - k) with hc
  refine ⟨c, fun i hi k hk => ?_, fun t ht => ?_⟩
  · have hi1 : i = 1 := by simp at hi; omega
    subst hi1
    have hk := mem_range_succ_iff.mp hk
    obtain ⟨z, hz⟩ := hint k hk
    refine ⟨(-1) ^ k * (n.choose k) * z, ?_⟩
    simp only [Nat.sub_self, pow_zero, one_mul, hc]
    rw [prod_erase_sub k n hk]
    have hfac : ((n ! : ℕ) : ℚ) = (n.choose k) * k ! * (n - k)! := by
      exact_mod_cast (Nat.choose_mul_factorial_mul_factorial hk).symm
    have hz' : ∏ m ∈ range n, (α * (-(k : ℚ)) + β m) = z * n ! := by
      rw [← hz]; field_simp
    rw [hz', hfac]
    push_cast
    have h1 : ((k ! : ℕ) : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
    have h2 : (((n - k)! : ℕ) : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
    field_simp
    rw [show ((-1 : ℚ) ^ k) ^ 2 = 1 by rw [← pow_mul, mul_comm, pow_mul]; norm_num]
    ring
  · have hPt : ∀ x : ℝ, P.eval x = ∏ m ∈ range n, ((α : ℝ) * x + β m) := fun x => by
      simp [hP, eval_prod]
    show _ = (∏ m ∈ range n, ((α : ℝ) * t + β m)) / ∏ j ∈ range (n + 1), (t + j)
    rw [← hPt, lagrange_div n P hPdeg t ht, pfEval, Icc_self, sum_singleton]
    refine sum_congr rfl fun k _ => ?_
    rw [hPt, hc, pow_one]
    push_cast
    rfl

/-! ## The six kinds of level-1 factors (Sprang p. 4) -/

lemma isZ_div_factorial {n : ℕ} {Y : ℤ} (h : ((n ! : ℕ) : ℤ) ∣ Y) : IsZ ((Y : ℚ) / n !) := by
  obtain ⟨z, rfl⟩ := h
  refine ⟨z, ?_⟩
  have : ((n ! : ℕ) : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  push_cast
  field_simp

/-- `∏_{j=0}^{n} (t + j)`. -/
noncomputable def piN (n : ℕ) (t : ℝ) : ℝ := ∏ j ∈ range (n + 1), (t + j)

lemma piN_ne_zero {n : ℕ} {t : ℝ} (ht : Good n t) : piN n t ≠ 0 :=
  prod_ne_zero_iff.mpr fun j hj => ht j hj

/-- `n! / ∏_{j=0}^{n} (t+j)`. -/
noncomputable def facA (n : ℕ) (t : ℝ) : ℝ := (n ! : ℝ) / piN n t

/-- `∏_{q<n} (t − n + q)` (Sprang's `∏_{j=1}^{n} (t − j)`). -/
noncomputable def numB (n : ℕ) (t : ℝ) : ℝ := ∏ q ∈ range n, (t + ((q : ℝ) - n))

/-- `∏_{q<n} (t + n + 1 + q)` (Sprang's `∏_{j=1}^{n} (t + n + j)`). -/
noncomputable def numC (n : ℕ) (t : ℝ) : ℝ := ∏ q ∈ range n, (t + ((n : ℝ) + 1 + q))

/-- `∏_{q<n} (t + c + q + (r+1)/D)`: residue `r + 1 ∈ {1..D−1}`, offset `c ∈ {−n, 0, n}` give Sprang's three
twisted products `∏_{j=1}^{n} (t − j + i/D)`, `∏ (t + j − i/D)`, `∏ (t + n + j − i/D)` (up to `i ↔ D − i`). -/
noncomputable def twM (D n r : ℕ) (c : ℤ) (t : ℝ) : ℝ := ∏ q ∈ range n, (t + ((c : ℝ) + q + ((r : ℝ) + 1) / D))

/-- `numB / ∏_{j=0}^{n} (t+j)`. -/
noncomputable def facB (n : ℕ) (t : ℝ) : ℝ := numB n t / piN n t

/-- `numC / ∏_{j=0}^{n} (t+j)`. -/
noncomputable def facC (n : ℕ) (t : ℝ) : ℝ := numC n t / piN n t

/-- The twisted factor `D^{2n} twM / ∏_{j=0}^{n} (t+j)`. -/
noncomputable def facT (D n r : ℕ) (c : ℤ) (t : ℝ) : ℝ := (D : ℝ) ^ (2 * n) * twM D n r c t / piN n t

theorem isPF_facA (n : ℕ) : IsPF n 1 (facA n) := by
  have h := isPF_linprod n 0 (fun m => (m : ℚ) + 1) fun k _ => by
    simp only [zero_mul, zero_add]
    have : ∏ m ∈ range n, ((m : ℚ) + 1) = ((n ! : ℕ) : ℚ) := by
      rw [← Finset.prod_range_add_one_eq_factorial]; push_cast; rfl
    rw [this, div_self (by exact_mod_cast Nat.factorial_ne_zero n)]
    exact IsZ.one
  refine isPF_congr h fun t _ => ?_
  simp only [facA, piN, Rat.cast_zero, zero_mul, zero_add]
  congr 1
  rw [← Finset.prod_range_add_one_eq_factorial]
  push_cast; rfl

theorem isPF_facB (n : ℕ) : IsPF n 1 (facB n) := by
  have h := isPF_linprod n 1 (fun q => (q : ℚ) - n) fun k _ => by
    have hd := factorial_dvd_pow_mul_prod 1 n (-(k : ℤ) - n)
    have := isZ_div_factorial hd
    convert this using 2
    push_cast
    simp only [one_pow, one_mul]
    refine prod_congr rfl fun m _ => by ring
  refine isPF_congr h fun t _ => ?_
  simp [facB, numB, piN]

theorem isPF_facC (n : ℕ) : IsPF n 1 (facC n) := by
  have h := isPF_linprod n 1 (fun q => (n : ℚ) + 1 + q) fun k _ => by
    have hd := factorial_dvd_pow_mul_prod 1 n ((n : ℤ) + 1 - k)
    have := isZ_div_factorial hd
    convert this using 2
    push_cast
    simp only [one_pow, one_mul]
    refine prod_congr rfl fun m _ => by ring
  refine isPF_congr h fun t _ => ?_
  simp [facC, numC, piN]

/-- The twisted factors are integral: this is where Lemma 1.2 enters. -/
theorem isPF_facT {D : ℕ} (hD : 1 ≤ D) (n r : ℕ) (c : ℤ) : IsPF n 1 (facT D n r c) := by
  have hD0 : (D : ℝ) ≠ 0 := by exact_mod_cast (show D ≠ 0 by omega)
  have h := isPF_linprod n ((D : ℚ) ^ 2) (fun q => (D : ℚ) ^ 2 * (c + q) + D * (r + 1)) fun k _ => by
    have hd := factorial_dvd_pow_mul_prod D n (D * (c - k) + (r + 1))
    have := isZ_div_factorial hd
    convert this using 2
    push_cast
    rw [show (D : ℚ) ^ n = ∏ _q ∈ range n, (D : ℚ) by simp, ← prod_mul_distrib]
    refine prod_congr rfl fun m _ => by ring
  refine isPF_congr h fun t _ => ?_
  simp only [facT, twM, piN]
  congr 1
  rw [show (D : ℝ) ^ (2 * n) = ∏ _q ∈ range n, (D : ℝ) ^ 2 by rw [prod_const, card_range, pow_mul],
    ← prod_mul_distrib]
  refine prod_congr rfl fun q _ => ?_
  push_cast
  field_simp

/-- Integral expansions of level `a` raised to the power `m + 1` have level `a (m + 1)`. -/
lemma isPF_pow {n a : ℕ} {F : ℝ → ℝ} (hF : IsPF n a F) : ∀ m : ℕ,
    IsPF n (a * (m + 1)) (fun t => F t ^ (m + 1)) := by
  intro m
  induction m with
  | zero => simpa using hF
  | succ m ih =>
    have h := isPF_mul ih hF
    rw [show a * (m + 1) + a = a * (m + 1 + 1) by ring] at h
    exact isPF_congr h fun t _ => by ring

/-- A product over a finset of level-`b` factors, times a level-`a` factor, has level `a + #s · b`. -/
lemma isPF_mul_prod {ι : Type*} [DecidableEq ι] (s : Finset ι) {n a b : ℕ} {F : ℝ → ℝ} {G : ι → ℝ → ℝ}
    (hF : IsPF n a F) (hG : ∀ x ∈ s, IsPF n b (G x)) :
    IsPF n (a + #s * b) (fun t => F t * ∏ x ∈ s, G x t) := by
  induction s using Finset.induction_on with
  | empty => simpa using hF
  | insert x s hx ih =>
    have h := isPF_mul (ih fun y hy => hG y (mem_insert_of_mem hy)) (hG x (mem_insert_self x s))
    rw [show a + #(insert x s) * b = a + #s * b + b by rw [card_insert_of_notMem hx]; ring]
    refine isPF_congr h fun t _ => ?_
    rw [prod_insert hx]; ring

/-! ## Sprang's `R_n^{(D)}` and Lemma 1.3 -/

/-- Sprang's rational function (p. 3):
`R_n^{(D)}(t) = D^{6(D−1)n} (n!)^{s−(3D−1)} ∏_{j=0}^{3Dn} (t − n + j/D) / ∏_{j=0}^{n} (t+j)^{s+1}`. -/
noncomputable def sprangR (D n s : ℕ) (t : ℝ) : ℝ :=
  (D : ℝ) ^ (6 * (D - 1) * n) * (n ! : ℝ) ^ (s - (3 * D - 1)) *
    (∏ j ∈ range (3 * D * n + 1), (t - n + j / D)) / ∏ j ∈ range (n + 1), (t + j) ^ (s + 1)

lemma prod_range_mul_eq (f : ℕ → ℝ) (D : ℕ) : ∀ M : ℕ,
    ∏ j ∈ range (M * D), f j = ∏ q ∈ range M, ∏ r ∈ range D, f (q * D + r) := by
  intro M
  induction M with
  | zero => simp
  | succ M ih => rw [show (M + 1) * D = M * D + D by ring, prod_range_add, ih, prod_range_succ]

/-- The numerator of `R_n^{(D)}`, split by residues mod `D` into Sprang's blocks. -/
theorem numer_split {D : ℕ} (hD : 1 ≤ D) (n : ℕ) (t : ℝ) :
    ∏ j ∈ range (3 * D * n + 1), (t - n + j / D) =
      numB n t * piN n t * numC n t *
        ∏ r ∈ range (D - 1), (twM D n r (-(n : ℤ)) t * twM D n r 0 t * twM D n r n t) := by
  obtain ⟨E, rfl⟩ : ∃ E, D = E + 1 := ⟨D - 1, by omega⟩
  have hD0 : ((E + 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero E
  rw [prod_range_succ, show 3 * (E + 1) * n = (3 * n) * (E + 1) by ring, prod_range_mul_eq _ (E + 1) (3 * n),
    Finset.prod_comm, prod_range_succ', show E + 1 - 1 = E by omega]
  -- residue 0
  have h0 : (∏ q ∈ range (3 * n), (t - n + ((q * (E + 1) + 0 : ℕ) : ℝ) / ((E + 1 : ℕ) : ℝ))) *
      (t - n + ((3 * n * (E + 1) : ℕ) : ℝ) / ((E + 1 : ℕ) : ℝ)) = numB n t * piN n t * numC n t := by
    have hf : ∀ q : ℕ, (t - n + ((q * (E + 1) + 0 : ℕ) : ℝ) / ((E + 1 : ℕ) : ℝ)) = t - n + q := fun q => by
      push_cast; field_simp; ring
    simp only [hf]
    rw [show ((3 * n * (E + 1) : ℕ) : ℝ) / ((E + 1 : ℕ) : ℝ) = (3 * n : ℕ) by push_cast; field_simp,
      ← prod_range_succ, show 3 * n + 1 = n + ((n + 1) + n) by ring, prod_range_add, prod_range_add,
      numB, numC, piN]
    have e1 : ∏ x ∈ range (n + 1), (t - n + ((n + x : ℕ) : ℝ)) = ∏ j ∈ range (n + 1), (t + j) :=
      prod_congr rfl fun x _ => by push_cast; ring
    have e2 : ∏ x ∈ range n, (t - n + ((n + (n + 1 + x) : ℕ) : ℝ)) =
        ∏ q ∈ range n, (t + ((n : ℝ) + 1 + q)) :=
      prod_congr rfl fun x _ => by push_cast; ring
    have e3 : ∏ x ∈ range n, (t - n + (x : ℝ)) = ∏ q ∈ range n, (t + ((q : ℝ) - n)) :=
      prod_congr rfl fun x _ => by ring
    rw [e1, e2, e3]; ring
  -- residues 1..E
  have h1 : ∀ r ∈ range E, ∏ q ∈ range (3 * n), (t - n + ((q * (E + 1) + (r + 1) : ℕ) : ℝ) / ((E + 1 : ℕ) : ℝ)) =
      twM (E + 1) n r (-(n : ℤ)) t * twM (E + 1) n r 0 t * twM (E + 1) n r n t := by
    intro r _
    rw [show 3 * n = n + (n + n) by ring, prod_range_add, prod_range_add, mul_assoc, twM, twM, twM]
    congr 1
    · refine prod_congr rfl fun q _ => ?_
      push_cast; field_simp; ring
    · congr 1
      · refine prod_congr rfl fun q _ => ?_
        push_cast; field_simp; ring
      · refine prod_congr rfl fun q _ => ?_
        push_cast; field_simp; ring
  rw [prod_congr rfl h1, ← h0]
  ring

lemma prod_three_div (E : ℕ) (c P : ℝ) (f g h : ℕ → ℝ) :
    ∏ r ∈ range E, (c * f r / P * (c * g r / P) * (c * h r / P)) =
      c ^ (3 * E) * (∏ r ∈ range E, (f r * g r * h r)) * (P⁻¹) ^ (3 * E) := by
  have : ∀ r ∈ range E, c * f r / P * (c * g r / P) * (c * h r / P) =
      c ^ 3 * (P⁻¹) ^ 3 * (f r * g r * h r) := fun r _ => by ring
  rw [prod_congr rfl this, prod_mul_distrib, prod_const, card_range, pow_mul, pow_mul]
  ring

/-- **Factorisation** (Sprang p. 4): at good points,
`R_n^{(D)} = facA^{s−3D+1} · facB · facC · ∏_{r=1}^{D−1} (three twisted factors)`. -/
theorem sprangR_eq_prod {D n s : ℕ} (hD : 1 ≤ D) (hs : 3 * D ≤ s) {t : ℝ} (ht : Good n t) :
    sprangR D n s t = facA n t ^ (s - (3 * D - 1)) * (facB n t * facC n t *
      ∏ r ∈ range (D - 1), (facT D n r (-(n : ℤ)) t * facT D n r 0 t * facT D n r n t)) := by
  have hP := piN_ne_zero ht
  simp only [facT]
  rw [prod_three_div, sprangR, numer_split hD, prod_pow, ← piN]
  obtain ⟨E, rfl⟩ : ∃ E, D = E + 1 := ⟨D - 1, by omega⟩
  obtain ⟨e, rfl⟩ : ∃ e, s = e + 3 * E + 2 := ⟨s - (3 * E + 2), by omega⟩
  rw [show e + 3 * E + 2 - (3 * (E + 1) - 1) = e by omega, show E + 1 - 1 = E by omega]
  simp only [facA, facB, facC, inv_pow, div_pow]
  field_simp
  ring

/-- `R_n^{(D)}` has an integral expansion of level `s` (not `s + 1`: the numerator cancels one order at each
pole). -/
theorem isPF_sprangR {D n s : ℕ} (hD : 1 ≤ D) (hs : 3 * D ≤ s) : IsPF n s (sprangR D n s) := by
  have hA := isPF_pow (isPF_facA n) (s - 3 * D)
  have hBC := isPF_mul (isPF_facB n) (isPF_facC n)
  have hT : ∀ r ∈ range (D - 1), IsPF n (1 + 1 + 1)
      (fun t => facT D n r (-(n : ℤ)) t * facT D n r 0 t * facT D n r n t) := fun r _ =>
    isPF_mul (isPF_mul (isPF_facT hD n r _) (isPF_facT hD n r _)) (isPF_facT hD n r _)
  have h := isPF_mul hA (isPF_mul_prod (range (D - 1)) hBC hT)
  rw [card_range, show 1 * (s - 3 * D + 1) + (1 + 1 + (D - 1) * (1 + 1 + 1)) = s by
    obtain ⟨E, rfl⟩ : ∃ E, D = E + 1 := ⟨D - 1, by omega⟩
    rw [show E + 1 - 1 = E by omega]; omega] at h
  refine isPF_congr h fun t ht => ?_
  rw [sprangR_eq_prod hD hs ht, show s - (3 * D - 1) = s - 3 * D + 1 by omega]

/-- **Sprang Lemma 1.3, integrality.** For `D ≥ 1`, `s ≥ 3D`, every partial-fraction expansion
`R_n^{(D)}(t) = ∑_{i=1}^{s} ∑_{k=0}^{n} a_{i,k}/(t+k)^i` has `d_n^{s−i} a_{i,k} ∈ ℤ`. -/
theorem sprang_lemma13_integral {D n s : ℕ} (hD : 1 ≤ D) (hs : 3 * D ≤ s) {a : ℕ → ℕ → ℚ}
    (ha : ∀ t, Good n t → pfEval n s a t = sprangR D n s t) :
    ∀ i ∈ Icc 1 s, ∀ k ∈ range (n + 1), IsZ ((dn n : ℚ) ^ (s - i) * a i k) :=
  PFIntegral_of_isPF (isPF_sprangR hD hs) ha

/-- The sign in Sprang's symmetry: `R_n^{(D)}(−n−t) = ε · R_n^{(D)}(t)`. -/
def sprangSign (D n s : ℕ) : ℕ := 3 * D * n + 1 + (n + 1) * (s + 1)

/-- **Reflection.** `R_n^{(D)}(−n−t) = (−1)^{3Dn+1+(n+1)(s+1)} R_n^{(D)}(t)` for every real `t` (both sides are
`0` at the poles). For odd `s` the sign is `(−1)^{nD+1}`. (Sprang prints `R(−n−t) = (−1)^{nD} R(−t)`.) -/
theorem sprangR_reflect {D : ℕ} (hD : 1 ≤ D) (n s : ℕ) (t : ℝ) :
    sprangR D n s (-n - t) = (-1) ^ sprangSign D n s * sprangR D n s t := by
  have hnum : ∏ j ∈ range (3 * D * n + 1), ((-n - t) - n + (j : ℝ) / D) =
      (-1) ^ (3 * D * n + 1) * ∏ j ∈ range (3 * D * n + 1), (t - n + (j : ℝ) / D) := by
    rw [← prod_range_reflect (fun j : ℕ => t - n + (j : ℝ) / D), ← card_range (3 * D * n + 1), ← prod_const,
      card_range, ← prod_mul_distrib]
    refine prod_congr rfl fun j hj => ?_
    have hj := mem_range.mp hj
    rw [show 3 * D * n + 1 - 1 - j = 3 * D * n - j by omega, Nat.cast_sub (by omega)]
    have hD' : (D : ℝ) ≠ 0 := by exact_mod_cast (show D ≠ 0 by omega)
    push_cast
    field_simp
    ring
  have hden : ∏ j ∈ range (n + 1), ((-n - t) + j) ^ (s + 1) =
      (-1) ^ ((n + 1) * (s + 1)) * ∏ j ∈ range (n + 1), (t + j) ^ (s + 1) := by
    rw [← prod_range_reflect (fun j : ℕ => (t + j) ^ (s + 1)),
      show ((-1 : ℝ) ^ ((n + 1) * (s + 1))) = ∏ _j ∈ range (n + 1), (-1 : ℝ) ^ (s + 1) by
        rw [prod_const, card_range, ← pow_mul, mul_comm], ← prod_mul_distrib]
    refine prod_congr rfl fun j hj => ?_
    have hj := mem_range.mp hj
    rw [show n + 1 - 1 - j = n - j by omega, Nat.cast_sub (by omega), ← mul_pow]
    congr 1; ring
  rw [sprangR, sprangR, hnum, hden, sprangSign, pow_add (-1 : ℝ) (3 * D * n + 1)]
  have h1 : ((-1 : ℝ) ^ ((n + 1) * (s + 1)))⁻¹ = (-1 : ℝ) ^ ((n + 1) * (s + 1)) := by
    rw [← inv_pow, inv_neg, inv_one]
  rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv, h1]
  ring

lemma good_reflect {n : ℕ} {t : ℝ} (ht : Good n t) : Good n (-n - t) := by
  intro k hk h0
  have hk' := mem_range_succ_iff.mp hk
  have := ht (n - k) (mem_range_succ_iff.mpr (Nat.sub_le n k))
  apply this
  rw [Nat.cast_sub hk']
  linarith

/-- **Sprang Lemma 1.3, symmetry** (general `s`): `a_{i,k} = (−1)^{3Dn+1+(n+1)(s+1)} (−1)^i a_{i,n−k}`. -/
theorem sprang_lemma13_symm {D n s : ℕ} (hD : 1 ≤ D) {a : ℕ → ℕ → ℚ}
    (ha : ∀ t, Good n t → pfEval n s a t = sprangR D n s t) :
    ∀ i ∈ Icc 1 s, ∀ k ∈ range (n + 1), a i k = (-1) ^ sprangSign D n s * (-1) ^ i * a i (n - k) := by
  set b : ℕ → ℕ → ℚ := fun i k => (-1) ^ sprangSign D n s * (-1) ^ i * a i (n - k) with hb
  refine pfEval_coeff_unique (n := n) (a := s) (c := a) (e := b) fun t ht => ?_
  rw [ha t ht]
  have hr := ha (-n - t) (good_reflect ht)
  rw [sprangR_reflect hD] at hr
  have hε : ((-1 : ℝ) ^ sprangSign D n s) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have hbt : pfEval n s b t = (-1) ^ sprangSign D n s * pfEval n s a (-n - t) := by
    simp only [pfEval, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_range_reflect]
    refine sum_congr rfl fun k hk => ?_
    have hk' := mem_range.mp hk
    rw [show n + 1 - 1 - k = n - k by omega]
    simp only [hb]
    rw [show n - (n - k) = k by omega, Nat.cast_sub (by omega)]
    push_cast
    rw [show -(n : ℝ) - t + k = -(t + (n - k)) by ring, neg_pow (t + ((n : ℝ) - k)) i,
      mul_comm ((-1 : ℝ) ^ i), ← div_div, div_eq_mul_inv _ ((-1 : ℝ) ^ i), ← inv_pow, inv_neg, inv_one]
    ring
  rw [hbt, hr]
  linear_combination (-sprangR D n s t) * hε

/-- **Sprang Lemma 1.3, symmetry, as printed** (`s` odd): `a_{i,k} = (−1)^{i−1} (−1)^{nD} a_{i,n−k}`. -/
theorem sprang_lemma13_symm_odd {D n s : ℕ} (hD : 1 ≤ D) (hs : Odd s) {a : ℕ → ℕ → ℚ}
    (ha : ∀ t, Good n t → pfEval n s a t = sprangR D n s t) :
    ∀ i ∈ Icc 1 s, ∀ k ∈ range (n + 1), a i k = (-1) ^ (i - 1) * (-1) ^ (n * D) * a i (n - k) := by
  intro i hi k hk
  rw [sprang_lemma13_symm hD ha i hi k hk]
  obtain ⟨u, rfl⟩ := hs
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by have := (mem_Icc.mp hi).1; omega⟩
  congr 1
  rw [← pow_add, ← pow_add, sprangSign, show j + 1 - 1 = j by omega,
    show 3 * D * n + 1 + (n + 1) * (2 * u + 1 + 1) + (j + 1) =
      (j + n * D) + 2 * (D * n + 1 + (n + 1) * (u + 1)) by ring, pow_add, pow_mul]
  norm_num

/-! ## Worked examples (non-vacuity; the exponent and the sign are sharp)

Coefficients computed with sympy (`controls/sprangR_examples.py`) and re-proved here by `field_simp; ring`. -/

/-- The expansion of `R_2^{(1)}` with `s = 3`: `2(t−2)(t−1)(t+3)(t+4)/(t(t+1)(t+2))^3`. -/
def exR : ℕ → ℕ → ℚ := fun i k =>
  if i = 1 then (if k = 0 then 95 else if k = 1 then -190 else if k = 2 then 95 else 0)
  else if i = 2 then (if k = 0 then -65/2 else if k = 2 then 65/2 else 0)
  else if i = 3 then (if k = 0 then 6 else if k = 1 then -72 else if k = 2 then 6 else 0)
  else 0

lemma exR_expansion : ∀ t, Good 2 t → pfEval 2 3 exR t = sprangR 1 2 3 t := by
  intro t ht
  have h0 : t ≠ 0 := by simpa using ht 0 (by simp)
  have h1 : t + 1 ≠ 0 := by simpa using ht 1 (by simp)
  have h2 : t + 2 ≠ 0 := by simpa using ht 2 (by simp)
  simp [pfEval, exR, sprangR, Finset.sum_range_succ, Finset.prod_range_succ,
    show Icc 1 3 = {1, 2, 3} by decide, Nat.factorial]
  field_simp
  ring

/-- Lemma 1.3 on the example: `d_2^{3−2} a_{2,0} = −65 ∈ ℤ`. -/
theorem exR_integral : IsZ ((dn 2 : ℚ) ^ (3 - 2) * exR 2 0) :=
  sprang_lemma13_integral (D := 1) (n := 2) (s := 3) le_rfl (by norm_num) exR_expansion 2 (by decide) 0
    (by simp)

/-- The exponent `s − i` cannot be lowered: `d_2^{3−2−1} a_{2,0} = −65/2`. -/
theorem exR_wrong_exponent : ¬ IsZ ((dn 2 : ℚ) ^ (3 - 2 - 1) * exR 2 0) := by
  rintro ⟨z, hz⟩
  norm_num [exR] at hz
  have : (2 : ℚ) * z = -65 := by linarith
  have : (2 : ℤ) * z = -65 := by exact_mod_cast this
  omega

/-- Lemma 1.3 symmetry on the example (`ε = (−1)^19`): `a_{1,0} = ε (−1)^1 a_{1,2}`. -/
theorem exR_symm : exR 1 0 = (-1) ^ sprangSign 1 2 3 * (-1) ^ 1 * exR 1 (2 - 0) :=
  sprang_lemma13_symm (D := 1) (n := 2) (s := 3) le_rfl exR_expansion 1 (by decide) 0 (by simp)

/-- The opposite sign is false on the example. -/
theorem exR_wrong_sign : exR 1 0 ≠ -((-1) ^ sprangSign 1 2 3 * (-1) ^ 1 * exR 1 (2 - 0)) := by
  norm_num [exR, sprangSign]

/-- A twisted example, `D = 2`, `n = 1`, `s = 6`:
`R_1^{(2)} = 8(t−1)(t+2)(2t−1)(2t+1)(2t+3)/(t(t+1))^6`. -/
def exR2 : ℕ → ℕ → ℚ := fun i k =>
  if i = 2 then (if k = 0 then 1176 else if k = 1 then -1176 else 0)
  else if i = 3 then (if k = 0 then -1176 else if k = 1 then -1176 else 0)
  else if i = 4 then (if k = 0 then 728 else if k = 1 then -728 else 0)
  else if i = 5 then (if k = 0 then -280 else if k = 1 then -280 else 0)
  else if i = 6 then (if k = 0 then 48 else if k = 1 then -48 else 0)
  else 0

lemma exR2_expansion : ∀ t, Good 1 t → pfEval 1 6 exR2 t = sprangR 2 1 6 t := by
  intro t ht
  have h0 : t ≠ 0 := by simpa using ht 0 (by simp)
  have h1 : t + 1 ≠ 0 := by simpa using ht 1 (by simp)
  simp [pfEval, exR2, sprangR, Finset.sum_range_succ, Finset.prod_range_succ,
    show Icc 1 6 = {1, 2, 3, 4, 5, 6} by decide, Nat.factorial]
  field_simp
  ring

/-- Lemma 1.3 symmetry on the twisted example (`ε = (−1)^21`): `a_{2,0} = ε (−1)^2 a_{2,1}`. -/
theorem exR2_symm : exR2 2 0 = (-1) ^ sprangSign 2 1 6 * (-1) ^ 2 * exR2 2 (1 - 0) :=
  sprang_lemma13_symm (D := 2) (n := 1) (s := 6) (by norm_num) exR2_expansion 2 (by decide) 0 (by simp)

/-- The opposite sign is false on the twisted example. -/
theorem exR2_wrong_sign : exR2 2 0 ≠ -((-1) ^ sprangSign 2 1 6 * (-1) ^ 2 * exR2 2 (1 - 0)) := by
  norm_num [exR2, sprangSign]

end BallRivoalFC
