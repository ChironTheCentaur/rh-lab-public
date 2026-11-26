import Mathlib

/-!
# The Hermite polynomials of Griffin–Ono–Rolen–Zagier, and their real simple zeros

GORZ (arXiv:1902.07321v2, PNAS 2019) normalise the Hermite polynomials by the generating function
`exp(−t² + X t) = ∑_d H_d(X) t^d / d!`, so `H_d(X) = ∑_k (−1)^k d! / (k! (d−2k)!) X^(d−2k)`.
Here `herm d` is defined by the three-term recurrence `H_{d+2} = X H_{d+1} − 2(d+1) H_d`
(`H_0 = 1`, `H_1 = X`), and `coeff_herm` proves the closed coefficient formula
`coeff (herm d) i = (d choose i) · hc (d − i)` with `hc (2k) = (−1)^k (2k)!/k!`, `hc (odd) = 0`.

Main results:
* `XiJensenLarge.exists_roots_of_sign_changes`: a real polynomial of degree `≤ N` that changes sign
  across `N` consecutive intervals is `c ∏ (X − ρ_i)` with one real `ρ_i` in each interval.
* `XiJensenLarge.isHyperbolic_of_sign_changes`: such a polynomial has only real zeros.
* `XiJensenLarge.herm_sign_points`: `herm d` takes alternating strict signs at `d + 1` increasing
  points (so it has `d` simple real zeros).
-/

open Polynomial Finset Filter Topology

namespace XiJensenLarge

/-! ### Coefficients -/

/-- `hc m = (−1)^(m/2) m! / (m/2)!` for even `m`, and `0` for odd `m`. These are `H_m(0)`. -/
noncomputable def hc (m : ℕ) : ℝ :=
  if Even m then (-1 : ℝ) ^ (m / 2) * (m.factorial : ℝ) / ((m / 2).factorial : ℝ) else 0

theorem hc_zero : hc 0 = 1 := by simp [hc]

theorem hc_one : hc 1 = 0 := by simp [hc]

theorem hc_add_two (m : ℕ) : hc (m + 2) = -(2 * ((m : ℝ) + 1)) * hc m := by
  unfold hc
  by_cases h : Even m
  · have h2 : Even (m + 2) := by simpa [Nat.even_add] using h
    simp only [h, h2, ↓reduceIte]
    obtain ⟨k, rfl⟩ := h
    have e1 : (k + k + 2) / 2 = k + 1 := by omega
    have e2 : (k + k) / 2 = k := by omega
    rw [e1, e2, show k + k + 2 = (k + k + 1) + 1 by ring, Nat.factorial_succ (k + k + 1),
      Nat.factorial_succ (k + k), Nat.factorial_succ k]
    have hk : (k.factorial : ℝ) ≠ 0 := by positivity
    push_cast
    field_simp
    ring
  · have h2 : ¬ Even (m + 2) := by simpa [Nat.even_add] using h
    simp only [h, h2, ↓reduceIte]
    ring

/-- The GORZ Hermite polynomials, by their three-term recurrence. -/
noncomputable def herm : ℕ → ℝ[X]
  | 0 => 1
  | 1 => X
  | (d + 2) => X * herm (d + 1) - C (2 * ((d : ℝ) + 1)) * herm d

theorem herm_add_two (d : ℕ) :
    herm (d + 2) = X * herm (d + 1) - C (2 * ((d : ℝ) + 1)) * herm d := rfl

/-- The closed form `coeff (herm d) i = (d choose i) · hc (d − i)`. -/
theorem coeff_herm (d i : ℕ) : (herm d).coeff i = (d.choose i : ℝ) * hc (d - i) := by
  induction d using Nat.strong_induction_on generalizing i with
  | _ d ih =>
    match d, ih with
    | 0, _ =>
      rcases i with _ | i
      · simp [herm, hc_zero]
      · simp [herm, coeff_one]
    | 1, _ =>
      rcases i with _ | _ | i
      · simp [herm, hc_one]
      · simp [herm, hc_zero]
      · simp [herm, coeff_X, Nat.choose_eq_zero_of_lt (show 1 < i + 1 + 1 by omega)]
    | d + 2, ih =>
      have ih1 := ih (d + 1) (by omega)
      have ih0 := ih d (by omega)
      rw [herm_add_two, coeff_sub, coeff_C_mul]
      rcases i with _ | i
      · rw [coeff_X_mul_zero, ih0, Nat.choose_zero_right, Nat.choose_zero_right,
          show d + 2 - 0 = d + 2 by omega, hc_add_two]
        simp
      · rw [coeff_X_mul, ih1, ih0, Nat.choose_succ_succ (d + 1) i]
        by_cases hid : i + 1 ≤ d
        · obtain ⟨m, rfl⟩ : ∃ m, d = i + 1 + m := ⟨d - (i + 1), by omega⟩
          rw [show i + 1 + m + 1 - i = m + 2 by omega, show i + 1 + m + 2 - (i + 1) = m + 2 by omega,
            show i + 1 + m - (i + 1) = m by omega, hc_add_two]
          have key := Nat.choose_mul_succ_eq (i + 1 + m) (i + 1)
          rw [show i + 1 + m + 1 - (i + 1) = m + 1 by omega] at key
          have key' : ((i + 1 + m).choose (i + 1) : ℝ) * ((i + 1 + m : ℕ) + 1 : ℝ) =
              ((i + 1 + m + 1).choose (i + 1) : ℝ) * ((m : ℝ) + 1) := by exact_mod_cast key
          push_cast at key' ⊢
          linear_combination (-2 * hc m) * key'
        · have h0 : d.choose (i + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
          have h1 : ((d + 1).choose (i + 1) : ℝ) * hc (d + 1 - i) = 0 := by
            rcases Nat.lt_or_ge d (i + 1) with h | h
            · rcases Nat.lt_or_ge (d + 1) (i + 1) with h' | h'
              · rw [Nat.choose_eq_zero_of_lt h']; simp
              · rw [show d + 1 - i = 1 by omega, hc_one]; simp
            · omega
          rw [h0, show d + 2 - (i + 1) = d + 1 - i by omega]
          simp only [Nat.succ_eq_add_one] at *
          push_cast
          linear_combination (-1 : ℝ) * h1

theorem coeff_herm_self (d : ℕ) : (herm d).coeff d = 1 := by
  rw [coeff_herm, Nat.choose_self, Nat.sub_self, hc_zero]; simp

theorem coeff_herm_of_lt {d i : ℕ} (h : d < i) : (herm d).coeff i = 0 := by
  rw [coeff_herm, Nat.choose_eq_zero_of_lt h]; simp

theorem natDegree_herm (d : ℕ) : (herm d).natDegree = d := by
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro i hi
    exact coeff_herm_of_lt (by exact_mod_cast hi)
  · rw [coeff_herm_self]; exact one_ne_zero

theorem monic_herm (d : ℕ) : (herm d).Monic := by
  rw [Monic, leadingCoeff, natDegree_herm, coeff_herm_self]

theorem eval_herm_add_two (d : ℕ) (x : ℝ) :
    (herm (d + 2)).eval x = x * (herm (d + 1)).eval x - 2 * ((d : ℝ) + 1) * (herm d).eval x := by
  simp [herm_add_two]

/-- Parity: `H_d(−x) = (−1)^d H_d(x)`. -/
theorem eval_herm_neg (d : ℕ) (x : ℝ) : (herm d).eval (-x) = (-1) ^ d * (herm d).eval x := by
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    match d, ih with
    | 0, _ => simp [herm]
    | 1, _ => simp [herm]
    | d + 2, ih =>
      rw [eval_herm_add_two, eval_herm_add_two, ih (d + 1) (by omega), ih d (by omega)]
      ring

/-! ### Sign changes force real simple zeros -/

theorem exists_root_of_mul_neg {p : ℝ[X]} {a b : ℝ} (hab : a < b) (h : p.eval a * p.eval b < 0) :
    ∃ c, a < c ∧ c < b ∧ p.eval c = 0 := by
  have hc : ContinuousOn (fun x => p.eval x) (Set.Icc a b) := p.continuous.continuousOn
  rcases mul_neg_iff.1 h with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · obtain ⟨c, ⟨h1, h2⟩, h3⟩ := intermediate_value_Ioo' hab.le hc ⟨hb, ha⟩
    exact ⟨c, h1, h2, h3⟩
  · obtain ⟨c, ⟨h1, h2⟩, h3⟩ := intermediate_value_Ioo hab.le hc ⟨ha, hb⟩
    exact ⟨c, h1, h2, h3⟩

theorem le_of_consec {t : ℕ → ℝ} {N : ℕ} (ht : ∀ i < N, t i < t (i + 1)) {i j : ℕ}
    (hij : i ≤ j) (hj : j ≤ N) : t i ≤ t j := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j hij ih => exact (ih (by omega)).trans (ht j (by omega)).le

theorem lt_of_consec {t : ℕ → ℝ} {N : ℕ} (ht : ∀ i < N, t i < t (i + 1)) {i j : ℕ}
    (hij : i < j) (hj : j ≤ N) : t i < t j :=
  (ht i (by omega)).trans_le (le_of_consec ht (by omega) hj)

/-- A real polynomial of degree `≤ N` changing sign across `N` consecutive intervals
`(t_i, t_{i+1})` is `c ∏ (X − ρ_i)` with `ρ_i ∈ (t_i, t_{i+1})`. -/
theorem exists_roots_of_sign_changes {p : ℝ[X]} {N : ℕ} (hdeg : p.natDegree ≤ N) {t : ℕ → ℝ}
    (ht : ∀ i < N, t i < t (i + 1)) (hs : ∀ i < N, p.eval (t i) * p.eval (t (i + 1)) < 0) :
    ∃ ρ : ℕ → ℝ, (∀ i < N, t i < ρ i ∧ ρ i < t (i + 1)) ∧
      p = C p.leadingCoeff * ∏ i ∈ range N, (X - C (ρ i)) := by
  have hex : ∀ i, ∃ c, i < N → (t i < c ∧ c < t (i + 1) ∧ p.eval c = 0) := by
    intro i
    by_cases hi : i < N
    · obtain ⟨c, h1, h2, h3⟩ := exists_root_of_mul_neg (ht i hi) (hs i hi)
      exact ⟨c, fun _ => ⟨h1, h2, h3⟩⟩
    · exact ⟨0, fun h => absurd h hi⟩
  choose ρ hρ using hex
  refine ⟨ρ, fun i hi => ⟨(hρ i hi).1, (hρ i hi).2.1⟩, ?_⟩
  rcases Nat.eq_zero_or_pos N with hN | hN
  · subst hN
    have h0 : p.natDegree = 0 := by omega
    rw [prod_range_zero, mul_one, leadingCoeff, h0]
    exact eq_C_of_natDegree_eq_zero h0
  have hp0 : p ≠ 0 := by
    intro h
    have := hs 0 hN
    rw [h] at this
    simp at this
  have hinj : Set.InjOn ρ (range N) := by
    intro i hi j hj hij
    simp only [coe_range, Set.mem_Iio] at hi hj
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · have := (hρ i hi).2.1.trans_le ((le_of_consec ht (by omega) hj.le).trans (hρ j hj).1.le)
      exact absurd hij this.ne
    · have := (hρ j hj).2.1.trans_le ((le_of_consec ht (by omega) hi.le).trans (hρ i hi).1.le)
      exact absurd hij.symm this.ne
  set S := (range N).image ρ with hS
  have hcardS : S.card = N := by rw [hS, card_image_of_injOn hinj, card_range]
  have hsub : S.val ≤ p.roots := by
    rw [Multiset.le_iff_subset S.nodup]
    intro x hx
    rw [Finset.mem_val, hS, mem_image] at hx
    obtain ⟨i, hi, rfl⟩ := hx
    rw [mem_roots hp0, IsRoot.def]
    exact (hρ i (mem_range.1 hi)).2.2
  have hle : Multiset.card p.roots ≤ Multiset.card S.val := by
    rw [Finset.card_val, hcardS]
    exact (card_roots' p).trans hdeg
  have heq : S.val = p.roots := Multiset.eq_of_le_of_card_le hsub hle
  have hcard : Multiset.card p.roots = p.natDegree := by
    apply le_antisymm (card_roots' p)
    rw [← heq, Finset.card_val, hcardS]
    exact hdeg
  have key := C_leadingCoeff_mul_prod_multiset_X_sub_C hcard
  rw [← heq, ← Finset.prod_eq_multiset_prod, hS, prod_image hinj] at key
  exact key.symm

theorem isHyperbolic_of_prod {p : ℝ[X]} {N : ℕ} {ρ : ℕ → ℝ} {c : ℝ} (hc : c ≠ 0)
    (hp : p = C c * ∏ i ∈ range N, (X - C (ρ i))) (z : ℂ) (hz : aeval z p = 0) : z.im = 0 := by
  rw [hp, map_mul, aeval_C, map_prod] at hz
  rcases mul_eq_zero.1 hz with h | h
  · exact absurd (by simpa using h) hc
  · obtain ⟨i, -, hi⟩ := prod_eq_zero_iff.1 h
    simp only [map_sub, aeval_X, aeval_C, sub_eq_zero] at hi
    rw [hi]
    simp

/-- Sign of a product with real zeros: `(−1)^#{i : x < ρ_i} ∏ (x − ρ_i) > 0` when `x` is no `ρ_i`. -/
theorem neg_one_pow_mul_prod_pos {N : ℕ} {ρ : ℕ → ℝ} {x : ℝ} (hx : ∀ i < N, x ≠ ρ i) :
    0 < (-1) ^ ((range N).filter (fun i => x < ρ i)).card * ∏ i ∈ range N, (x - ρ i) := by
  have h1 : ((-1 : ℝ) ^ ((range N).filter (fun i => x < ρ i)).card) =
      ∏ i ∈ range N, (if x < ρ i then (-1 : ℝ) else 1) := by
    rw [prod_ite, prod_const, prod_const_one, mul_one]
  rw [h1, ← prod_mul_distrib]
  apply prod_pos
  intro i hi
  have hne := hx i (mem_range.1 hi)
  split_ifs with h
  · linarith
  · rcases lt_or_gt_of_ne hne with h' | h'
    · exact absurd h' h
    · linarith

theorem card_filter_lt_eq {N i : ℕ} {ρ : ℕ → ℝ} {x : ℝ}
    (hx : ∀ k < N, (x < ρ k ↔ i ≤ k)) :
    ((range N).filter (fun k => x < ρ k)).card = N - i := by
  have : (range N).filter (fun k => x < ρ k) = Ico i N := by
    ext k
    simp only [mem_filter, mem_range, mem_Ico]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨(hx k h1).1 h2, h1⟩
    · rintro ⟨h1, h2⟩; exact ⟨h2, (hx k h2).2 h1⟩
  rw [this, Nat.card_Ico]

theorem mul_neg_of_alt {u v : ℝ} {m : ℕ} (hu : 0 < (-1) ^ (m + 1) * u) (hv : 0 < (-1) ^ m * v) :
    u * v < 0 := by
  have h := mul_pos hu hv
  have e : (-1 : ℝ) ^ (m + 1) * u * ((-1) ^ m * v) = -(u * v) := by
    rw [pow_succ]
    have : ((-1 : ℝ) ^ m) * (-1) ^ m = 1 := by rw [← mul_pow]; simp
    linear_combination (-(u * v)) * this
  linarith

/-- Alternating strict signs at `N + 1` increasing points give `N` real zeros. -/
theorem isHyperbolic_of_sign_changes {p : ℝ[X]} {N : ℕ} (hdeg : p.natDegree ≤ N) {t : ℕ → ℝ}
    (ht : ∀ i < N, t i < t (i + 1)) (hs : ∀ k ≤ N, 0 < (-1) ^ (N - k) * p.eval (t k)) (z : ℂ)
    (hz : aeval z p = 0) : z.im = 0 := by
  have hs' : ∀ i < N, p.eval (t i) * p.eval (t (i + 1)) < 0 := by
    intro i hi
    have h1 := hs i hi.le
    have h2 := hs (i + 1) hi
    rw [show N - i = (N - (i + 1)) + 1 by omega] at h1
    exact mul_neg_of_alt h1 h2
  obtain ⟨ρ, -, hρ⟩ := exists_roots_of_sign_changes hdeg ht hs'
  have hp0 : p ≠ 0 := by
    intro h
    have := hs 0 (Nat.zero_le _)
    rw [h] at this
    simp at this
  exact isHyperbolic_of_prod (leadingCoeff_ne_zero.2 hp0) hρ z hz

/-! ### Interlacing induction for `herm` -/

/-- Invariant: `herm (d+1) = ∏_{i ≤ d} (X − r_i)` with increasing `r`, `herm d` alternates at the
`r_i`, and `herm (d+1)` alternates at `d + 2` increasing points `t`. -/
def HermInv (d : ℕ) : Prop :=
  ∃ r t : ℕ → ℝ, (∀ i, i + 1 < d + 1 → r i < r (i + 1)) ∧
    herm (d + 1) = ∏ i ∈ range (d + 1), (X - C (r i)) ∧
    (∀ i < d + 1, 0 < (-1) ^ (d - i) * (herm d).eval (r i)) ∧
    (∀ i < d + 1, t i < t (i + 1)) ∧
    (∀ k ≤ d + 1, 0 < (-1) ^ (d + 1 - k) * (herm (d + 1)).eval (t k))

theorem hermInv_zero : HermInv 0 := by
  refine ⟨fun _ => 0, fun k => if k = 0 then -1 else 1, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi; omega
  · simp [herm]
  · intro i hi
    have : i = 0 := by omega
    subst this; simp [herm]
  · intro i hi
    have : i = 0 := by omega
    subst this; norm_num
  · intro k hk
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hk with rfl | rfl <;> simp [herm]

theorem hermInv_succ {d : ℕ} (h : HermInv d) : HermInv (d + 1) := by
  obtain ⟨r, -, hr, hprod, hsign, -, -⟩ := h
  -- values of `herm (d+2)` at the zeros of `herm (d+1)`
  have hval : ∀ i < d + 1, 0 < (-1) ^ (d + 1 - i) * (herm (d + 2)).eval (r i) := by
    intro i hi
    have hz : (herm (d + 1)).eval (r i) = 0 := by
      rw [hprod, eval_prod]
      exact prod_eq_zero (mem_range.2 hi) (by simp)
    rw [eval_herm_add_two, hz, show d + 1 - i = (d - i) + 1 by omega, pow_succ]
    have := hsign i hi
    have hd : (0 : ℝ) < 2 * ((d : ℝ) + 1) := by positivity
    nlinarith
  -- a far point where `herm (d+2)` is positive
  have htend := Polynomial.tendsto_atTop_of_leadingCoeff_nonneg (herm (d + 2))
    (by rw [degree_eq_natDegree (monic_herm _).ne_zero, natDegree_herm]; norm_cast; omega)
    (by rw [(monic_herm _).leadingCoeff]; norm_num)
  obtain ⟨b, hb1, hb2⟩ := ((htend.eventually (eventually_gt_atTop 0)).and
    (eventually_gt_atTop (max (r d) (-r 0)))).exists
  have hb3 : r d < b := (le_max_left _ _).trans_lt hb2
  have hb4 : -b < r 0 := by have := (le_max_right (r d) (-r 0)).trans_lt hb2; linarith
  have ha : 0 < (-1) ^ (d + 2) * (herm (d + 2)).eval (-b) := by
    rw [eval_herm_neg, ← mul_assoc, ← pow_add, ← two_mul, pow_mul]; simpa using hb1
  set t : ℕ → ℝ := fun k => if k = 0 then -b else if k ≤ d + 1 then r (k - 1) else b with ht
  have ht0 : t 0 = -b := by simp [ht]
  have htr : ∀ k < d + 1, t (k + 1) = r k := by
    intro k hk; simp [ht, show k + 1 ≤ d + 1 by omega]
  have htb : t (d + 2) = b := by simp [ht]
  have hcons : ∀ i < d + 2, t i < t (i + 1) := by
    intro i hi
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · rw [ht0, htr 0 (by omega)]; exact hb4
    · obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
      by_cases hk : k + 1 < d + 1
      · rw [htr k (by omega), htr (k + 1) hk]; exact hr k hk
      · have : k = d := by omega
        subst this
        rw [htr k (by omega), htb]; exact hb3
  have hsgn : ∀ k ≤ d + 2, 0 < (-1) ^ (d + 2 - k) * (herm (d + 2)).eval (t k) := by
    intro k hk
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · rw [ht0]; simpa using ha
    · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      by_cases hj : j < d + 1
      · rw [htr j hj, show d + 2 - (j + 1) = d + 1 - j by omega]; exact hval j hj
      · have : j = d + 1 := by omega
        subst this
        rw [htb]; simpa using hb1
  -- the new zeros
  have hs' : ∀ i < d + 2, (herm (d + 2)).eval (t i) * (herm (d + 2)).eval (t (i + 1)) < 0 := by
    intro i hi
    have h1 := hsgn i hi.le
    have h2 := hsgn (i + 1) hi
    rw [show d + 2 - i = (d + 2 - (i + 1)) + 1 by omega] at h1
    exact mul_neg_of_alt h1 h2
  obtain ⟨ρ, hρ, hprod'⟩ := exists_roots_of_sign_changes (by rw [natDegree_herm]) hcons hs'
  rw [(monic_herm _).leadingCoeff, C_1, one_mul] at hprod'
  refine ⟨ρ, t, ?_, hprod', ?_, hcons, hsgn⟩
  · intro i hi
    exact (hρ i (by omega)).2.trans (hρ (i + 1) (by omega)).1
  · intro i hi
    have hx : ∀ k < d + 1, (ρ i < r k ↔ i ≤ k) := by
      intro k hk
      constructor
      · intro h
        by_contra hik
        have : r k ≤ ρ i := by
          rw [← htr k hk]
          exact (le_of_consec hcons (by omega) (by omega)).trans (hρ i hi).1.le
        linarith
      · intro hik
        rw [← htr k hk]
        exact (hρ i hi).2.trans_le (le_of_consec hcons (by omega) (by omega))
    have hne : ∀ k < d + 1, ρ i ≠ r k := by
      intro k hk heq
      by_cases hik : i ≤ k
      · exact (lt_irrefl _ (heq ▸ (hx k hk).2 hik))
      · rw [← htr k hk] at heq
        have := (le_of_consec hcons (by omega : k + 1 ≤ i) (by omega)).trans_lt (hρ i hi).1
        linarith [heq ▸ this]
    have hpos := neg_one_pow_mul_prod_pos (N := d + 1) hne
    rw [card_filter_lt_eq hx] at hpos
    rw [hprod, eval_prod]
    simpa [show d + 1 - i = d + 1 - i from rfl] using hpos

theorem hermInv (d : ℕ) : HermInv d := by
  induction d with
  | zero => exact hermInv_zero
  | succ d ih => exact hermInv_succ ih

/-- `herm d` alternates in sign at `d + 1` increasing points. -/
theorem herm_sign_points (d : ℕ) : ∃ t : ℕ → ℝ, (∀ i < d, t i < t (i + 1)) ∧
    ∀ k ≤ d, 0 < (-1) ^ (d - k) * (herm d).eval (t k) := by
  rcases d with _ | d
  · exact ⟨fun _ => 0, fun i hi => absurd hi (Nat.not_lt_zero _), fun k hk => by
      have : k = 0 := by omega
      subst this; simp [herm]⟩
  · obtain ⟨-, t, -, -, -, ht, hs⟩ := hermInv d
    exact ⟨t, ht, hs⟩

/-- `herm d` has only real zeros (indeed `d` simple ones). -/
theorem herm_hyperbolic (d : ℕ) (z : ℂ) (hz : aeval z (herm d) = 0) : z.im = 0 := by
  obtain ⟨t, ht, hs⟩ := herm_sign_points d
  exact isHyperbolic_of_sign_changes (natDegree_herm d).le ht hs z hz

end XiJensenLarge
