import Mathlib

/-!
# Ball–Rivoal endgame (rung R1): Sprang's linear forms imply FC's `infinite_irrational_at_odd`

Sprang, *Infinitely many odd zeta values are irrational. By elementary means*, arXiv:1802.09410v1, §3.

`SprangForms m` packages what Sprang's §§1–2 deliver for `D = 2^{m+1}`: for each `β < m + 1` (so `u = D/d = 2^{β+1}`)
a sequence of real linear forms
`form_β(n) = ∑_{i odd, 3 ≤ i ≤ s} a_i(n) ((2^i)^{β+1} − 1) ζ(i) + b_β(n)`
whose coefficients `a_i(n)` do **not** depend on `β`, with `q_n a_i(n), q_n b_β(n) ∈ ℤ`, `q_n · form_β(n) → 0`, and
`form_β(n) / ρ_n → 2^{β+1} − 1` for one common normaliser `ρ_n` (Sprang: `q_n = d_n^s`, `ρ_n = r_n^{(D,D)}`).

From `∀ m, SprangForms m` we prove formal-conjectures' statement verbatim. Our elimination replaces Sprang's matrix
inversion and sign check: the weights are the coefficients of `Q(x) = (x − 1) ∏_{k=1}^{m} (x − 2^{2k+1})`, which
kill `ζ(3), …, ζ(2m+1)`, and the limit `Q(2) ≠ 0` gives non-vanishing.

`SprangForms m` itself is proved in `Assembly.lean` (rung R8, `sprangForms`).
-/

namespace BallRivoalFC

open Filter Topology Finset Polynomial

/-- `ζ(i)` as a real series, in Mathlib's indexing (`n = 0` contributes `1/0 = 0`). -/
noncomputable def zetaR (i : ℕ) : ℝ := ∑' n : ℕ, 1 / (n : ℝ) ^ i

/-- The odd indices `3 ≤ i ≤ s`. -/
def oddIdx (s : ℕ) : Finset ℕ := (Finset.range (s + 1)).filter (fun i => 3 ≤ i ∧ Odd i)

/-- Sprang's `r̂_n^{(D,d)}` with `D/d = 2^{β+1}`, written through its coefficients. -/
noncomputable def form (s : ℕ) (a : ℕ → ℝ) (b : ℝ) (β : ℕ) : ℝ :=
  (∑ i ∈ oddIdx s, a i * (((2 : ℝ) ^ i) ^ (β + 1) - 1) * zetaR i) + b

/-- What Sprang's §§1–2 provide for `D = 2^{m+1}` (proved for every `m` in `Assembly.lean`: `sprangForms`). -/
def SprangForms (m : ℕ) : Prop :=
  ∃ (s : ℕ) (q : ℕ → ℕ) (a : ℕ → ℕ → ℝ) (b : ℕ → ℕ → ℝ) (ρ : ℕ → ℝ),
    (∀ n, 0 < q n) ∧
    (∀ n i, ∃ z : ℤ, (q n : ℝ) * a n i = z) ∧
    (∀ n β, ∃ z : ℤ, (q n : ℝ) * b n β = z) ∧
    (∀ β < m + 1, Tendsto (fun n => (q n : ℝ) * form s (a n) (b n β) β) atTop (𝓝 0)) ∧
    (∀ β < m + 1,
      Tendsto (fun n => form s (a n) (b n β) β / ρ n) atTop (𝓝 ((2 : ℝ) ^ (β + 1) - 1)))

/-! ## The elimination polynomial -/

/-- The indices to eliminate, `3, 5, …, 2m+1`. -/
def elimSet (m : ℕ) : Finset ℕ := (Finset.Icc 1 m).image (fun k => 2 * k + 1)

lemma card_elimSet_le (m : ℕ) : (elimSet m).card ≤ m := by
  unfold elimSet
  exact (card_image_le).trans (by simp)

/-- `Q(x) = (x − 1) ∏_{i ∈ E} (x − 2^i)` over `ℤ`. -/
noncomputable def elimPoly (m : ℕ) : ℤ[X] :=
  (X - 1) * ∏ i ∈ elimSet m, (X - C ((2 : ℤ) ^ i))

/-- The same polynomial over `ℝ`. -/
noncomputable def elimPolyR (m : ℕ) : ℝ[X] := (elimPoly m).map (Int.castRingHom ℝ)

lemma eval_elimPolyR (m : ℕ) (x : ℝ) :
    (elimPolyR m).eval x = (x - 1) * ∏ i ∈ elimSet m, (x - (2 : ℝ) ^ i) := by
  simp [elimPolyR, elimPoly, eval_map, eval₂_finsetProd, eval₂_pow]

lemma natDegree_elimPoly_le (m : ℕ) : (elimPoly m).natDegree ≤ m + 1 := by
  unfold elimPoly
  refine (natDegree_mul_le).trans ?_
  have h1 : (X - 1 : ℤ[X]).natDegree ≤ 1 := by
    simpa using (natDegree_X_sub_C_le (1 : ℤ))
  have h2 : (∏ i ∈ elimSet m, (X - C ((2 : ℤ) ^ i))).natDegree ≤ m := by
    refine (natDegree_prod_le _ _).trans ?_
    have hs : ∑ i ∈ elimSet m, (X - C ((2 : ℤ) ^ i)).natDegree ≤ ∑ _i ∈ elimSet m, 1 :=
      sum_le_sum fun i _ => natDegree_X_sub_C_le (R := ℤ) _
    refine hs.trans ?_
    simpa using card_elimSet_le m
  omega

lemma natDegree_elimPolyR_le (m : ℕ) : (elimPolyR m).natDegree ≤ m + 1 :=
  natDegree_map_le.trans (natDegree_elimPoly_le m)

lemma coeff_elimPolyR (m β : ℕ) : (elimPolyR m).coeff β = ((elimPoly m).coeff β : ℝ) := by
  simp [elimPolyR, coeff_map]

/-- `∑_{β ≤ m} Q_{β+1} (x^{β+1} − 1) = Q(x)`, since `Q(1) = 0` and `deg Q ≤ m + 1`. -/
lemma sum_coeff_mul_pow_sub_one (m : ℕ) (x : ℝ) :
    ∑ β ∈ range (m + 1), ((elimPoly m).coeff (β + 1) : ℝ) * (x ^ (β + 1) - 1) =
      (elimPolyR m).eval x := by
  have hdeg : (elimPolyR m).natDegree < m + 2 := by
    have := natDegree_elimPolyR_le m; omega
  have hx := eval_eq_sum_range' (p := elimPolyR m) hdeg x
  have h1 := eval_eq_sum_range' (p := elimPolyR m) hdeg 1
  have hQ1 : (elimPolyR m).eval 1 = 0 := by simp [eval_elimPolyR]
  have key : ∑ β ∈ range (m + 2), (elimPolyR m).coeff β * (x ^ β - 1) =
      (elimPolyR m).eval x := by
    simp only [mul_sub, mul_one, sum_sub_distrib]
    rw [← hx]
    simp only [one_pow, mul_one] at h1
    rw [← h1, hQ1, sub_zero]
  rw [← key, sum_range_succ' _ (m + 1)]
  simp [coeff_elimPolyR]

lemma eval_elimPolyR_two_ne_zero (m : ℕ) : (elimPolyR m).eval 2 ≠ 0 := by
  rw [eval_elimPolyR]
  refine mul_ne_zero (by norm_num) ?_
  rw [prod_ne_zero_iff]
  intro i hi
  obtain ⟨k, hk, rfl⟩ := mem_image.mp hi
  have hk1 : 1 ≤ k := (mem_Icc.mp hk).1
  have : (2 : ℝ) ^ 1 < 2 ^ (2 * k + 1) := pow_lt_pow_right₀ (by norm_num) (by omega)
  intro h
  rw [pow_one] at this
  linarith

lemma eval_elimPolyR_of_mem (m : ℕ) {i : ℕ} (hi : i ∈ elimSet m) :
    (elimPolyR m).eval ((2 : ℝ) ^ i) = 0 := by
  rw [eval_elimPolyR]
  refine mul_eq_zero_of_right _ ?_
  exact prod_eq_zero hi (sub_self _)

/-! ## Rational numbers have a common denominator -/

lemma exists_common_den {ι : Type*} (S : Finset ι) (x : ι → ℝ) (hx : ∀ i ∈ S, ∃ r : ℚ, x i = r) :
    ∃ D : ℕ, 0 < D ∧ ∀ i ∈ S, ∃ z : ℤ, (D : ℝ) * x i = z := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨1, one_pos, by simp⟩
  | insert j S hj ih =>
    obtain ⟨D, hD, hDS⟩ := ih fun i hi => hx i (mem_insert_of_mem hi)
    obtain ⟨r, hr⟩ := hx j (mem_insert_self j S)
    refine ⟨D * r.den, Nat.mul_pos hD r.den_pos, ?_⟩
    intro i hi
    rcases mem_insert.mp hi with rfl | hi
    · refine ⟨D * r.num, ?_⟩
      rw [hr]
      push_cast
      rw [mul_assoc, ← Rat.cast_natCast r.den, ← Rat.cast_mul, Rat.den_mul_eq_num]
      push_cast; ring
    · obtain ⟨z, hz⟩ := hDS i hi
      refine ⟨z * r.den, ?_⟩
      push_cast
      rw [← hz]; ring

/-! ## The endgame -/

/-- If every `ζ(i)` with `i > 2m+1` odd is rational, `SprangForms m` is contradictory. -/
theorem false_of_sprangForms (m : ℕ) (hS : SprangForms m)
    (hrat : ∀ k, m + 1 ≤ k → ∃ r : ℚ, zetaR (2 * k + 1) = r) : False := by
  obtain ⟨s, q, a, b, ρ, hq, ha, hb, hlim, hratio⟩ := hS
  -- weights `w_β = Q_{β+1}`
  set w : ℕ → ℤ := fun β => (elimPoly m).coeff (β + 1) with hw
  set L : ℕ → ℝ := fun n => ∑ β ∈ range (m + 1), (w β : ℝ) * form s (a n) (b n β) β with hL
  -- `L n` regrouped by zeta value
  have hL' : ∀ n, L n = (∑ i ∈ oddIdx s, a n i * (elimPolyR m).eval ((2 : ℝ) ^ i) * zetaR i) +
      ∑ β ∈ range (m + 1), (w β : ℝ) * b n β := by
    intro n
    simp only [hL, form, mul_add, sum_add_distrib, mul_sum]
    congr 1
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_coeff_mul_pow_sub_one m ((2 : ℝ) ^ i), mul_sum, sum_mul]
    refine sum_congr rfl fun β _ => ?_
    simp only [hw]; ring
  -- every `Q(2^i) ζ(i)` is rational
  have hxrat : ∀ i ∈ oddIdx s, ∃ r : ℚ, (elimPolyR m).eval ((2 : ℝ) ^ i) * zetaR i = r := by
    intro i hi
    by_cases hE : i ∈ elimSet m
    · exact ⟨0, by rw [eval_elimPolyR_of_mem m hE]; simp⟩
    · obtain ⟨-, h3, k, rfl⟩ := by simpa [oddIdx] using hi
      have hk : m + 1 ≤ k := by
        by_contra hk
        exact hE (mem_image.mpr ⟨k, mem_Icc.mpr ⟨by omega, by omega⟩, rfl⟩)
      obtain ⟨r, hr⟩ := hrat k hk
      refine ⟨(elimPoly m).eval (2 ^ (2 * k + 1)) * r, ?_⟩
      have h2 : (2 : ℝ) ^ (2 * k + 1) = (((2 : ℤ) ^ (2 * k + 1) : ℤ) : ℝ) := by push_cast; rfl
      rw [hr, h2, elimPolyR, eval_intCast_map]
      simp
  obtain ⟨Den, hDen, hDenZ⟩ := exists_common_den _ _ hxrat
  -- `Den · q_n · L_n` is an integer
  have hint : ∀ n, ∃ z : ℤ, (Den : ℝ) * ((q n : ℝ) * L n) = z := by
    intro n
    rw [hL', mul_add, mul_add, mul_sum, mul_sum, mul_sum, mul_sum]
    choose za hza using ha n
    choose zb hzb using hb n
    choose zD hzD using hDenZ
    refine ⟨(∑ i ∈ (oddIdx s).attach, za i * zD i i.2) +
      ∑ β ∈ range (m + 1), Den * (w β * zb β), ?_⟩
    push_cast
    congr 1
    · rw [← sum_attach (oddIdx s)]
      refine sum_congr rfl fun i _ => ?_
      rw [← hza, ← hzD i i.2]; ring
    · refine sum_congr rfl fun β _ => ?_
      rw [← hzb]; ring
  -- `q_n L_n → 0`
  have hqL : Tendsto (fun n => (q n : ℝ) * L n) atTop (𝓝 0) := by
    have : Tendsto (fun n => ∑ β ∈ range (m + 1), (w β : ℝ) * ((q n : ℝ) * form s (a n) (b n β) β))
        atTop (𝓝 (∑ β ∈ range (m + 1), (w β : ℝ) * 0)) :=
      tendsto_finsetSum _ fun β hβ => (hlim β (mem_range.mp hβ)).const_mul _
    simp only [mul_zero, sum_const_zero] at this
    refine this.congr fun n => ?_
    simp only [hL, mul_sum]
    refine sum_congr rfl fun β _ => by ring
  -- hence eventually `L_n = 0`
  have hzero : ∀ᶠ n in atTop, L n = 0 := by
    have hT : Tendsto (fun n => (Den : ℝ) * ((q n : ℝ) * L n)) atTop (𝓝 0) := by
      simpa using hqL.const_mul (Den : ℝ)
    filter_upwards [(hT.eventually (Metric.ball_mem_nhds 0 one_pos))] with n hn
    obtain ⟨z, hz⟩ := hint n
    rw [dist_zero_right, hz] at hn
    have hz0 : z = 0 := by
      obtain ⟨h1, h2⟩ := abs_lt.mp hn
      have h1' : -1 < z := by exact_mod_cast h1
      have h2' : z < 1 := by exact_mod_cast h2
      omega
    rw [hz0, Int.cast_zero] at hz
    have hDq : (Den : ℝ) * q n ≠ 0 := by
      have := hq n; positivity
    have : ((Den : ℝ) * q n) * L n = 0 := by rw [mul_assoc]; exact hz
    exact (mul_eq_zero.mp this).resolve_left hDq
  -- but `L_n / ρ_n → Q(2) ≠ 0`
  have hne : ∀ᶠ n in atTop, L n ≠ 0 := by
    have hT : Tendsto (fun n => L n / ρ n) atTop (𝓝 ((elimPolyR m).eval 2)) := by
      have : Tendsto (fun n => ∑ β ∈ range (m + 1), (w β : ℝ) * (form s (a n) (b n β) β / ρ n))
          atTop (𝓝 (∑ β ∈ range (m + 1), (w β : ℝ) * ((2 : ℝ) ^ (β + 1) - 1))) :=
        tendsto_finsetSum _ fun β hβ => (hratio β (mem_range.mp hβ)).const_mul _
      rw [sum_coeff_mul_pow_sub_one m 2] at this
      refine this.congr fun n => ?_
      simp only [hL, sum_div]
      refine sum_congr rfl fun β _ => by ring
    filter_upwards [hT.eventually (isOpen_ne.mem_nhds (eval_elimPolyR_two_ne_zero m))] with n hn h0
    rw [h0, zero_div] at hn
    exact hn rfl
  obtain ⟨n, h1, h2⟩ := (hzero.and hne).exists
  exact h2 h1

/-- Mathlib's `riemannZeta` at an integer `k ≥ 2` is the real series `zetaR k`. -/
lemma riemannZeta_natCast_eq (k : ℕ) (hk : 1 < k) : riemannZeta k = ((zetaR k : ℝ) : ℂ) := by
  rw [zeta_nat_eq_tsum_of_gt_one hk, zetaR, Complex.ofReal_tsum]
  push_cast
  rfl

end BallRivoalFC

namespace RiemannZetaValues

open BallRivoalFC

/-- **Rivoal / Ball–Rivoal**, formal-conjectures' wording (`RiemannZetaValues.infinite_irrational_at_odd` at
`ea8e3e1`), from Sprang's linear forms `∀ m, SprangForms m` (proved in `Assembly.lean`: `sprangForms`). -/
theorem infinite_irrational_at_odd_of_sprangForms (h : ∀ m, SprangForms m) :
    { n : ℕ | ∃ x, Irrational x ∧ riemannZeta (2 * n + 1) = x }.Infinite := by
  intro hfin
  obtain ⟨M, hM⟩ := hfin.bddAbove
  refine false_of_sprangForms M (h M) fun k hk => ?_
  have hkS : k ∉ { n : ℕ | ∃ x, Irrational x ∧ riemannZeta (2 * n + 1) = x } := by
    intro hk'
    have := hM hk'
    omega
  have hz : riemannZeta (2 * k + 1) = ((zetaR (2 * k + 1) : ℝ) : ℂ) := by
    have := riemannZeta_natCast_eq (2 * k + 1) (by omega)
    push_cast at this
    exact this
  have hnot : ¬ Irrational (zetaR (2 * k + 1)) := fun hirr => hkS ⟨_, hirr, hz⟩
  unfold Irrational at hnot
  push Not at hnot
  obtain ⟨r, hr⟩ := hnot
  exact ⟨r, hr.symm⟩

end RiemannZetaValues
