import Mathlib

/-!
# Rung R2: partial fractions with `lcm` denominators (Sprang Lemma 1.1 = Zudilin 2018 Lemma 1)

Sprang, arXiv:1802.09410v1, §1; Zudilin, arXiv:1801.09895, Lemma 1.

A *partial-fraction expansion of level `a` over the poles `{0, …, n}`* is a coefficient table `c : ℕ → ℕ → ℚ`
(order `i`, pole `k`) read as the real function
`pfEval n a c t = ∑_{i=1}^{a} ∑_{k=0}^{n} c i k / (t + k)^i`, at points `t` with `t + k ≠ 0` (`Good n t`).
It is *integral* (`PFIntegral n a c`) when `d_n^{a−i} · c i k ∈ ℤ` for every `1 ≤ i ≤ a`, `k ≤ n`, where
`d_n = lcm(1, …, n)`. `IsPF n a F` says `F` has an integral expansion of level `a`.

Main results:

* `isPF_mul`: integral expansions of levels `a` and `b` multiply to one of level `a + b`
  (the closure Sprang uses in the proof of Lemma 1.3).
* `pfEval_coeff_unique`: the expansion is unique (two tables that agree as functions agree on the box).
* `PFIntegral_of_isPF`: so *every* expansion of a function with an integral expansion is integral.
* `zudilin_lemma1`: for poles `k_j ≤ n` and multiplicities `s_j ≥ 1`, every expansion of
  `∏_j (t + k_j)^{−s_j}` (over the box `{1..s} × {0..n}`, `s = ∑ s_j`) has `d_n^{s−i} b_{i,k} ∈ ℤ`.
  Pairwise distinctness of the `k_j` is not needed.

The proof avoids derivatives: dividing an integral expansion by `t + l` raises the level by one, by the identity
`1/((t+k)^{i+1}(t+l)) = (1/δ)(1/(t+k)^{i+1} − 1/((t+k)^i (t+l)))`, `δ = l − k`, and `δ ∣ d_n`.
-/

namespace BallRivoalFC

open Finset Filter Topology

/-- `d_n = lcm(1, …, n)`. -/
def dn (n : ℕ) : ℕ := (Icc 1 n).lcm id

lemma dvd_dn {m n : ℕ} (h1 : 1 ≤ m) (h2 : m ≤ n) : m ∣ dn n :=
  Finset.dvd_lcm (s := Icc 1 n) (f := id) (mem_Icc.mpr ⟨h1, h2⟩)

/-- A rational number is an integer. -/
def IsZ (q : ℚ) : Prop := ∃ z : ℤ, q = z

namespace IsZ

lemma intCast (z : ℤ) : IsZ z := ⟨z, rfl⟩

lemma zero : IsZ 0 := ⟨0, by simp⟩

lemma one : IsZ 1 := ⟨1, by simp⟩

lemma add {p q : ℚ} (hp : IsZ p) (hq : IsZ q) : IsZ (p + q) := by
  obtain ⟨a, rfl⟩ := hp
  obtain ⟨b, rfl⟩ := hq
  exact ⟨a + b, by push_cast; ring⟩

lemma mul {p q : ℚ} (hp : IsZ p) (hq : IsZ q) : IsZ (p * q) := by
  obtain ⟨a, rfl⟩ := hp
  obtain ⟨b, rfl⟩ := hq
  exact ⟨a * b, by push_cast; ring⟩

lemma neg {p : ℚ} (hp : IsZ p) : IsZ (-p) := by
  obtain ⟨a, rfl⟩ := hp
  exact ⟨-a, by push_cast; ring⟩

end IsZ

lemma isZ_dn_div_nat {m n : ℕ} (h1 : 1 ≤ m) (h2 : m ≤ n) : IsZ ((dn n : ℚ) / m) := by
  obtain ⟨q, hq⟩ := dvd_dn h1 h2
  refine ⟨q, ?_⟩
  have hm : (m : ℚ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  rw [hq]
  push_cast
  exact mul_div_cancel_left₀ _ hm

/-- `d_n / (l − k)` is an integer for distinct `k, l ≤ n`. -/
lemma isZ_dn_div {n k l : ℕ} (hk : k ≤ n) (hl : l ≤ n) (hkl : k ≠ l) :
    IsZ ((dn n : ℚ) / ((l : ℚ) - k)) := by
  rcases lt_or_gt_of_ne hkl with h | h
  · rw [← Nat.cast_sub h.le]
    exact isZ_dn_div_nat (by omega) (by omega)
  · rw [show (l : ℚ) - k = -((k - l : ℕ) : ℚ) by rw [Nat.cast_sub h.le]; ring, div_neg]
    exact (isZ_dn_div_nat (by omega) (by omega)).neg

/-! ## Expansions -/

/-- `t` is not a pole: `t + k ≠ 0` for every `k ≤ n`. -/
def Good (n : ℕ) (t : ℝ) : Prop := ∀ k ∈ range (n + 1), t + k ≠ 0

/-- `∑_{i=1}^{a} ∑_{k=0}^{n} c i k / (t + k)^i`. -/
noncomputable def pfEval (n a : ℕ) (c : ℕ → ℕ → ℚ) (t : ℝ) : ℝ :=
  ∑ i ∈ Icc 1 a, ∑ k ∈ range (n + 1), (c i k : ℝ) / (t + k) ^ i

/-- `d_n^{a−i} · c i k ∈ ℤ` on the box `1 ≤ i ≤ a`, `k ≤ n`. -/
def PFIntegral (n a : ℕ) (c : ℕ → ℕ → ℚ) : Prop :=
  ∀ i ∈ Icc 1 a, ∀ k ∈ range (n + 1), IsZ ((dn n : ℚ) ^ (a - i) * c i k)

/-- `F` has an integral expansion of level `a` over the poles `{0..n}`. -/
def IsPF (n a : ℕ) (F : ℝ → ℝ) : Prop :=
  ∃ c, PFIntegral n a c ∧ ∀ t, Good n t → pfEval n a c t = F t

lemma isPF_congr {n a : ℕ} {F G : ℝ → ℝ} (hF : IsPF n a F) (h : ∀ t, Good n t → F t = G t) :
    IsPF n a G := by
  obtain ⟨c, hc, he⟩ := hF
  exact ⟨c, hc, fun t ht => (he t ht).trans (h t ht)⟩

lemma isPF_zero (n a : ℕ) : IsPF n a (fun _ => 0) :=
  ⟨fun _ _ => 0, fun i _ k _ => by simpa using IsZ.zero, fun t _ => by simp [pfEval]⟩

lemma isPF_add {n a : ℕ} {F G : ℝ → ℝ} (hF : IsPF n a F) (hG : IsPF n a G) :
    IsPF n a (fun t => F t + G t) := by
  obtain ⟨c, hc, hce⟩ := hF
  obtain ⟨e, he, hee⟩ := hG
  refine ⟨fun i k => c i k + e i k, fun i hi k hk => ?_, fun t ht => ?_⟩
  · rw [mul_add]; exact (hc i hi k hk).add (he i hi k hk)
  · show _ = F t + G t
    rw [← hce t ht, ← hee t ht]
    simp only [pfEval, Rat.cast_add, add_div, sum_add_distrib]

lemma isPF_sum {ι : Type*} (s : Finset ι) {n a : ℕ} {F : ι → ℝ → ℝ}
    (h : ∀ x ∈ s, IsPF n a (F x)) : IsPF n a (fun t => ∑ x ∈ s, F x t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isPF_zero n a
  | insert x s hx ih =>
    have h1 := h x (mem_insert_self x s)
    have h2 := ih (fun y hy => h y (mem_insert_of_mem hy))
    refine isPF_congr (isPF_add h1 h2) (fun t _ => ?_)
    rw [sum_insert hx]

/-- A single term `γ / (t + k)^i`. -/
lemma isPF_mono {n a i k : ℕ} (hi1 : 1 ≤ i) (hia : i ≤ a) (hk : k ≤ n) {γ : ℚ}
    (hγ : IsZ ((dn n : ℚ) ^ (a - i) * γ)) : IsPF n a (fun t => (γ : ℝ) / (t + k) ^ i) := by
  refine ⟨fun i' k' => if i' = i then (if k' = k then γ else 0) else 0, fun i' _ k' _ => ?_,
    fun t _ => ?_⟩
  · by_cases h1 : i' = i
    · by_cases h2 : k' = k
      · subst h1; subst h2; simpa using hγ
      · simpa [h1, h2] using IsZ.zero
    · simpa [h1] using IsZ.zero
  · have hi : i ∈ Icc 1 a := mem_Icc.mpr ⟨hi1, hia⟩
    have hk' : k ∈ range (n + 1) := mem_range.mpr (by omega)
    simp only [pfEval, apply_ite (fun q : ℚ => (q : ℝ)), Rat.cast_zero, ite_div, zero_div]
    simp only [sum_ite_irrel, sum_const_zero]
    rw [sum_ite_eq', sum_ite_eq']
    simp [hi, hk']

/-- Multiplying by `γ` with `d_n^r γ ∈ ℤ` costs `r` levels. -/
lemma isPF_scale {n m r : ℕ} {F : ℝ → ℝ} (hF : IsPF n m F) {γ : ℚ}
    (hγ : IsZ ((dn n : ℚ) ^ r * γ)) : IsPF n (m + r) (fun t => (γ : ℝ) * F t) := by
  obtain ⟨c, hc, he⟩ := hF
  refine ⟨fun i k => if i ≤ m then γ * c i k else 0, fun i hi k hk => ?_, fun t ht => ?_⟩
  · by_cases h : i ≤ m
    · simp only [h, ite_true]
      have hi' : i ∈ Icc 1 m := mem_Icc.mpr ⟨(mem_Icc.mp hi).1, h⟩
      rw [show m + r - i = r + (m - i) by omega, pow_add]
      have := hγ.mul (hc i hi' k hk)
      convert this using 1
      ring
    · simpa [h] using IsZ.zero
  · show _ = (γ : ℝ) * F t
    rw [← he t ht]
    unfold pfEval
    rw [mul_sum, show Icc 1 m = (Icc 1 (m + r)).filter (· ≤ m) by ext; simp; omega, sum_filter]
    refine sum_congr rfl fun i _ => ?_
    by_cases h : i ≤ m
    · simp only [h, ite_true, mul_sum]
      refine sum_congr rfl fun k _ => ?_
      push_cast
      ring
    · simp [h]

/-- Dividing a monomial `γ/(t+k)^i` (level `a`) by `t + l` gives level `a + 1`. -/
lemma isPF_mono_div {n a k l : ℕ} (hk : k ≤ n) (hl : l ≤ n) :
    ∀ (i : ℕ) (γ : ℚ), i ≤ a → IsZ ((dn n : ℚ) ^ (a - i) * γ) →
      IsPF n (a + 1) (fun t => (γ : ℝ) / (t + k) ^ i / (t + l)) := by
  by_cases hkl : k = l
  · subst hkl
    intro i γ hi hγ
    have h := isPF_mono (n := n) (a := a + 1) (i := i + 1) (k := k) (by omega) (by omega) hk
      (γ := γ) (by rw [show a + 1 - (i + 1) = a - i by omega]; exact hγ)
    refine isPF_congr h (fun t _ => ?_)
    rw [pow_succ, div_div]
  · intro i
    induction i with
    | zero =>
      intro γ _ hγ
      have h := isPF_mono (n := n) (a := a + 1) (i := 1) (k := l) le_rfl (by omega) hl
        (γ := γ) (by simpa using hγ)
      refine isPF_congr h (fun t _ => ?_)
      simp
    | succ i ih =>
      intro γ hi hγ
      set δ : ℚ := (l : ℚ) - k with hδ
      have hδ0 : δ ≠ 0 := by
        rw [hδ, sub_ne_zero]; exact_mod_cast (Ne.symm hkl)
      have hD : IsZ ((dn n : ℚ) / δ) := isZ_dn_div hk hl hkl
      have hc : IsZ ((dn n : ℚ) ^ (a - i) * (γ / δ)) := by
        rw [show a - i = (a - (i + 1)) + 1 by omega, pow_succ]
        convert hγ.mul hD using 1
        ring
      -- first term `(γ/δ) / (t+k)^{i+1}`
      have h1 := isPF_mono (n := n) (a := a + 1) (i := i + 1) (k := k) (by omega) (by omega) hk
        (γ := γ / δ) (by rw [show a + 1 - (i + 1) = a - i by omega]; exact hc)
      -- second term `(−γ/δ) / (t+k)^i / (t+l)`
      have h2 := ih (-(γ / δ)) (by omega) (by rw [mul_neg]; exact hc.neg)
      refine isPF_congr (isPF_add h1 h2) (fun t ht => ?_)
      have hx : t + k ≠ 0 := ht k (mem_range.mpr (by omega))
      have hy : t + l ≠ 0 := ht l (mem_range.mpr (by omega))
      have hδR : ((l : ℝ) - k) ≠ 0 := by
        have : ((δ : ℚ) : ℝ) ≠ 0 := by exact_mod_cast hδ0
        simpa [hδ] using this
      simp only [hδ]
      push_cast
      field_simp
      ring

/-- Dividing an integral expansion of level `a` by `t + l` (`l ≤ n`) gives level `a + 1`. -/
lemma isPF_div {n a l : ℕ} {F : ℝ → ℝ} (hF : IsPF n a F) (hl : l ≤ n) :
    IsPF n (a + 1) (fun t => F t / (t + l)) := by
  obtain ⟨c, hc, he⟩ := hF
  have h : IsPF n (a + 1) (fun t => ∑ i ∈ Icc 1 a, ∑ k ∈ range (n + 1),
      (c i k : ℝ) / (t + k) ^ i / (t + l)) :=
    isPF_sum _ fun i hi => isPF_sum _ fun k hk =>
      isPF_mono_div (mem_range_succ_iff.mp hk) hl i (c i k) (mem_Icc.mp hi).2 (hc i hi k hk)
  refine isPF_congr h (fun t ht => ?_)
  rw [← he t ht, pfEval, sum_div]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_div]

lemma isPF_div_pow {n a l : ℕ} {F : ℝ → ℝ} (hF : IsPF n a F) (hl : l ≤ n) (j : ℕ) :
    IsPF n (a + j) (fun t => F t / (t + l) ^ j) := by
  induction j with
  | zero => simpa using hF
  | succ j ih =>
    refine isPF_congr (isPF_div ih hl) (fun t _ => ?_)
    rw [pow_succ, div_div]

/-- **Product closure.** Integral expansions of levels `a` and `b` multiply to one of level `a + b`. -/
theorem isPF_mul {n a b : ℕ} {F G : ℝ → ℝ} (hF : IsPF n a F) (hG : IsPF n b G) :
    IsPF n (a + b) (fun t => F t * G t) := by
  obtain ⟨e, he, hee⟩ := hG
  have h : IsPF n (a + b) (fun t => ∑ j ∈ Icc 1 b, ∑ l ∈ range (n + 1),
      (e j l : ℝ) * (F t / (t + l) ^ j)) := by
    refine isPF_sum _ fun j hj => isPF_sum _ fun l hl => ?_
    have hjb := (mem_Icc.mp hj).2
    have h1 := isPF_scale (isPF_div_pow hF (mem_range_succ_iff.mp hl) j) (r := b - j)
      (he j hj l hl)
    rwa [show a + j + (b - j) = a + b by omega] at h1
  refine isPF_congr h (fun t ht => ?_)
  rw [← hee t ht, pfEval, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun l _ => ?_
  ring

/-! ## Uniqueness -/

lemma pfEval_sub (n a : ℕ) (c e : ℕ → ℕ → ℚ) (t : ℝ) :
    pfEval n a (fun i k => c i k - e i k) t = pfEval n a c t - pfEval n a e t := by
  simp only [pfEval, Rat.cast_sub, sub_div, sum_sub_distrib]

/-- Every point near a pole `−k₀`, other than `−k₀`, is good. -/
lemma eventually_good (n k0 : ℕ) : ∀ᶠ t in 𝓝[≠] (-(k0 : ℝ)), Good n t := by
  filter_upwards [mem_nhdsWithin_of_mem_nhds
    (Metric.ball_mem_nhds (-(k0 : ℝ)) (by norm_num : (0 : ℝ) < 1 / 2)), self_mem_nhdsWithin]
    with t ht hne
  intro k _ hk0
  have htk : t = -(k : ℝ) := by linarith
  rw [Metric.mem_ball, Real.dist_eq, htk] at ht
  have hne' : t ≠ -(k0 : ℝ) := hne
  rw [htk] at hne'
  rcases lt_trichotomy k k0 with h | h | h
  · have : (k : ℝ) + 1 ≤ k0 := by exact_mod_cast h
    rw [abs_lt] at ht; linarith [ht.1, ht.2]
  · exact hne' (by rw [h])
  · have : (k0 : ℝ) + 1 ≤ k := by exact_mod_cast h
    rw [abs_lt] at ht; linarith [ht.1, ht.2]

/-- The top-order coefficient at each pole of an expansion that vanishes identically is zero. -/
lemma top_coeff_eq_zero {n a : ℕ} {c : ℕ → ℕ → ℚ}
    (h : ∀ t, Good n t → pfEval n (a + 1) c t = 0) {k0 : ℕ} (hk0 : k0 ≤ n) :
    c (a + 1) k0 = 0 := by
  set x0 : ℝ := -(k0 : ℝ) with hx0
  let G : ℝ → ℝ := fun t => ∑ i ∈ Icc 1 (a + 1), ∑ k ∈ range (n + 1),
    (if k = k0 then (c i k : ℝ) * (t + k0) ^ (a + 1 - i) else (c i k : ℝ) * (t + k0) ^ (a + 1) / (t + k) ^ i)
  -- `G = (t + k₀)^{a+1} · pfEval` at good points, so `G = 0` there
  have hG : ∀ t, Good n t → G t = 0 := by
    intro t ht
    have hx : t + k0 ≠ 0 := ht k0 (mem_range.mpr (by omega))
    have : G t = (t + k0) ^ (a + 1) * pfEval n (a + 1) c t := by
      simp only [G, pfEval, mul_sum]
      refine sum_congr rfl fun i hi => sum_congr rfl fun k _ => ?_
      by_cases hk : k = k0
      · subst hk
        simp only [ite_true]
        have hia := (mem_Icc.mp hi).2
        rw [show (t + k) ^ (a + 1) = (t + k) ^ (a + 1 - i) * (t + k) ^ i by
          rw [← pow_add, Nat.sub_add_cancel hia]]
        field_simp
      · simp only [hk, ite_false]
        ring
    rw [this, h t ht, mul_zero]
  -- `G` is continuous at `x₀`
  have hcont : ContinuousAt G x0 := by
    simp only [G]
    refine tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun k hk => ?_
    by_cases hkk : k = k0
    · simp only [hkk, ite_true]
      exact (by fun_prop : Continuous fun t : ℝ => (c i k0 : ℝ) * (t + k0) ^ (a + 1 - i)).continuousAt
    · simp only [hkk, ite_false]
      have hne : x0 + k ≠ 0 := by
        rw [hx0]
        intro h0
        have : (k : ℝ) = k0 := by linarith
        exact hkk (by exact_mod_cast this)
      refine ContinuousAt.div (by fun_prop) (by fun_prop) (pow_ne_zero _ hne)
  -- so `G x₀ = 0`
  have hzero : G x0 = 0 := by
    have hT : Tendsto G (𝓝[≠] x0) (𝓝 (G x0)) := hcont.tendsto.mono_left nhdsWithin_le_nhds
    have hE : (fun _ => (0 : ℝ)) =ᶠ[𝓝[≠] x0] G := by
      filter_upwards [eventually_good n k0] with t ht
      exact (hG t ht).symm
    exact tendsto_nhds_unique hT (tendsto_const_nhds.congr' hE)
  -- and `G x₀ = c (a+1) k₀`
  have hval : G x0 = c (a + 1) k0 := by
    simp only [G, hx0, neg_add_cancel]
    rw [sum_eq_single (a + 1)]
    · rw [sum_eq_single k0]
      · simp
      · intro k _ hk
        simp [hk]
      · intro h'; exact absurd (mem_range.mpr (by omega)) h'
    · intro i hi hia
      refine sum_eq_zero fun k _ => ?_
      by_cases hk : k = k0
      · have : a + 1 - i ≠ 0 := by have := (mem_Icc.mp hi).2; omega
        simp [hk, zero_pow this]
      · simp [hk]
    · intro h'; exact absurd (mem_Icc.mpr ⟨by omega, le_rfl⟩) h'
  have : (c (a + 1) k0 : ℝ) = 0 := by rw [← hval, hzero]
  exact_mod_cast this

/-- An expansion that vanishes at every good point has all coefficients zero on its box. -/
theorem pfEval_coeff_eq_zero {n : ℕ} :
    ∀ (a : ℕ) (c : ℕ → ℕ → ℚ), (∀ t, Good n t → pfEval n a c t = 0) →
      ∀ i ∈ Icc 1 a, ∀ k ∈ range (n + 1), c i k = 0 := by
  intro a
  induction a with
  | zero => intro c _ i hi; simp at hi
  | succ a ih =>
    intro c h i hi k hk
    have htop : ∀ k ∈ range (n + 1), c (a + 1) k = 0 :=
      fun k hk => top_coeff_eq_zero h (mem_range_succ_iff.mp hk)
    by_cases hia : i = a + 1
    · subst hia; exact htop k hk
    · have hlow : ∀ t, Good n t → pfEval n a c t = 0 := by
        intro t ht
        have := h t ht
        rw [pfEval, sum_Icc_succ_top (by omega)] at this
        have h0 : ∑ k ∈ range (n + 1), (c (a + 1) k : ℝ) / (t + k) ^ (a + 1) = 0 :=
          sum_eq_zero (fun k hk => by rw [htop k hk]; simp)
        rw [h0, add_zero] at this
        rw [pfEval]
        exact this
      exact ih c hlow i (mem_Icc.mpr ⟨(mem_Icc.mp hi).1, by have := (mem_Icc.mp hi).2; omega⟩) k hk

/-- **Uniqueness.** Two expansions that agree at every good point agree on the box. -/
theorem pfEval_coeff_unique {n a : ℕ} {c e : ℕ → ℕ → ℚ}
    (h : ∀ t, Good n t → pfEval n a c t = pfEval n a e t) :
    ∀ i ∈ Icc 1 a, ∀ k ∈ range (n + 1), c i k = e i k := by
  intro i hi k hk
  have := pfEval_coeff_eq_zero a (fun i k => c i k - e i k)
    (fun t ht => by rw [pfEval_sub, h t ht, sub_self]) i hi k hk
  linarith

/-- If `F` has an integral expansion of level `a`, then **every** expansion of `F` of level `a` is integral. -/
theorem PFIntegral_of_isPF {n a : ℕ} {F : ℝ → ℝ} (hF : IsPF n a F) {c : ℕ → ℕ → ℚ}
    (hc : ∀ t, Good n t → pfEval n a c t = F t) : PFIntegral n a c := by
  obtain ⟨e, he, hee⟩ := hF
  have hu := pfEval_coeff_unique (n := n) (a := a) (c := c) (e := e)
    (fun t ht => by rw [hc t ht, hee t ht])
  intro i hi k hk
  rw [hu i hi k hk]
  exact he i hi k hk

/-! ## Zudilin's Lemma 1 (Sprang Lemma 1.1) -/

/-- `1 / (t + k)^s` for `k ≤ n`, `s ≥ 1`, has an integral expansion of level `s`. -/
lemma isPF_inv_pow {n k s : ℕ} (hk : k ≤ n) (hs : 1 ≤ s) :
    IsPF n s (fun t => 1 / (t + k) ^ s) := by
  have h := isPF_mono (n := n) (a := s) (i := s) (k := k) hs le_rfl hk (γ := 1) (by simpa using IsZ.one)
  simpa using h

lemma isPF_prod_inv_pow {n : ℕ} : ∀ (r : ℕ) (k s : Fin (r + 1) → ℕ), (∀ j, k j ≤ n) → (∀ j, 1 ≤ s j) →
    IsPF n (∑ j, s j) (fun t => ∏ j, 1 / (t + k j) ^ (s j)) := by
  intro r
  induction r with
  | zero =>
    intro k s hk hs
    simpa using isPF_inv_pow (hk 0) (hs 0)
  | succ r ih =>
    intro k s hk hs
    have h := isPF_mul (isPF_inv_pow (hk 0) (hs 0))
      (ih (fun j => k j.succ) (fun j => s j.succ) (fun j => hk _) (fun j => hs _))
    rw [Fin.sum_univ_succ]
    exact isPF_congr h (fun t _ => (Fin.prod_univ_succ (fun j => 1 / (t + k j) ^ s j)).symm)

/-- **Zudilin 2018, Lemma 1 = Sprang Lemma 1.1.** Let `k_0, …, k_r ≤ n` and `s_j ≥ 1`, `s = ∑ s_j`. Then every
partial-fraction expansion `∏_j (t + k_j)^{−s_j} = ∑_{i=1}^{s} ∑_{k=0}^{n} b_{i,k} (t + k)^{−i}` has
`d_n^{s−i} b_{i,k} ∈ ℤ`. (The expansion is unique, `pfEval_coeff_unique`; the `k_j` need not be distinct.) -/
theorem zudilin_lemma1 {n r : ℕ} (k s : Fin (r + 1) → ℕ) (hk : ∀ j, k j ≤ n) (hs : ∀ j, 1 ≤ s j)
    (b : ℕ → ℕ → ℚ) (hb : ∀ t, Good n t → pfEval n (∑ j, s j) b t = ∏ j, 1 / (t + k j) ^ (s j)) :
    ∀ i ∈ Icc 1 (∑ j, s j), ∀ k' ∈ range (n + 1), IsZ ((dn n : ℚ) ^ ((∑ j, s j) - i) * b i k') :=
  PFIntegral_of_isPF (isPF_prod_inv_pow r k s hk hs) hb


/-! ## Worked example (non-vacuity, and the exponent is sharp) -/


/-- `1/(t^2 (t+2)) = (1/2)/t^2 − (1/4)/t + (1/4)/(t+2)`, poles `{0,1,2}`, level 3. -/
def exB : ℕ → ℕ → ℚ := fun i k =>
  if i = 2 ∧ k = 0 then 1/2 else if i = 1 ∧ k = 0 then -1/4 else if i = 1 ∧ k = 2 then 1/4 else 0

/-- `d_2 = 2`. -/
lemma dn_two : dn 2 = 2 := by decide

lemma exB_expansion : ∀ t, Good 2 t →
    pfEval 2 (∑ j : Fin 2, (![2, 1] : Fin 2 → ℕ) j) exB t =
      ∏ j : Fin 2, 1 / (t + ((![0, 2] : Fin 2 → ℕ) j : ℝ)) ^ ((![2, 1] : Fin 2 → ℕ) j) := by
  intro t ht
  have h0 : t + 0 ≠ 0 := by simpa using ht 0 (by simp)
  have h2 : t + 2 ≠ 0 := by simpa using ht 2 (by simp)
  have h0' : t ≠ 0 := by simpa using h0
  simp [pfEval, exB, Fin.sum_univ_two, Fin.prod_univ_two, Finset.sum_range_succ,
    show Icc 1 3 = {1, 2, 3} by decide]
  field_simp
  ring

/-- The exponent `s − i` cannot be lowered: at `n = 2`, `s = 3`, `i = 1`, `d_2^{s−i−1} b_{1,0} = −1/2`. -/
theorem exB_wrong_exponent : ¬ IsZ ((dn 2 : ℚ) ^ (3 - 1 - 1) * exB 1 0) := by
  rintro ⟨z, hz⟩
  rw [dn_two] at hz
  norm_num [exB] at hz
  have : (2 : ℚ) * z = -1 := by linarith
  have : (2 : ℤ) * z = -1 := by exact_mod_cast this
  omega

/-- `zudilin_lemma1` applied to the example: `d_2^{3−1} b_{1,0} = −1 ∈ ℤ`. -/
theorem exB_lemma1 : IsZ ((dn 2 : ℚ) ^ (3 - 1) * exB 1 0) :=
  zudilin_lemma1 (n := 2) (r := 1) ![0, 2] ![2, 1] (by decide) (by decide) exB exB_expansion
    1 (by decide) 0 (by simp)

end BallRivoalFC
