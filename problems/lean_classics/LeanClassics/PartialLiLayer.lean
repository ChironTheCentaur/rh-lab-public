import LeanClassics.PartialLiSharpLoss

/-!
Partial Li, P3 rung D (problems/partial_li/window/README.md; plan):
the layered loss. The single worst case φ(κ·N/(2γ²)) charged to every zero above T is split by the zero's own
distance from the line, κ_ρ = |2β − 1|, into layers κ₀ ≤ κ₁ ≤ … ≤ κ_J, so that the zeros of each upper layer can be
counted by a zero-density theorem instead of the total count.

* `phi_layer_split`: φ(min(k, κ_J)·x) ≤ φ(κ₀x) + Σ_{j<J} (φ(κ_{j+1}x) − φ(κ_jx))·[κ_j < k] (telescoping).
* `phi_sub_phi_mono`: x ↦ φ(bx) − φ(ax) is monotone on [0, ∞) for 0 ≤ a ≤ b, so each layer weight
  t ↦ φ(bN/(2t²)) − φ(aN/(2t²)) is antitone in the height t > 0 (`layerW_anti`).
* `abel_cells`: summation by parts on cells a₀ ≤ a₁ ≤ … ≤ a_K for an antitone nonnegative weight against any upper
  bounds U_k of the cumulative counts: Σ m·w(h) ≤ w(a_K)·U_K + Σ_{k<K} U_{k+1}·(w(a_k) − w(a_{k+1})).
Only pointwise values of w and U at the cell ends enter, so the generator can certify each layer with rationals.
-/

open Real Set Finset

noncomputable section

namespace LeanClassics.PartialLi

/-- **Layer split.** For κ monotone with 0 ≤ κ₀ and 0 ≤ k, 0 ≤ x:
φ(min(k, κ_J)·x) ≤ φ(κ₀x) + Σ_{j<J} (φ(κ_{j+1}x) − φ(κ_jx))·[κ_j < k]. -/
theorem phi_layer_split (κ : ℕ → ℝ) (hκ0 : 0 ≤ κ 0) (hκ : Monotone κ) {k x : ℝ} (hk : 0 ≤ k) (hx : 0 ≤ x)
    (J : ℕ) :
    phi (min k (κ J) * x) ≤ phi (κ 0 * x) +
      ∑ j ∈ range J, (phi (κ (j + 1) * x) - phi (κ j * x)) * (if κ j < k then 1 else 0) := by
  induction J with
  | zero =>
    simp only [range_zero, sum_empty, add_zero]
    exact phi_mono (mul_nonneg (le_min hk hκ0) hx) (mul_le_mul_of_nonneg_right (min_le_right _ _) hx)
  | succ J ih =>
    rw [sum_range_succ]
    have hκJ : 0 ≤ κ J := le_trans hκ0 (hκ (Nat.zero_le J))
    have hJJ : κ J ≤ κ (J + 1) := hκ (Nat.le_succ J)
    by_cases hlt : κ J < k
    · rw [if_pos hlt, mul_one]
      rw [min_eq_right hlt.le] at ih
      have h1 : phi (min k (κ (J + 1)) * x) ≤ phi (κ (J + 1) * x) :=
        phi_mono (mul_nonneg (le_min hk (le_trans hκJ hJJ)) hx)
          (mul_le_mul_of_nonneg_right (min_le_right _ _) hx)
      linarith
    · rw [if_neg hlt, mul_zero, add_zero]
      have hkJ : k ≤ κ J := not_lt.1 hlt
      rw [min_eq_left hkJ] at ih
      rw [min_eq_left (le_trans hkJ hJJ)]
      exact ih

lemma hasDerivAt_phi_mul (c x : ℝ) :
    HasDerivAt (fun y => phi (c * y)) (c * (Real.exp (c * x) - Real.exp (-(c * x)))) x := by
  have h1 : HasDerivAt (fun y => c * y) c x := by simpa using (hasDerivAt_id x).const_mul c
  have he := (Real.hasDerivAt_exp (c * x)).comp x h1
  have hn := (Real.hasDerivAt_exp (-(c * x))).comp x h1.neg
  have := (he.add hn).sub_const 2
  convert this using 1
  · funext y
    simp only [phi, Pi.add_apply, Function.comp_apply, Pi.neg_apply]
  · ring

/-- c·(e^{cx} − e^{−cx}) is monotone in c ≥ 0 for x ≥ 0. -/
lemma mul_exp_sub_mono {a b x : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hx : 0 ≤ x) :
    a * (Real.exp (a * x) - Real.exp (-(a * x))) ≤ b * (Real.exp (b * x) - Real.exp (-(b * x))) := by
  have hax : a * x ≤ b * x := mul_le_mul_of_nonneg_right hab hx
  have h1 : Real.exp (a * x) ≤ Real.exp (b * x) := Real.exp_le_exp.2 hax
  have h2 : Real.exp (-(b * x)) ≤ Real.exp (-(a * x)) := Real.exp_le_exp.2 (by linarith)
  have h3 : 0 ≤ Real.exp (a * x) - Real.exp (-(a * x)) := by
    have : Real.exp (-(a * x)) ≤ Real.exp (a * x) :=
      Real.exp_le_exp.2 (by nlinarith [mul_nonneg ha hx])
    linarith
  have h4 : Real.exp (a * x) - Real.exp (-(a * x)) ≤ Real.exp (b * x) - Real.exp (-(b * x)) := by linarith
  calc a * (Real.exp (a * x) - Real.exp (-(a * x)))
      ≤ b * (Real.exp (a * x) - Real.exp (-(a * x))) := mul_le_mul_of_nonneg_right hab h3
    _ ≤ b * (Real.exp (b * x) - Real.exp (-(b * x))) := mul_le_mul_of_nonneg_left h4 (le_trans ha hab)

/-- x ↦ φ(bx) − φ(ax) is monotone on [0, ∞) for 0 ≤ a ≤ b. -/
theorem phi_sub_phi_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    MonotoneOn (fun x => phi (b * x) - phi (a * x)) (Ici 0) := by
  have hd : ∀ x, HasDerivAt (fun y => phi (b * y) - phi (a * y))
      (b * (Real.exp (b * x) - Real.exp (-(b * x))) - a * (Real.exp (a * x) - Real.exp (-(a * x)))) x :=
    fun x => (hasDerivAt_phi_mul b x).sub (hasDerivAt_phi_mul a x)
  refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
  · exact fun x _ => (hd x).continuousAt.continuousWithinAt
  · exact fun x _ => (hd x).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    rw [(hd x).deriv]
    linarith [mul_exp_sub_mono ha hab (le_of_lt hx)]

/-- The layer weight w(t) = φ(b·N/(2t²)) − φ(a·N/(2t²)). -/
def layerW (a b N t : ℝ) : ℝ := phi (b * (N / (2 * t ^ 2))) - phi (a * (N / (2 * t ^ 2)))

lemma layerW_nonneg {a b N t : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hN : 0 ≤ N) : 0 ≤ layerW a b N t := by
  unfold layerW
  have hx : 0 ≤ N / (2 * t ^ 2) := div_nonneg hN (by positivity)
  have := phi_mono (mul_nonneg ha hx) (mul_le_mul_of_nonneg_right hab hx)
  linarith

/-- The layer weight is antitone in the height t > 0. -/
theorem layerW_anti {a b N : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hN : 0 ≤ N) {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) :
    layerW a b N t ≤ layerW a b N s := by
  unfold layerW
  have ht : 0 < t := lt_of_lt_of_le hs hst
  have hxt : 0 ≤ N / (2 * t ^ 2) := div_nonneg hN (by positivity)
  have hxs : N / (2 * t ^ 2) ≤ N / (2 * s ^ 2) :=
    div_le_div_of_nonneg_left hN (by positivity) (by nlinarith)
  exact phi_sub_phi_mono ha hab (mem_Ici.2 hxt) (mem_Ici.2 (le_trans hxt hxs)) hxs

/-- Abel summation identity on K cells: Σ_{k<K} w_k (C_{k+1} − C_k) = w_K C_K − w_0 C_0 + Σ_{k<K} C_{k+1}(w_k − w_{k+1}). -/
lemma abel_range (w C : ℕ → ℝ) (K : ℕ) :
    ∑ k ∈ range K, w k * (C (k + 1) - C k) =
      w K * C K - w 0 * C 0 + ∑ k ∈ range K, C (k + 1) * (w k - w (k + 1)) := by
  induction K with
  | zero => simp
  | succ K ih => rw [sum_range_succ, sum_range_succ, ih]; ring

/-- **Abel on cells.** Indices `s` (finite), multiplicities m ≥ 0 and heights h with a₀ < h ≤ a_K; a weight w,
nonnegative and antitone from a₀ on; and upper bounds U_k for the cumulative counts C_k = Σ_{h ≤ a_k} m. Then
Σ m·w(h) ≤ w(a_K)·U_K + Σ_{k<K} U_{k+1}·(w(a_k) − w(a_{k+1})). -/
theorem abel_cells {ι : Type*} (s : Finset ι) (m h : ι → ℝ) (hm : ∀ i ∈ s, 0 ≤ m i) (a : ℕ → ℝ)
    (ha : Monotone a) (K : ℕ) (hK : 1 ≤ K) (hs : ∀ i ∈ s, a 0 < h i ∧ h i ≤ a K) (w : ℝ → ℝ)
    (hw0 : ∀ t, a 0 ≤ t → 0 ≤ w t) (hw : ∀ x y, a 0 ≤ x → x ≤ y → w y ≤ w x) (U : ℕ → ℝ)
    (hU : ∀ k, 1 ≤ k → k ≤ K → ∑ i ∈ s.filter (fun i => h i ≤ a k), m i ≤ U k) :
    ∑ i ∈ s, m i * w (h i) ≤ w (a K) * U K + ∑ k ∈ range K, U (k + 1) * (w (a k) - w (a (k + 1))) := by
  classical
  set C : ℕ → ℝ := fun k => ∑ i ∈ s.filter (fun i => h i ≤ a k), m i with hC
  have hC0 : C 0 = 0 := by
    simp only [hC]
    rw [Finset.sum_eq_zero]
    intro i hi
    rw [mem_filter] at hi
    exact absurd hi.2 (not_le.2 (hs i hi.1).1)
  -- step 1: cell by cell, Σ_{h ≤ a_k} m w(h) ≤ Σ_{j<k} w(a_j)(C_{j+1} − C_j)
  have step : ∀ k, k ≤ K → ∑ i ∈ s.filter (fun i => h i ≤ a k), m i * w (h i) ≤
      ∑ j ∈ range k, w (a j) * (C (j + 1) - C j) := by
    intro k
    induction k with
    | zero =>
      intro _
      simp only [range_zero, sum_empty]
      rw [Finset.sum_eq_zero]
      intro i hi
      rw [mem_filter] at hi
      exact absurd hi.2 (not_le.2 (hs i hi.1).1)
    | succ k ih =>
      intro hk
      have ih := ih (Nat.le_of_succ_le hk)
      have hak : a k ≤ a (k + 1) := ha (Nat.le_succ k)
      -- split the filter at a_k
      have hsplit : s.filter (fun i => h i ≤ a (k + 1)) =
          s.filter (fun i => h i ≤ a k) ∪ s.filter (fun i => a k < h i ∧ h i ≤ a (k + 1)) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_union]
        constructor
        · rintro ⟨hi, h1⟩
          by_cases h2 : h i ≤ a k
          · exact Or.inl ⟨hi, h2⟩
          · exact Or.inr ⟨hi, not_le.1 h2, h1⟩
        · rintro (⟨hi, h2⟩ | ⟨hi, _, h1⟩)
          · exact ⟨hi, le_trans h2 hak⟩
          · exact ⟨hi, h1⟩
      have hdisj : Disjoint (s.filter (fun i => h i ≤ a k)) (s.filter (fun i => a k < h i ∧ h i ≤ a (k + 1))) := by
        rw [Finset.disjoint_filter]
        intro i _ h1 h2
        exact absurd h1 (not_le.2 h2.1)
      have hcell : ∑ i ∈ s.filter (fun i => a k < h i ∧ h i ≤ a (k + 1)), m i * w (h i) ≤
          w (a k) * ∑ i ∈ s.filter (fun i => a k < h i ∧ h i ≤ a (k + 1)), m i := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun i hi => ?_
        rw [mem_filter] at hi
        have ha0k : a 0 ≤ a k := ha (Nat.zero_le k)
        rw [mul_comm (w (a k))]
        exact mul_le_mul_of_nonneg_left (hw _ _ ha0k hi.2.1.le) (hm i hi.1)
      have hCdiff : C (k + 1) - C k = ∑ i ∈ s.filter (fun i => a k < h i ∧ h i ≤ a (k + 1)), m i := by
        simp only [hC]
        rw [hsplit, Finset.sum_union hdisj]
        ring
      rw [hsplit, Finset.sum_union hdisj, sum_range_succ, hCdiff]
      linarith
  have hfilt : s.filter (fun i => h i ≤ a K) = s := by
    rw [Finset.filter_eq_self]
    exact fun i hi => (hs i hi).2
  have h1 := step K le_rfl
  rw [hfilt] at h1
  rw [abel_range (fun k => w (a k)) C K, hC0, mul_zero, sub_zero] at h1
  -- step 2: replace C_k by U_k (coefficients nonnegative)
  have hwK : 0 ≤ w (a K) := hw0 _ (ha (Nat.zero_le K))
  have hCK : C K ≤ U K := hU K hK le_rfl
  have hsum : ∑ k ∈ range K, C (k + 1) * (w (a k) - w (a (k + 1))) ≤
      ∑ k ∈ range K, U (k + 1) * (w (a k) - w (a (k + 1))) := by
    refine Finset.sum_le_sum fun k hk => ?_
    rw [Finset.mem_range] at hk
    have hd : 0 ≤ w (a k) - w (a (k + 1)) :=
      sub_nonneg.2 (hw _ _ (ha (Nat.zero_le k)) (ha (Nat.le_succ k)))
    exact mul_le_mul_of_nonneg_right (hU (k + 1) (Nat.succ_le_succ (Nat.zero_le k)) hk) hd
  have := mul_le_mul_of_nonneg_left hCK hwK
  linarith

end LeanClassics.PartialLi
