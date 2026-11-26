import ConnesCvS.Spectral

/-!
# Lean rung XL-2: a Lehmann–Maehly lower bound and an AM-GM Schur count, for any real symmetric matrix

Nothing here depends on Connes's
matrix. The x = 3 route uses `lehmann` with `B = O_N − ν` (ν = 4/5, m = 4 Ritz vectors on 80 entries) and
`schur_count` to certify its count hypothesis (C1) for every `N` from one `J1 × J1` block.

| Lean name | statement |
|---|---|
| `coords` | eigen-coordinates `y = Pᵀx`: `x⬝Bx = Σ β_k y_k²`, `Bx⬝Bx = Σ β_k² y_k²`, `x⬝x = Σ y_k²` |
| **`lehmann`** | (C1) `B + Σ_{i<m} w_i w_iᵀ ≻ 0` and (C2) `τ xᵀBx + ‖Bx‖² < 0` for `x = Σ a_i V_i`, every `a ≠ 0` (τ > 0) give `B + τ ≻ 0` |
| `lehmann_eig` | the same hypotheses give `−τ < β_k` for every eigenvalue |
| **`schur_count`** | for a split into a low set `L` and its complement: `B ≥ s` on high vectors (s > 0), `‖(By)_high‖² ≤ yᵀMy` on low `y`, `w_i` low, and `B − M/s + Σ w_i w_iᵀ ≻ 0` on low vectors give (C1) `B + Σ w_i w_iᵀ ≻ 0` everywhere |

Proof of `lehmann` (the dimension count of the plan): with eigenvalues β_k, let `S1 = {β_k ≤ 0}`, `S = {−τ < β_k ≤ 0}`.
(C1) makes `d ↦ (w_i ⬝ x(d))_i` injective on vectors with eigen-support in `S1`, so `#S1 ≤ m`. (C2) makes
`a ↦ (y_k(Σ a_i V_i))_{k ∈ S}` injective (off `S`, `β(τ + β) ≥ 0`), so `m ≤ #S`. As `S ⊆ S1`, `S = S1`: no `β_k ≤ −τ`.

Proof of `schur_count`: `x = y + z` (low + high); `2 y⬝Bz = 2 (By)_high⬝z ≥ −‖(By)_high‖²/s − s‖z‖²` (AM-GM, no inverse).
No `sorry`, no new axiom.
-/

open Matrix Finset

noncomputable section

namespace ConnesCvS.Lehmann

open ConnesCvS.Spectral

variable {n : ℕ}

/-! ## Eigen-coordinates -/

lemma coords {B : Matrix (Fin n) (Fin n) ℝ} (hB : B.IsHermitian) (x : Fin n → ℝ) :
    let y := (P hB)ᵀ *ᵥ x
    x = P hB *ᵥ y ∧ x ⬝ᵥ (B *ᵥ x) = ∑ k, hB.eigenvalues k * y k ^ 2 ∧
      (B *ᵥ x) ⬝ᵥ (B *ᵥ x) = ∑ k, hB.eigenvalues k ^ 2 * y k ^ 2 ∧ x ⬝ᵥ x = ∑ k, y k ^ 2 := by
  intro y
  have hx : x = P hB *ᵥ y := (P_PT hB x).symm
  refine ⟨hx, ?_, ?_, ?_⟩
  · conv_lhs => rw [hx]
    rw [A_P, dot_P]; simp only [dotProduct]; exact sum_congr rfl fun k _ => by ring
  · conv_lhs => rw [hx]
    rw [A_P, dot_P]; simp only [dotProduct]; exact sum_congr rfl fun k _ => by ring
  · conv_lhs => rw [hx]
    rw [dot_P, dot_self]

/-- Extension by zero from a finset of indices. -/
def extZ (S : Finset (Fin n)) : (S → ℝ) →ₗ[ℝ] (Fin n → ℝ) where
  toFun d k := if h : k ∈ S then d ⟨k, h⟩ else 0
  map_add' d e := by funext k; by_cases h : k ∈ S <;> simp [h]
  map_smul' c d := by funext k; by_cases h : k ∈ S <;> simp [h]

lemma extZ_apply (S : Finset (Fin n)) (d : S → ℝ) (k : Fin n) :
    extZ S d k = if h : k ∈ S then d ⟨k, h⟩ else 0 := rfl

lemma finrank_sub (S : Finset (Fin n)) : Module.finrank ℝ (S → ℝ) = S.card := by
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe]

/-! ## Lehmann–Maehly -/

/-- **Lehmann–Maehly, eigenvalue form.** -/
theorem lehmann_eig {B : Matrix (Fin n) (Fin n) ℝ} (hB : B.IsHermitian) {m : ℕ} (w V : Fin m → Fin n → ℝ)
    {τ : ℝ} (hτ : 0 < τ)
    (hC1 : ∀ x, x ≠ 0 → 0 < x ⬝ᵥ (B *ᵥ x) + ∑ i, (w i ⬝ᵥ x) ^ 2)
    (hC2 : ∀ a : Fin m → ℝ, a ≠ 0 →
      τ * ((∑ i, a i • V i) ⬝ᵥ (B *ᵥ ∑ i, a i • V i)) +
        (B *ᵥ ∑ i, a i • V i) ⬝ᵥ (B *ᵥ ∑ i, a i • V i) < 0) :
    ∀ k, -τ < hB.eigenvalues k := by
  set ev := hB.eigenvalues
  set Q := P hB
  set S1 : Finset (Fin n) := univ.filter fun k => ev k ≤ 0
  set S : Finset (Fin n) := univ.filter fun k => -τ < ev k ∧ ev k ≤ 0
  -- #S1 ≤ m
  have hA : S1.card ≤ m := by
    let f : (S1 → ℝ) →ₗ[ℝ] (Fin m → ℝ) :=
      { toFun := fun d i => w i ⬝ᵥ (Q *ᵥ extZ S1 d)
        map_add' := fun d e => by funext i; simp [map_add, mulVec_add, dotProduct_add]
        map_smul' := fun c d => by funext i; simp [map_smul, mulVec_smul, dotProduct_smul] }
    have hf : Function.Injective f := by
      refine (injective_iff_map_eq_zero f).2 fun d hd => ?_
      by_contra hne
      have hy : extZ S1 d ≠ 0 := by
        intro h0; apply hne; funext k
        have := congrFun h0 k.1; simpa [extZ_apply, k.2] using this
      have hx : Q *ᵥ extZ S1 d ≠ 0 := by
        intro h0
        have := congrArg (fun v => Qᵀ *ᵥ v) h0
        simp only [mulVec_mulVec, P_transpose_mul, one_mulVec, mulVec_zero, Q] at this
        exact hy this
      have h1 := hC1 _ hx
      have hw : ∀ i, w i ⬝ᵥ (Q *ᵥ extZ S1 d) = 0 := fun i => congrFun hd i
      simp only [hw, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sum_const_zero,
        add_zero] at h1
      rw [A_P, dot_P] at h1
      have : (extZ S1 d) ⬝ᵥ (fun k => ev k * extZ S1 d k) ≤ 0 := by
        simp only [dotProduct]
        refine sum_nonpos fun k _ => ?_
        by_cases hk : k ∈ S1
        · have : ev k ≤ 0 := (mem_filter.mp hk).2
          nlinarith [sq_nonneg (extZ S1 d k)]
        · simp [extZ_apply, hk]
      linarith
    have := LinearMap.finrank_le_finrank_of_injective hf
    rwa [finrank_sub, Module.finrank_fin_fun] at this
  -- m ≤ #S
  have hBnd : m ≤ S.card := by
    let g : (Fin m → ℝ) →ₗ[ℝ] (S → ℝ) :=
      { toFun := fun a k => (Qᵀ *ᵥ ∑ i, a i • V i) k.1
        map_add' := fun a b => by funext k; simp [add_smul, sum_add_distrib, mulVec_add]
        map_smul' := fun c a => by
          funext k; simp [mul_smul, ← smul_sum, mulVec_smul] }
    have hg : Function.Injective g := by
      refine (injective_iff_map_eq_zero g).2 fun a ha => ?_
      by_contra hne
      have h2 := hC2 a hne
      obtain ⟨hx, q1, q2, -⟩ := coords hB (∑ i, a i • V i)
      rw [q1, q2, mul_sum, ← sum_add_distrib] at h2
      have hz : ∀ k ∈ S, (Qᵀ *ᵥ ∑ i, a i • V i) k = 0 := fun k hk => congrFun ha ⟨k, hk⟩
      have : 0 ≤ ∑ k, (τ * (ev k * (Qᵀ *ᵥ ∑ i, a i • V i) k ^ 2) +
          ev k ^ 2 * (Qᵀ *ᵥ ∑ i, a i • V i) k ^ 2) := by
        refine sum_nonneg fun k _ => ?_
        set yk := (Qᵀ *ᵥ ∑ i, a i • V i) k
        by_cases hk : k ∈ S
        · simp [yk, hz k hk]
        · have : 0 ≤ ev k * (τ + ev k) := by
            simp only [S, mem_filter, mem_univ, true_and, not_and_or, not_lt, not_le] at hk
            rcases hk with h | h
            · rcases le_or_gt (ev k) 0 with h' | h'
              · exact mul_nonneg_of_nonpos_of_nonpos h' (by linarith)
              · exact mul_nonneg h'.le (by linarith)
            · exact mul_nonneg h.le (by linarith)
          have := mul_nonneg this (sq_nonneg yk)
          nlinarith
      exact absurd h2 (not_lt.mpr this)
    have := LinearMap.finrank_le_finrank_of_injective hg
    rwa [finrank_sub, Module.finrank_fin_fun] at this
  -- S = S1
  have hsub : S ⊆ S1 := fun k hk => by
    simp only [S, S1, mem_filter, mem_univ, true_and] at hk ⊢; exact hk.2
  have heq : S = S1 := eq_of_subset_of_card_le hsub (hA.trans hBnd)
  intro k
  by_contra hk; push Not at hk
  have hk1 : k ∈ S1 := by simp only [S1, mem_filter, mem_univ, true_and]; linarith
  rw [← heq] at hk1
  simp only [S, mem_filter, mem_univ, true_and] at hk1
  linarith [hk1.1]

/-- **Lehmann–Maehly lower bound**: under (C1) and (C2), `B + τ ≻ 0`. -/
theorem lehmann {B : Matrix (Fin n) (Fin n) ℝ} (hB : B.IsHermitian) {m : ℕ} (w V : Fin m → Fin n → ℝ)
    {τ : ℝ} (hτ : 0 < τ)
    (hC1 : ∀ x, x ≠ 0 → 0 < x ⬝ᵥ (B *ᵥ x) + ∑ i, (w i ⬝ᵥ x) ^ 2)
    (hC2 : ∀ a : Fin m → ℝ, a ≠ 0 →
      τ * ((∑ i, a i • V i) ⬝ᵥ (B *ᵥ ∑ i, a i • V i)) +
        (B *ᵥ ∑ i, a i • V i) ⬝ᵥ (B *ᵥ ∑ i, a i • V i) < 0) :
    ∀ x, x ≠ 0 → 0 < x ⬝ᵥ (B *ᵥ x) + τ * (x ⬝ᵥ x) := by
  intro x hx
  have he := lehmann_eig hB w V hτ hC1 hC2
  obtain ⟨hxy, q1, -, q3⟩ := coords hB x
  set y := (P hB)ᵀ *ᵥ x
  obtain ⟨k0, hk0⟩ : ∃ k, y k ≠ 0 := by
    by_contra h; push Not at h; apply hx; rw [hxy]
    have : y = 0 := funext h
    rw [this, mulVec_zero]
  rw [q1, q3, mul_sum, ← sum_add_distrib]
  have term : ∀ k, (hB.eigenvalues k + τ) * y k ^ 2 =
      hB.eigenvalues k * y k ^ 2 + τ * y k ^ 2 := fun k => by ring
  simp only [← term]
  refine sum_pos' (fun k _ => mul_nonneg (by linarith [he k]) (sq_nonneg _)) ⟨k0, mem_univ _, ?_⟩
  exact mul_pos (by linarith [he k0]) (by positivity)

/-! ## The AM-GM Schur count -/

/-- Projection onto the indices outside `L` (the high block). -/
def hi (L : Finset (Fin n)) (v : Fin n → ℝ) : Fin n → ℝ := fun k => if k ∈ L then 0 else v k

/-- Projection onto `L` (the low block). -/
def lo (L : Finset (Fin n)) (v : Fin n → ℝ) : Fin n → ℝ := fun k => if k ∈ L then v k else 0

/-- **AM-GM Schur count.** (C1) for every vector from a low-block certificate. -/
theorem schur_count {B M : Matrix (Fin n) (Fin n) ℝ} (hB : B.IsHermitian) (L : Finset (Fin n)) {m : ℕ}
    (w : Fin m → Fin n → ℝ) {s : ℝ} (hs : 0 < s)
    (hT : ∀ z : Fin n → ℝ, (∀ k ∈ L, z k = 0) → s * (z ⬝ᵥ z) ≤ z ⬝ᵥ (B *ᵥ z))
    (hM : ∀ y : Fin n → ℝ, (∀ k ∉ L, y k = 0) → hi L (B *ᵥ y) ⬝ᵥ hi L (B *ᵥ y) ≤ y ⬝ᵥ (M *ᵥ y))
    (hw : ∀ i, ∀ k ∉ L, w i k = 0)
    (hX : ∀ y : Fin n → ℝ, (∀ k ∉ L, y k = 0) → y ≠ 0 →
      0 < y ⬝ᵥ (B *ᵥ y) - (y ⬝ᵥ (M *ᵥ y)) / s + ∑ i, (w i ⬝ᵥ y) ^ 2) :
    ∀ x, x ≠ 0 → 0 < x ⬝ᵥ (B *ᵥ x) + ∑ i, (w i ⬝ᵥ x) ^ 2 := by
  intro x hx
  set y := lo L x
  set z := hi L x
  have hyz : x = y + z := by funext k; by_cases h : k ∈ L <;> simp [y, z, lo, hi, h]
  have hy : ∀ k ∉ L, y k = 0 := fun k hk => by simp [y, lo, hk]
  have hz : ∀ k ∈ L, z k = 0 := fun k hk => by simp [z, hi, hk]
  have hBT : Bᵀ = B := by
    have := hB.eq; rwa [conjTranspose_eq_transpose_of_trivial] at this
  -- symmetry of the form
  have symm : ∀ u v : Fin n → ℝ, u ⬝ᵥ (B *ᵥ v) = v ⬝ᵥ (B *ᵥ u) := by
    intro u v
    rw [dotProduct_mulVec, ← mulVec_transpose, hBT, dotProduct_comm]
  -- w sees only y
  have hwx : ∀ i, w i ⬝ᵥ x = w i ⬝ᵥ y := by
    intro i; rw [hyz, dotProduct_add]
    have : w i ⬝ᵥ z = 0 := by
      simp only [dotProduct]; refine sum_eq_zero fun k _ => ?_
      by_cases hk : k ∈ L
      · simp [hz k hk]
      · simp [hw i k hk]
    rw [this, add_zero]
  -- the cross term only sees the high part of By
  have cross : y ⬝ᵥ (B *ᵥ z) = hi L (B *ᵥ y) ⬝ᵥ z := by
    rw [symm, dotProduct_comm]
    simp only [dotProduct]; refine sum_congr rfl fun k _ => ?_
    by_cases hk : k ∈ L
    · simp [hz k hk, hi, hk]
    · simp [hi, hk]
  -- AM-GM: 0 ≤ ‖u + s z‖²
  set u := hi L (B *ᵥ y)
  have amgm : -(u ⬝ᵥ u) / s - s * (z ⬝ᵥ z) ≤ 2 * (u ⬝ᵥ z) := by
    have h0 : 0 ≤ (u + s • z) ⬝ᵥ (u + s • z) := by
      simp only [dotProduct]; exact sum_nonneg fun k _ => mul_self_nonneg _
    simp only [add_dotProduct, dotProduct_add, dotProduct_smul, smul_dotProduct, smul_eq_mul,
      dotProduct_comm z u] at h0
    have e : -(u ⬝ᵥ u) / s - s * (z ⬝ᵥ z) = (-(u ⬝ᵥ u) - s ^ 2 * (z ⬝ᵥ z)) / s := by
      field_simp
    rw [e, div_le_iff₀ hs]
    nlinarith
  have expand : x ⬝ᵥ (B *ᵥ x) = y ⬝ᵥ (B *ᵥ y) + 2 * (y ⬝ᵥ (B *ᵥ z)) + z ⬝ᵥ (B *ᵥ z) := by
    rw [hyz, mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct, symm z y]; ring
  have hTz := hT z hz
  have hMy := hM y hy
  simp only [hwx]
  by_cases hy0 : y = 0
  · have hz0 : z ≠ 0 := by intro h; apply hx; rw [hyz, hy0, h, add_zero]
    have hzpos : 0 < z ⬝ᵥ z := by
      obtain ⟨k, hk⟩ : ∃ k, z k ≠ 0 := by
        by_contra h; push Not at h; exact hz0 (funext h)
      simp only [dotProduct]
      exact sum_pos' (fun j _ => mul_self_nonneg _) ⟨k, mem_univ _, mul_self_pos.mpr hk⟩
    have : x ⬝ᵥ (B *ᵥ x) = z ⬝ᵥ (B *ᵥ z) := by rw [expand, hy0]; simp
    rw [this]
    have : 0 ≤ ∑ i, (w i ⬝ᵥ y) ^ 2 := sum_nonneg fun i _ => sq_nonneg _
    nlinarith
  · have hX' := hX y hy hy0
    have hdiv : (u ⬝ᵥ u) / s ≤ (y ⬝ᵥ (M *ᵥ y)) / s := div_le_div_of_nonneg_right hMy hs.le
    rw [expand, cross]
    have : -(u ⬝ᵥ u) / s = -((u ⬝ᵥ u) / s) := neg_div _ _
    linarith

end ConnesCvS.Lehmann
