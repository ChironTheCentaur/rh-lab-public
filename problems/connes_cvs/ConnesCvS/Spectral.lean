import Mathlib

/-!
# Chain step L2b: a simple lowest eigenvalue and an eigenvector enclosure, from three quadratic-form inequalities

`A` real symmetric `n × n`, `u` a trial vector. If
* (H1) `xᵀAx ≥ m |x|²` for all `x`,
* (H2) `xᵀAx ≥ c |x|²` for all `x ⊥ u`,
* (H3) `uᵀAu < c |u|²`,
* (H4) `|Au − μu|² ≤ R²` with `μ < c`,

then `A` has exactly one eigenvalue `λ < c`; it is the smallest, `λ ≥ m`, its eigenspace is a line `ℝ v`, and
`v` can be chosen with `|u − v|² (c − μ)² ≤ R²` (elementary Davis–Kahan). Each hypothesis is what an exact
certificate (`PsdCert.quad_ge_of_cert`, applied to `A − mI` and to `A − cI + K uuᵀ`) delivers.

Proof in the coordinates of Mathlib's eigenvector basis (`Matrix.IsHermitian.eigenvectorUnitary`).
-/

open Matrix Finset

namespace ConnesCvS.Spectral

variable {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)

/-- The orthogonal matrix of eigenvectors (columns). -/
noncomputable abbrev P : Matrix (Fin n) (Fin n) ℝ := (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)

lemma P_transpose_mul : (P hA)ᵀ * P hA = 1 := by
  have := Unitary.coe_star_mul_self hA.eigenvectorUnitary
  rwa [Matrix.star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at this

lemma P_mul_transpose : P hA * (P hA)ᵀ = 1 := by
  have := Unitary.coe_mul_star_self hA.eigenvectorUnitary
  rwa [Unitary.coe_star, Matrix.star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at this

lemma A_mul_P : A * P hA = P hA * diagonal hA.eigenvalues := by
  ext i j
  have h := congrFun (hA.mulVec_eigenvectorBasis j) i
  simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at h
  simp only [Matrix.mul_apply, P, IsHermitian.eigenvectorUnitary_apply, diagonal_apply, mul_ite, mul_zero,
    sum_ite_eq', mem_univ, ite_true]
  rw [h]; ring

lemma dot_P (y z : Fin n → ℝ) : (P hA *ᵥ y) ⬝ᵥ (P hA *ᵥ z) = y ⬝ᵥ z := by
  rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, P_transpose_mul, one_mulVec]

lemma A_P (y : Fin n → ℝ) : A *ᵥ (P hA *ᵥ y) = P hA *ᵥ (fun k => hA.eigenvalues k * y k) := by
  rw [mulVec_mulVec, A_mul_P, ← mulVec_mulVec]
  congr 1; ext k; simp [mulVec_diagonal]

lemma P_PT (x : Fin n → ℝ) : P hA *ᵥ ((P hA)ᵀ *ᵥ x) = x := by
  rw [mulVec_mulVec, P_mul_transpose, one_mulVec]

lemma dot_self (y : Fin n → ℝ) : y ⬝ᵥ y = ∑ k, y k ^ 2 := by
  simp [dotProduct, sq]

/-- **Simple ground state with an eigenvector enclosure.** -/
theorem simple_ground (hA : A.IsHermitian) (u : Fin n → ℝ) {m c μ R : ℝ}
    (H1 : ∀ x, m * (x ⬝ᵥ x) ≤ x ⬝ᵥ (A *ᵥ x))
    (H2 : ∀ x, u ⬝ᵥ x = 0 → c * (x ⬝ᵥ x) ≤ x ⬝ᵥ (A *ᵥ x))
    (H3 : u ⬝ᵥ (A *ᵥ u) < c * (u ⬝ᵥ u))
    (hμ : μ < c) (H4 : (A *ᵥ u - μ • u) ⬝ᵥ (A *ᵥ u - μ • u) ≤ R ^ 2) :
    ∃ (l : ℝ) (v : Fin n → ℝ), A *ᵥ v = l • v ∧ v ≠ 0 ∧ m ≤ l ∧ l < c ∧
      (∀ (l' : ℝ) (w : Fin n → ℝ), A *ᵥ w = l' • w → w ≠ 0 → l ≤ l' ∧ (l' < c → l' = l ∧ ∃ s : ℝ, w = s • v)) ∧
      (u - v) ⬝ᵥ (u - v) * (c - μ) ^ 2 ≤ R ^ 2 := by
  set Q := P hA
  set ev := hA.eigenvalues
  -- coordinates
  have quad : ∀ y, (Q *ᵥ y) ⬝ᵥ (A *ᵥ (Q *ᵥ y)) = ∑ k, ev k * y k ^ 2 := by
    intro y; rw [A_P, dot_P]; simp only [dotProduct]; exact sum_congr rfl fun k _ => by ring
  have nrm : ∀ y, (Q *ᵥ y) ⬝ᵥ (Q *ᵥ y) = ∑ k, y k ^ 2 := fun y => by rw [dot_P, dot_self]
  set β := Qᵀ *ᵥ u
  have hu : u = Q *ᵥ β := (P_PT hA u).symm
  have uy : ∀ y, u ⬝ᵥ (Q *ᵥ y) = β ⬝ᵥ y := fun y => by rw [hu, dot_P]
  -- H2 in coordinates
  have H2' : ∀ y, β ⬝ᵥ y = 0 → c * ∑ k, y k ^ 2 ≤ ∑ k, ev k * y k ^ 2 := by
    intro y hy; have := H2 (Q *ᵥ y) (by rw [uy, hy]); rwa [nrm, quad] at this
  -- an eigenvalue below c
  have H3' : ∑ k, ev k * β k ^ 2 < c * ∑ k, β k ^ 2 := by rw [← quad, ← nrm, ← hu]; exact H3
  obtain ⟨k0, hk0⟩ : ∃ k, ev k < c := by
    by_contra h; push Not at h
    have : c * ∑ k, β k ^ 2 ≤ ∑ k, ev k * β k ^ 2 := by
      rw [mul_sum]; exact sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (h k) (sq_nonneg _)
    linarith
  -- below c, the coordinate of u is non-zero
  have bne : ∀ k, ev k < c → β k ≠ 0 := by
    intro k hk hb
    have := H2' (Pi.single k 1) (by simp [dotProduct_single, hb])
    simp only [Pi.single_apply, ite_pow, one_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ite_true] at this
    linarith
  -- every other eigenvalue is at least c
  have others : ∀ k, k ≠ k0 → c ≤ ev k := by
    intro k hk; by_contra hlt; push Not at hlt
    set y : Fin n → ℝ := fun j => if j = k0 then β k else if j = k then -β k0 else 0
    have hy : β ⬝ᵥ y = 0 := by
      simp only [dotProduct, y]
      rw [Fintype.sum_eq_add k0 k (Ne.symm hk) (fun j hj => by simp [hj.1, hj.2])]
      simp [hk]; ring
    have := H2' y hy
    rw [Fintype.sum_eq_add k0 k (Ne.symm hk) (fun j hj => by simp [y, hj.1, hj.2]),
      Fintype.sum_eq_add k0 k (Ne.symm hk) (fun j hj => by simp [y, hj.1, hj.2])] at this
    simp only [y, ite_true, hk, ite_false, Ne.symm hk] at this
    have h1 := bne k hlt; have h2 := bne k0 hk0
    have p1 : 0 < β k ^ 2 := by positivity
    have p2 : 0 < β k0 ^ 2 := by positivity
    nlinarith
  -- the eigenvector
  set y0 : Fin n → ℝ := Pi.single k0 (β k0)
  set v := Q *ᵥ y0
  have hAv : A *ᵥ v = ev k0 • v := by
    rw [A_P, ← mulVec_smul]; congr 1; ext k
    by_cases h : k = k0
    · subst h; simp [y0, ev]
    · simp [y0, h]
  have vv : v ⬝ᵥ v = β k0 ^ 2 := by
    rw [nrm]; simp [y0, Pi.single_apply, ite_pow]
  have hvne : v ≠ 0 := by
    intro h; rw [h, zero_dotProduct] at vv; exact bne k0 hk0 (pow_eq_zero_iff two_ne_zero |>.mp vv.symm)
  have vpos : 0 < v ⬝ᵥ v := by rw [vv]; have := bne k0 hk0; positivity
  refine ⟨ev k0, v, hAv, hvne, ?_, hk0, ?_, ?_⟩
  · have := H1 v; rw [hAv, dotProduct_smul, smul_eq_mul] at this; nlinarith
  · intro l' w hw hwne
    set z := Qᵀ *ᵥ w
    have hwz : w = Q *ᵥ z := (P_PT hA w).symm
    have hz : ∀ k, (ev k - l') * z k = 0 := by
      have h := hw; rw [hwz, A_P, ← mulVec_smul] at h
      have h2 := congrArg (fun x => Qᵀ *ᵥ x) h
      simp only [mulVec_mulVec, P_transpose_mul, one_mulVec, Q] at h2
      intro k; have := congrFun h2 k; simp only [Pi.smul_apply, smul_eq_mul] at this; linarith
    obtain ⟨k1, hk1⟩ : ∃ k, z k ≠ 0 := by
      by_contra h; push Not at h; apply hwne; rw [hwz]
      have : z = 0 := funext h
      rw [this, mulVec_zero]
    have hl' : l' = ev k1 := by
      have := hz k1; rcases mul_eq_zero.mp this with h | h
      · linarith
      · exact absurd h hk1
    refine ⟨?_, fun hlc => ?_⟩
    · by_cases h : k1 = k0
      · rw [hl', h]
      · have := others k1 h; linarith
    · have hzk : ∀ k, k ≠ k0 → z k = 0 := by
        intro k hk
        have := hz k; rcases mul_eq_zero.mp this with h | h
        · have := others k hk; linarith
        · exact h
      have hk10 : k1 = k0 := by by_contra h; exact hk1 (hzk k1 h)
      refine ⟨by rw [hl', hk10], z k0 / β k0, ?_⟩
      rw [hwz, ← mulVec_smul]; congr 1; ext k
      by_cases h : k = k0
      · subst h; simp [y0]; field_simp [bne k hk0]
      · simp [y0, h, hzk k h]
  · -- Davis–Kahan in coordinates
    set g : Fin n → ℝ := fun k => if k = k0 then 0 else β k
    have huv : u - v = Q *ᵥ g := by
      rw [hu, ← mulVec_sub]; congr 1; ext k
      by_cases h : k = k0
      · subst h; simp [g, y0]
      · simp [g, y0, h]
    have hr : A *ᵥ u - μ • u = Q *ᵥ (fun k => (ev k - μ) * β k) := by
      rw [hu, A_P, ← mulVec_smul, ← mulVec_sub]; congr 1; ext k; simp; ring
    rw [huv, nrm]; rw [hr, nrm] at H4
    refine le_trans ?_ H4
    rw [sum_mul]
    refine sum_le_sum fun k _ => ?_
    by_cases h : k = k0
    · simp [g, h]; positivity
    · simp only [g, h, ite_false]
      have := others k h
      have h1 : (c - μ) ^ 2 ≤ (ev k - μ) ^ 2 := by nlinarith
      nlinarith [sq_nonneg (β k)]

/-- The hypotheses of `simple_ground` are satisfiable with `0 < m` (`A = 1`, `n = 1`). -/
theorem simple_ground_hyps_satisfiable : ∃ (A : Matrix (Fin 1) (Fin 1) ℝ) (_ : A.IsHermitian) (u : Fin 1 → ℝ)
    (m c μ R : ℝ), 0 < m ∧ (∀ x, m * (x ⬝ᵥ x) ≤ x ⬝ᵥ (A *ᵥ x)) ∧
      (∀ x, u ⬝ᵥ x = 0 → c * (x ⬝ᵥ x) ≤ x ⬝ᵥ (A *ᵥ x)) ∧ u ⬝ᵥ (A *ᵥ u) < c * (u ⬝ᵥ u) ∧ μ < c ∧
      (A *ᵥ u - μ • u) ⬝ᵥ (A *ᵥ u - μ • u) ≤ R ^ 2 := by
  refine ⟨1, isHermitian_one, fun _ => 1, 1, 2, 1, 0, one_pos, fun x => by simp, fun x hx => ?_, by simp [dotProduct],
    by norm_num, by simp [dotProduct]⟩
  simp only [dotProduct, Fin.sum_univ_one, one_mul] at hx
  simp [dotProduct, hx]

end ConnesCvS.Spectral
