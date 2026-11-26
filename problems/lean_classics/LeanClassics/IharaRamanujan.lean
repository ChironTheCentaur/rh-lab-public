import LeanClassics.IharaQuadratic
import LeanClassics.IharaBass

/-!
# The Ihara zeta function of a regular graph satisfies RH iff the graph is Ramanujan

Let `G` be a finite `(q+1)`-regular simple graph, `q ≥ 1`, with adjacency matrix `A` and
Hashimoto (non-backtracking) matrix `B` (`IharaBass.hashimoto`). The reciprocal of the Ihara zeta
function is the polynomial `det(I − uB)` (Hashimoto 1989; `IharaZeta` proves
`Z(u) = exp(∑ N_m u^m / m) = det(I − uB)⁻¹` near `0`, `N_m` the number of closed non-backtracking
tailless dart cycles of length `m`), so its poles are the zeros of `det(I − uB)`.

* `IharaRH G q`: every zero `u` of `det(I − uB)` with `1/q < ‖u‖ < 1` has `‖u‖ = 1/√q`
  (writing `u = q^{-s}`: every pole with `0 < Re s < 1` has `Re s = 1/2`).
* `IsRamanujan G q`: every eigenvalue `μ` of `A` (complex root of its characteristic polynomial)
  with `‖μ‖ ≠ q + 1` has `‖μ‖ ≤ 2√q`.
* `ihara_rh_iff_ramanujan`: `IharaRH G q ↔ IsRamanujan G q` (Ihara 1966; Sunada 1986; Terras,
  *Zeta functions of graphs*, Thm 7.4 / §8).

Proof. `det_one_sub_smul_add_smul`: `det(I − uA + c I) = ∏ᵢ (1 − λᵢ u + c)` over the real
eigenvalues `λᵢ` of the symmetric matrix `A` (`Matrix.IsHermitian.charpoly_eq`). For `‖u‖ < 1`,
Bass's identity (`IharaBass.bass_mul`, with `D − I = qI` and `1 − u² ≠ 0`) makes the zeros of
`det(I − uB)` those of `∏ᵢ (1 − λᵢ u + q u²)`. Gershgorin gives `|λᵢ| ≤ q + 1`, and
`IharaQuadratic.ihara_quad_iff` settles each eigenvalue.
-/

open Matrix Finset Polynomial Complex

set_option linter.unusedSectionVars false

noncomputable section

namespace LeanClassics.IharaRamanujan

open IharaBass

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Every root of the characteristic polynomial of `M` has norm at most any bound on the row sums
of `‖M k j‖` (Gershgorin). -/
lemma norm_le_of_isRoot_charpoly {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n ℂ)
    {R : ℝ} (hR : ∀ k, ∑ j, ‖M k j‖ ≤ R) {μ : ℂ} (hμ : M.charpoly.IsRoot μ) : ‖μ‖ ≤ R := by
  have hsp : μ ∈ spectrum ℂ (Matrix.toLin' M) := by
    rw [Matrix.spectrum_toLin']; exact Matrix.mem_spectrum_of_isRoot_charpoly hμ
  obtain ⟨k, hk⟩ := eigenvalue_mem_ball (Module.End.hasEigenvalue_iff_mem_spectrum.mpr hsp)
  rw [Metric.mem_closedBall, dist_eq_norm] at hk
  calc ‖μ‖ ≤ ‖μ - M k k‖ + ‖M k k‖ := by
        have := norm_add_le (μ - M k k) (M k k); rwa [sub_add_cancel] at this
    _ ≤ (∑ j ∈ univ.erase k, ‖M k j‖) + ‖M k k‖ := by linarith
    _ = ∑ j, ‖M k j‖ := Finset.sum_erase_add _ _ (mem_univ k)
    _ ≤ R := hR k

lemma adj_isHermitian : (G.adjMatrix ℂ).IsHermitian := by
  ext i j
  simp only [conjTranspose_apply, SimpleGraph.adjMatrix_apply]
  by_cases h : G.Adj i j
  · simp [h, h.symm]
  · simp [h, show ¬ G.Adj j i from fun h' => h h'.symm]

lemma row_norm_adj (k : V) : ∑ j, ‖G.adjMatrix ℂ k j‖ = G.degree k := by
  have h := G.adjMatrix_mulVec_const_apply (α := ℂ) (a := 1) (v := k)
  simp only [mulVec, dotProduct, Function.const_apply, mul_one] at h
  have : ∀ j, ‖G.adjMatrix ℂ k j‖ = (G.adjMatrix ℝ k j) := by
    intro j; by_cases hj : G.Adj k j <;> simp [SimpleGraph.adjMatrix_apply, hj]
  simp_rw [this]
  have h' := G.adjMatrix_mulVec_const_apply (α := ℝ) (a := 1) (v := k)
  simpa [mulVec, dotProduct] using h'

/-- Real eigenvalues of `A`. -/
abbrev eig : V → ℝ := (adj_isHermitian G).eigenvalues

lemma isRoot_charpoly_iff (μ : ℂ) :
    (G.adjMatrix ℂ).charpoly.IsRoot μ ↔ ∃ i, μ = (eig G i : ℂ) := by
  rw [(adj_isHermitian G).charpoly_eq, IsRoot, eval_prod, Finset.prod_eq_zero_iff]
  simp [sub_eq_zero]

/-- `det(I − uA + cI) = ∏ᵢ (1 − λᵢ u + c)`. -/
lemma det_one_sub_smul_add_smul (u c : ℂ) :
    det (1 - u • G.adjMatrix ℂ + c • 1) = ∏ i, (1 - (eig G i : ℂ) * u + c) := by
  have hchar : ∀ x : ℂ, det (x • (1 : Matrix V V ℂ) - G.adjMatrix ℂ) = ∏ i, (x - (eig G i : ℂ)) := by
    intro x
    have := congrArg (Polynomial.eval x) (adj_isHermitian G).charpoly_eq
    rw [eval_charpoly, eval_prod] at this
    simpa [Matrix.smul_one_eq_diagonal, Matrix.scalar_apply] using this
  by_cases hu : u = 0
  · subst hu
    rw [zero_smul, sub_zero, ← one_add_smul_one_eq, det_smul, det_one, mul_one]
    simp
  · have hm : 1 - u • G.adjMatrix ℂ + c • 1 = u • (((1 + c) / u) • 1 - G.adjMatrix ℂ) := by
      rw [smul_sub, smul_smul, mul_div_cancel₀ _ hu, add_smul, one_smul]; abel
    rw [hm, det_smul, hchar, ← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    field_simp
    ring
where
  one_add_smul_one_eq : ((1 + c) • (1 : Matrix V V ℂ)) = 1 + c • 1 := by
    rw [add_smul, one_smul]

/-- RH for the Ihara zeta of a `(q+1)`-regular graph: every pole `u` of `Z(u) = det(I − uB)⁻¹`
with `1/q < ‖u‖ < 1` lies on `‖u‖ = 1/√q`. -/
def IharaRH (q : ℕ) : Prop :=
  ∀ u : ℂ, det (1 - u • hashimoto G) = 0 → 1 / (q : ℝ) < ‖u‖ → ‖u‖ < 1 → ‖u‖ = 1 / Real.sqrt q

/-- A `(q+1)`-regular graph is Ramanujan when every adjacency eigenvalue `μ` with
`‖μ‖ ≠ q + 1` has `‖μ‖ ≤ 2√q`. -/
def IsRamanujan (q : ℕ) : Prop :=
  ∀ μ : ℂ, (G.adjMatrix ℂ).charpoly.IsRoot μ → ‖μ‖ ≠ q + 1 → ‖μ‖ ≤ 2 * Real.sqrt q

lemma degMat_sub_one_of_regular {q : ℕ} (hreg : G.IsRegularOfDegree (q + 1)) :
    degMat G - 1 = (q : ℂ) • 1 := by
  ext i j
  by_cases h : i = j
  · subst h; simp [degMat, hreg.degree_eq]
  · simp [degMat, h]

/-- For `‖u‖ < 1`, `det(I − uB) = 0` iff some eigenvalue `λ` of `A` has `1 − λ u + q u² = 0`. -/
lemma det_hashimoto_eq_zero_iff {q : ℕ} (hreg : G.IsRegularOfDegree (q + 1)) {u : ℂ}
    (hu : ‖u‖ < 1) :
    det (1 - u • hashimoto G) = 0 ↔ ∃ i, 1 - (eig G i : ℂ) * u + (q : ℂ) * u ^ 2 = 0 := by
  have hc : 1 - u ^ 2 ≠ 0 := by
    intro h
    have : ‖u ^ 2‖ = 1 := by rw [show u ^ 2 = 1 by linear_combination -h]; simp
    rw [norm_pow] at this
    nlinarith [norm_nonneg u]
  have h := bass_mul G u hc
  rw [det_one_add_smul_rev, degMat_sub_one_of_regular G hreg, smul_smul,
    det_one_sub_smul_add_smul] at h
  have hprod : (∃ i, 1 - (eig G i : ℂ) * u + (q : ℂ) * u ^ 2 = 0) ↔
      ∏ i, (1 - (eig G i : ℂ) * u + u ^ 2 * (q : ℂ)) = 0 := by
    rw [Finset.prod_eq_zero_iff]; simp [mul_comm]
  rw [hprod]
  constructor
  · intro h0
    rw [h0, zero_mul] at h
    exact (mul_eq_zero.mp h.symm).resolve_left (pow_ne_zero _ hc)
  · intro h0
    have : det (1 - u • hashimoto G) * (1 - u ^ 2) ^ Fintype.card V = 0 := by
      rw [h, h0, mul_zero]
    exact (mul_eq_zero.mp this).resolve_right (pow_ne_zero _ hc)

/-- **Ihara's theorem**: for a `(q+1)`-regular graph with `q ≥ 1`, the Ihara zeta function
satisfies the Riemann hypothesis iff the graph is Ramanujan. -/
theorem ihara_rh_iff_ramanujan {q : ℕ} (hq : 1 ≤ q) (hreg : G.IsRegularOfDegree (q + 1)) :
    IharaRH G q ↔ IsRamanujan G q := by
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hbound : ∀ i, |eig G i| ≤ (q : ℝ) + 1 := by
    intro i
    have := norm_le_of_isRoot_charpoly (G.adjMatrix ℂ) (R := (q : ℝ) + 1)
      (fun k => by rw [row_norm_adj, hreg.degree_eq]; push_cast; rfl)
      ((isRoot_charpoly_iff G _).mpr ⟨i, rfl⟩)
    rwa [Complex.norm_real, Real.norm_eq_abs] at this
  have hquad := fun i => IharaQuadratic.ihara_quad_iff (lam := eig G i) hq' (hbound i)
  have hcast : ∀ (i : V) (u : ℂ), (1 - ((eig G i : ℝ) : ℂ) * u + ((q : ℝ) : ℂ) * u ^ 2 = 0) ↔
      (1 - (eig G i : ℂ) * u + (q : ℂ) * u ^ 2 = 0) := by
    intro i u; push_cast; rfl
  constructor
  · intro hRH μ hμ hne
    obtain ⟨i, rfl⟩ := (isRoot_charpoly_iff G μ).mp hμ
    rw [Complex.norm_real, Real.norm_eq_abs] at hne ⊢
    refine (hquad i).mp (fun u hu hlo hhi => hRH u ?_ hlo hhi) hne
    exact (det_hashimoto_eq_zero_iff G hreg hhi).mpr ⟨i, (hcast i u).mp hu⟩
  · intro hRam u hu hlo hhi
    obtain ⟨i, hi⟩ := (det_hashimoto_eq_zero_iff G hreg hhi).mp hu
    have hR : |eig G i| ≠ (q : ℝ) + 1 → |eig G i| ≤ 2 * Real.sqrt q := by
      intro hne
      have := hRam (eig G i) ((isRoot_charpoly_iff G _).mpr ⟨i, rfl⟩)
        (by rwa [Complex.norm_real, Real.norm_eq_abs])
      rwa [Complex.norm_real, Real.norm_eq_abs] at this
    exact (hquad i).mpr hR u ((hcast i u).mpr hi) hlo hhi

end LeanClassics.IharaRamanujan
