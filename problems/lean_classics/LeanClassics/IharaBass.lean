import Mathlib

/-!
# Bass's determinant identity for the Hashimoto (non-backtracking) matrix

For a finite simple graph `G` on `V`, index matrices by darts (oriented edges). The
**Hashimoto matrix** `B` has `B d e = 1` when `e` continues `d` without backtracking
(`d.snd = e.fst` and `e ≠ d.symm`), else `0`. With `A` the adjacency matrix and `D` the
diagonal degree matrix,

* `bass_mul`: `det(I − uB) · (1 − u²)^|V| = det(I + uJ) · det(I − uA + u²(D − I))` for
  `u² ≠ 1`, where `J` is the dart reversal;
* `det_one_add_smul_rev`: `det(I + uJ) = (1 − u²)^|E|`;
* `bass`: for every `u : ℂ`, if `|V| ≤ |E|`,
  `det(I − uB) = (1 − u²)^(|E| − |V|) · det(I − uA + u²(D − I))` (Bass 1992).

Proof (Kotani–Sunada 2000; Terras, *Zeta functions of graphs*, §8). With the start and end
incidence matrices `S v d = [d.fst = v]`, `T v d = [d.snd = v]`: `A = S Tᵀ`, `D = S Sᵀ`,
`T = S J`, `J² = I`, `Jᵀ = J` and `B = Tᵀ S − J`. Then `I − uB = M − u Tᵀ S` with
`M = I + uJ`, `M⁻¹ = (I − uJ)/(1 − u²)`, and Sylvester's `det(I − XY) = det(I − YX)` gives
`det(I − uB) = det M · det(I − u S M⁻¹ Tᵀ)`, where `S (I − uJ) Tᵀ = A − uD`. For `det M`, orient
each edge (by `Fintype.equivFin V`); in the basis `(d, d.symm)` the matrix `M` is block diagonal
with blocks `!![1, u; u, 1]`. The case `u = ±1` follows by continuity.
-/

open Matrix Finset

set_option linter.unusedSectionVars false

noncomputable section

namespace LeanClassics.IharaBass

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Start incidence: `S v d = 1` iff the dart `d` starts at `v`. -/
def startInc : Matrix V G.Dart ℂ := fun v d => if d.fst = v then 1 else 0

/-- End incidence: `T v d = 1` iff the dart `d` ends at `v`. -/
def endInc : Matrix V G.Dart ℂ := fun v d => if d.snd = v then 1 else 0

/-- Dart reversal: `J d e = 1` iff `e = d.symm`. -/
def rev : Matrix G.Dart G.Dart ℂ := fun d e => if e = d.symm then 1 else 0

/-- The Hashimoto (non-backtracking edge) matrix. -/
def hashimoto : Matrix G.Dart G.Dart ℂ := fun d e => if d.snd = e.fst ∧ e ≠ d.symm then 1 else 0

/-- The diagonal degree matrix. -/
def degMat : Matrix V V ℂ := diagonal fun v => (G.degree v : ℂ)

lemma symm_fst (d : G.Dart) : d.symm.fst = d.snd := rfl

lemma symm_snd (d : G.Dart) : d.symm.snd = d.fst := rfl

lemma eq_symm_comm {d e : G.Dart} : e = d.symm ↔ d = e.symm := by
  constructor <;> rintro rfl <;> simp [SimpleGraph.Dart.symm_symm]

lemma start_mul_end_transpose : startInc G * (endInc G)ᵀ = G.adjMatrix ℂ := by
  ext v w
  simp only [mul_apply, startInc, endInc, transpose_apply, SimpleGraph.adjMatrix_apply,
    ite_zero_mul_ite_zero, mul_one]
  by_cases h : G.Adj v w
  · rw [if_pos h, Finset.sum_eq_single (⟨(v, w), h⟩ : G.Dart)]
    · simp
    · intro d _ hd
      rw [if_neg]
      rintro ⟨h1, h2⟩
      exact hd (SimpleGraph.Dart.ext _ _ (Prod.ext h1 h2))
    · simp
  · rw [if_neg h]
    refine Finset.sum_eq_zero fun d _ => if_neg ?_
    rintro ⟨rfl, rfl⟩
    exact h d.adj

lemma start_mul_start_transpose : startInc G * (startInc G)ᵀ = degMat G := by
  ext v w
  simp only [mul_apply, startInc, transpose_apply, degMat, ite_zero_mul_ite_zero, mul_one]
  by_cases h : v = w
  · subst h
    simp only [and_self, diagonal_apply_eq]
    rw [Finset.sum_boole, ← G.dart_fst_fiber_card_eq_degree v]
  · rw [diagonal_apply_ne _ h]
    refine Finset.sum_eq_zero fun d _ => if_neg ?_
    rintro ⟨h1, h2⟩
    exact h (h1.symm.trans h2)

lemma start_mul_rev : startInc G * rev G = endInc G := by
  ext v d
  simp only [mul_apply, startInc, rev, endInc, ite_zero_mul_ite_zero, mul_one]
  rw [Finset.sum_eq_single d.symm]
  · simp
  · intro e _ he
    rw [if_neg]
    rintro ⟨_, h2⟩
    exact he (eq_symm_comm G |>.mpr h2)
  · simp

lemma rev_mul_rev : rev G * rev G = 1 := by
  ext d e
  simp only [mul_apply, rev, ite_zero_mul_ite_zero, mul_one]
  rw [Finset.sum_eq_single d.symm]
  · by_cases h : e = d
    · subst h; simp
    · rw [if_neg, one_apply_ne (fun h' => h h'.symm)]
      rintro ⟨_, h2⟩
      exact h (by simpa [SimpleGraph.Dart.symm_symm] using h2)
  · intro f _ hf
    rw [if_neg]
    rintro ⟨h1, _⟩
    exact hf h1
  · simp

lemma rev_transpose : (rev G)ᵀ = rev G := by
  ext d e
  simp only [transpose_apply, rev]
  exact if_congr (eq_symm_comm G).symm rfl rfl

lemma end_mul_end_transpose : endInc G * (endInc G)ᵀ = degMat G := by
  rw [← start_mul_rev, transpose_mul, rev_transpose, Matrix.mul_assoc, ← Matrix.mul_assoc (rev G),
    rev_mul_rev, Matrix.one_mul, start_mul_start_transpose]

lemma hashimoto_eq : hashimoto G = (endInc G)ᵀ * startInc G - rev G := by
  ext d e
  simp only [hashimoto, Matrix.sub_apply, mul_apply, transpose_apply, endInc, startInc, rev,
    ite_zero_mul_ite_zero, mul_one]
  have hs : (∑ v : V, if d.snd = v ∧ e.fst = v then (1 : ℂ) else 0) =
      if d.snd = e.fst then 1 else 0 := by
    rw [Finset.sum_eq_single d.snd]
    · simp [eq_comm]
    · intro v _ hv
      rw [if_neg]
      rintro ⟨h1, _⟩
      exact hv h1.symm
    · simp
  rw [hs]
  by_cases h1 : e = d.symm
  · subst h1; simp
  · by_cases h2 : d.snd = e.fst <;> simp [h1, h2]

/-- `I + uJ` times `I − uJ` is `(1 − u²) I`. -/
lemma one_add_rev_mul (u : ℂ) :
    (1 + u • rev G) * (1 - u • rev G) = (1 - u ^ 2) • (1 : Matrix G.Dart G.Dart ℂ) := by
  rw [add_mul, one_mul, mul_sub, mul_one, smul_mul_smul_comm, rev_mul_rev,
    sub_smul, one_smul, pow_two]
  abel

/-- Bass's identity in multiplied form, for `u² ≠ 1`. -/
theorem bass_mul (u : ℂ) (hu : 1 - u ^ 2 ≠ 0) :
    det (1 - u • hashimoto G) * (1 - u ^ 2) ^ Fintype.card V =
      det (1 + u • rev G) * det (1 - u • G.adjMatrix ℂ + u ^ 2 • (degMat G - 1)) := by
  set c : ℂ := 1 - u ^ 2 with hc
  set M : Matrix G.Dart G.Dart ℂ := 1 + u • rev G with hM
  set N : Matrix G.Dart G.Dart ℂ := 1 - u • rev G with hN
  have hMN : M * N = c • 1 := one_add_rev_mul G u
  have hMinv : M⁻¹ = c⁻¹ • N := by
    apply Matrix.inv_eq_right_inv
    rw [Matrix.mul_smul, hMN, smul_smul, inv_mul_cancel₀ hu, one_smul]
  have hMunit : IsUnit M.det := by
    have h := congrArg det hMN
    rw [det_mul, det_smul, det_one, mul_one] at h
    refine isUnit_iff_ne_zero.mpr fun h0 => pow_ne_zero (Fintype.card G.Dart) hu ?_
    rw [← h, h0, zero_mul]
  have h1 : 1 - u • hashimoto G = M - u • ((endInc G)ᵀ * startInc G) := by
    rw [hashimoto_eq, hM, smul_sub]; abel
  have h2 : M - u • ((endInc G)ᵀ * startInc G) =
      M * (1 - (M⁻¹ * (u • (endInc G)ᵀ)) * startInc G) := by
    rw [mul_sub, mul_one, ← Matrix.mul_assoc, ← Matrix.mul_assoc, mul_nonsing_inv _ hMunit,
      Matrix.one_mul, Matrix.smul_mul]
  have hSNT : startInc G * (N * (endInc G)ᵀ) = G.adjMatrix ℂ - u • degMat G := by
    rw [hN, Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.mul_sub, Matrix.mul_smul,
      start_mul_end_transpose, ← Matrix.mul_assoc, start_mul_rev, end_mul_end_transpose]
  have h3 : startInc G * (M⁻¹ * (u • (endInc G)ᵀ)) =
      (c⁻¹ * u) • (G.adjMatrix ℂ - u • degMat G) := by
    simp only [hMinv, Matrix.smul_mul, Matrix.mul_smul]
    rw [hSNT, smul_smul, mul_comm]
  have h4 : c • (1 - (c⁻¹ * u) • (G.adjMatrix ℂ - u • degMat G)) =
      1 - u • G.adjMatrix ℂ + u ^ 2 • (degMat G - 1) := by
    rw [smul_sub, smul_smul, ← mul_assoc, mul_inv_cancel₀ hu, one_mul, hc, smul_sub, smul_smul,
      sub_smul, one_smul, smul_sub, pow_two]
    abel
  rw [h1, h2, det_mul, det_one_sub_mul_comm, h3, ← h4, det_smul]
  ring

/-- Orientation of darts by a fixed enumeration of the vertices. -/
def Pos : Type _ := {d : G.Dart // Fintype.equivFin V d.fst < Fintype.equivFin V d.snd}

instance : Fintype (Pos G) := by unfold Pos; infer_instance

instance : DecidableEq (Pos G) := by unfold Pos; infer_instance

lemma not_pos_symm (p : Pos G) :
    ¬ Fintype.equivFin V p.1.symm.fst < Fintype.equivFin V p.1.symm.snd := by
  rw [symm_fst, symm_snd]; exact lt_asymm p.2

lemma pos_symm_of_not {d : G.Dart} (h : ¬ Fintype.equivFin V d.fst < Fintype.equivFin V d.snd) :
    Fintype.equivFin V d.symm.fst < Fintype.equivFin V d.symm.snd := by
  rw [symm_fst, symm_snd]
  refine lt_of_le_of_ne (not_lt.mp h) ?_
  intro h'
  exact d.fst_ne_snd ((Fintype.equivFin V).injective h'.symm)

/-- Every dart is a positively oriented dart (`0`) or the reverse of one (`1`). -/
def orient : Fin 2 × Pos G ≃ G.Dart where
  toFun x := if x.1 = 0 then x.2.1 else x.2.1.symm
  invFun d := if h : Fintype.equivFin V d.fst < Fintype.equivFin V d.snd then (0, ⟨d, h⟩)
    else (1, ⟨d.symm, pos_symm_of_not G h⟩)
  left_inv := by
    rintro ⟨i, p⟩
    fin_cases i
    · simp [p.2]; rfl
    · simp only [Fin.mk_one, one_ne_zero, if_false, not_pos_symm G p, dif_neg, not_false_eq_true]
      simp [SimpleGraph.Dart.symm_symm]; rfl
  right_inv := by
    intro d
    by_cases h : Fintype.equivFin V d.fst < Fintype.equivFin V d.snd
    · simp [h]
    · simp [h, SimpleGraph.Dart.symm_symm]

lemma orient_eq_iff (i j : Fin 2) (p p' : Pos G) :
    orient G (i, p) = orient G (j, p') ↔ i = j ∧ p = p' :=
  ⟨fun h => by simpa using (orient G).injective h, fun ⟨h1, h2⟩ => h1 ▸ h2 ▸ rfl⟩

lemma orient_symm (i : Fin 2) (p : Pos G) : (orient G (i, p)).symm = orient G (1 - i, p) := by
  fin_cases i
  · simp [orient]
  · simp [orient, SimpleGraph.Dart.symm_symm]

lemma submatrix_orient (u : ℂ) :
    (1 + u • rev G).submatrix (orient G) (orient G) =
      blockDiagonal fun _ : Pos G => !![1, u; u, 1] := by
  ext ⟨i, p⟩ ⟨j, p'⟩
  simp only [submatrix_apply, Matrix.add_apply, Matrix.smul_apply, rev, smul_eq_mul, mul_ite, mul_one,
    mul_zero, blockDiagonal_apply, orient_symm, orient_eq_iff, one_apply]
  by_cases hp : p = p'
  · subst hp
    fin_cases i <;> fin_cases j <;> simp
  · simp [hp, Ne.symm hp]

lemma card_pos : Fintype.card (Pos G) = #G.edgeFinset := by
  have h := G.dart_card_eq_twice_card_edges
  rw [← Fintype.card_congr (orient G), Fintype.card_prod, Fintype.card_fin] at h
  omega

/-- `det(I + uJ) = (1 − u²)^|E|`. -/
theorem det_one_add_smul_rev (u : ℂ) : det (1 + u • rev G) = (1 - u ^ 2) ^ #G.edgeFinset := by
  rw [← det_submatrix_equiv_self (orient G), submatrix_orient, det_blockDiagonal,
    Finset.prod_const, Finset.card_univ, card_pos, det_fin_two_of]
  ring

/-- **Bass's identity** (Bass 1992), for every `u`, when `|V| ≤ |E|`. -/
theorem bass (hVE : Fintype.card V ≤ #G.edgeFinset) (u : ℂ) :
    det (1 - u • hashimoto G) =
      (1 - u ^ 2) ^ (#G.edgeFinset - Fintype.card V) *
        det (1 - u • G.adjMatrix ℂ + u ^ 2 • (degMat G - 1)) := by
  have hdense : Dense ({1, -1} : Set ℂ)ᶜ :=
    ((Set.toFinite ({1, -1} : Set ℂ)).countable).dense_compl ℂ
  have hf : Continuous fun u : ℂ => det (1 - u • hashimoto G) := by fun_prop
  have hg : Continuous fun u : ℂ => (1 - u ^ 2) ^ (#G.edgeFinset - Fintype.card V) *
      det (1 - u • G.adjMatrix ℂ + u ^ 2 • (degMat G - 1)) := by fun_prop
  refine congrFun (hf.ext_on hdense hg fun u hu => ?_) u
  have hc : 1 - u ^ 2 ≠ 0 := by
    simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hu
    intro h
    have : (1 - u) * (1 + u) = 0 := by rw [← h]; ring
    rcases mul_eq_zero.mp this with h' | h'
    · exact hu.1 (by linear_combination -h')
    · exact hu.2 (by linear_combination h')
  have h := bass_mul G u hc
  rw [det_one_add_smul_rev] at h
  have hpow : (1 - u ^ 2) ^ #G.edgeFinset =
      (1 - u ^ 2) ^ (#G.edgeFinset - Fintype.card V) * (1 - u ^ 2) ^ Fintype.card V := by
    rw [← pow_add, Nat.sub_add_cancel hVE]
  rw [hpow] at h
  apply mul_right_cancel₀ (pow_ne_zero (Fintype.card V) hc)
  rw [h]; ring

end LeanClassics.IharaBass
