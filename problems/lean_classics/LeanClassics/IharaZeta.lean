import LeanClassics.IharaRamanujan

/-!
# The Ihara zeta function as `1 / det(I − uB)`

A closed non-backtracking tailless cycle of length `n ≥ 1` in a graph `G` is a sequence of darts
`w : Fin n → G.Dart` such that each dart `w k` is followed (cyclically, `finRotate n`) by a dart
leaving its head that is not its reverse. `cycleCount G n` counts them. The Ihara zeta function is
`Z(u) = exp(∑_{m ≥ 1} N_m u^m / m)`, the logarithmic form of Ihara's Euler product over prime
cycles (Ihara 1966; Hashimoto 1989; Terras, *Zeta functions of graphs*, Ch. 2 and §8).

* `trace_pow_succ_eq_sum`: for any square matrix `M`,
  `tr(M^(m+1)) = ∑_{w : Fin (m+1) → ι} ∏ₖ M (w k) (w (finRotate _ k))`.
* `trace_hashimoto_pow`: `tr(B^(m+1)) = cycleCount G (m+1)`.
* `trace_pow_eq_sum_roots`: for a complex matrix, `tr(M^k)` is the sum of the `k`-th powers of the
  roots of its characteristic polynomial (with multiplicity), via the generalized eigenspace
  decomposition.
* `det_one_sub_smul_eq_prod_roots`: `det(I − uM) = ∏_μ (1 − uμ)` over the same roots.
* `iharaZeta_mul_det`: if every row of `B` has at most `R` nonzero entries and `‖u‖ R < 1`
  (for instance `R` the maximum degree, `row_sum_hashimoto_le`), then
  `Z(u) · det(I − uB) = 1`.
* `ihara_theorem`: for a `(q+1)`-regular graph, `Z(u) = det(I − uB)⁻¹` for `‖u‖ (q+1) < 1`, and
  `IharaRH` (stated with the zeros of `det(I − uB)`, the poles of the rational function `Z`) is
  equivalent to `IsRamanujan`: Ihara's theorem for the zeta function defined by cycle counts.
* `cycleCount_triangle`, `cycleCount_K4_three`, `cycleCount_K4_two`: kernel-evaluated counts
  (`6`, `24`, `0`), a check that `cycleCount` counts what it says.
-/

open Matrix Finset Polynomial Complex

set_option linter.unusedSectionVars false

noncomputable section

namespace LeanClassics.IharaZeta

open IharaBass IharaRamanujan

/-! ### Traces of powers count closed walks -/

section Walks

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The vertex after position `k` of the sequence `c`, or `j` after the last one. -/
def nextOr {m : ℕ} (c : Fin m → ι) (j : ι) (k : Fin m) : ι :=
  if h : k.val + 1 < m then c ⟨k.val + 1, h⟩ else j

lemma nextOr_cons_zero {m : ℕ} (a : ι) (c : Fin (m + 1) → ι) (j : ι) :
    nextOr (Fin.cons a c : Fin (m + 2) → ι) j 0 = c 0 := by
  unfold nextOr
  rw [dif_pos (by simp)]
  exact Fin.cons_succ (α := fun _ => ι) a c 0

lemma nextOr_cons_succ {m : ℕ} (a : ι) (c : Fin (m + 1) → ι) (j : ι) (t : Fin (m + 1)) :
    nextOr (Fin.cons a c : Fin (m + 2) → ι) j t.succ = nextOr c j t := by
  unfold nextOr
  by_cases h : t.val + 1 < m + 1
  · rw [dif_pos (by simp; omega), dif_pos h]
    exact Fin.cons_succ (α := fun _ => ι) a c ⟨t.val + 1, h⟩
  · rw [dif_neg (by simp; omega), dif_neg h]

lemma pow_succ_apply_eq_sum {R : Type*} [CommSemiring R] (M : Matrix ι ι R) (m : ℕ) (i j : ι) :
    (M ^ (m + 1)) i j =
      ∑ c : Fin m → ι, ∏ k : Fin (m + 1),
        M ((Fin.cons i c : Fin (m + 1) → ι) k) (nextOr (Fin.cons i c : Fin (m + 1) → ι) j k) := by
  induction m generalizing i with
  | zero => simp [nextOr]
  | succ m ih =>
    rw [pow_succ', mul_apply]
    simp_rw [ih]
    rw [← (Fin.consEquiv fun _ => ι).sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    conv_rhs => rw [Fin.prod_univ_succ]
    simp only [Fin.consEquiv, Equiv.coe_fn_mk, Fin.cons_zero, Fin.cons_succ, nextOr_cons_zero,
      nextOr_cons_succ]

lemma nextOr_self_eq_finRotate {m : ℕ} (w : Fin (m + 1) → ι) (k : Fin (m + 1)) :
    nextOr w (w 0) k = w (finRotate (m + 1) k) := by
  unfold nextOr
  rw [finRotate_apply]
  by_cases h : k.val + 1 < m + 1
  · rw [dif_pos h]
    congr 1
    ext
    simp [Fin.val_add, Nat.mod_eq_of_lt h]
  · rw [dif_neg h]
    congr 1
    ext
    have : k.val = m := by omega
    simp [Fin.val_add, this]

/-- `tr(M^(m+1))` is the sum over cyclic sequences of the products of consecutive entries. -/
theorem trace_pow_succ_eq_sum {R : Type*} [CommSemiring R] (M : Matrix ι ι R) (m : ℕ) :
    trace (M ^ (m + 1)) =
      ∑ w : Fin (m + 1) → ι, ∏ k, M (w k) (w (finRotate (m + 1) k)) := by
  simp only [trace, Matrix.diag, pow_succ_apply_eq_sum]
  rw [← (Fin.consEquiv fun _ => ι).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun c _ => ?_
  refine Finset.prod_congr rfl fun k _ => ?_
  simp only [Fin.consEquiv, Equiv.coe_fn_mk]
  have h := nextOr_self_eq_finRotate (Fin.cons i c : Fin (m + 1) → ι) k
  simp only [Fin.cons_zero] at h
  rw [h]

end Walks

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- `e` continues `d` without backtracking. -/
def NB (d e : G.Dart) : Prop := d.snd = e.fst ∧ e ≠ d.symm

instance : DecidableRel (NB G) := fun d e => by unfold NB; infer_instance

/-- The number of closed non-backtracking tailless dart cycles of length `n` (with a marked
starting dart). -/
def cycleCount (n : ℕ) : ℕ :=
  #{w : Fin n → G.Dart | ∀ k, NB G (w k) (w (finRotate n k))}

theorem trace_hashimoto_pow (m : ℕ) :
    trace (hashimoto G ^ (m + 1)) = cycleCount G (m + 1) := by
  rw [trace_pow_succ_eq_sum]
  simp only [hashimoto]
  simp_rw [Finset.prod_boole]
  simp [Finset.sum_boole, cycleCount, NB]

/-! ### Traces of powers and the roots of the characteristic polynomial -/

section Roots

variable {n : Type*} [Fintype n] [DecidableEq n]

lemma trace_restrict_pow_maxGen (f : Module.End ℂ (n → ℂ)) (μ : ℂ) (k : ℕ) :
    LinearMap.trace ℂ _ ((f ^ k).restrict
        (f.mapsTo_maxGenEigenspace_of_comm (Commute.pow_right (Commute.refl f) k) μ)) =
      μ ^ k * Module.finrank ℂ (f.maxGenEigenspace μ) := by
  have hf := f.mapsTo_maxGenEigenspace_of_comm (Commute.refl f) μ
  have hpow : ∀ k, (f ^ k).restrict
      (f.mapsTo_maxGenEigenspace_of_comm (Commute.pow_right (Commute.refl f) k) μ) =
      (f.restrict hf) ^ k := fun k => (Module.End.pow_restrict k hf).symm
  have hnil : IsNilpotent (f.restrict hf - algebraMap ℂ _ μ) := by
    have := f.isNilpotent_restrict_maxGenEigenspace_sub_algebraMap μ
    convert this using 1
    ext x i
    simp
    rfl
  rw [hpow]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Module.End.mul_eq_comp,
      LinearMap.trace_comp_eq_mul_of_commute_of_isNilpotent μ
        (Commute.pow_left (Commute.refl _) k) hnil, ih]
    ring

/-- `tr(M^k) = ∑_μ μ^k` over the roots of the characteristic polynomial, with multiplicity. -/
theorem trace_pow_eq_sum_roots (M : Matrix n n ℂ) (k : ℕ) :
    trace (M ^ k) = (M.charpoly.roots.map (· ^ k)).sum := by
  set f : Module.End ℂ (n → ℂ) := Matrix.toLin' M
  have hds := DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    (Module.End.independent_maxGenEigenspace f) (Module.End.iSup_maxGenEigenspace_eq_top f)
  have h_fin : {μ | f.maxGenEigenspace μ ≠ ⊥}.Finite :=
    WellFoundedGT.finite_ne_bot_of_iSupIndep (Module.End.independent_maxGenEigenspace f)
  have hfk := fun μ => f.mapsTo_maxGenEigenspace_of_comm (Commute.pow_right (Commute.refl f) k) μ
  rw [← Matrix.trace_toLin'_eq, Matrix.toLin'_pow,
    LinearMap.trace_eq_sum_trace_restrict' hds h_fin hfk]
  rw [Finset.sum_congr rfl fun μ _ => trace_restrict_pow_maxGen f μ k]
  simp_rw [LinearMap.finrank_maxGenEigenspace_eq, f, Matrix.charpoly_toLin']
  rw [Finset.sum_multiset_map_count]
  have hne : M.charpoly ≠ 0 := (Matrix.charpoly_monic M).ne_zero
  refine Finset.sum_congr ?_ fun μ _ => ?_
  · ext μ
    simp only [Set.Finite.mem_toFinset, Set.mem_setOf_eq, Multiset.mem_toFinset,
      mem_roots hne]
    rw [Ne, ← Submodule.finrank_eq_zero, LinearMap.finrank_maxGenEigenspace_eq,
      Matrix.charpoly_toLin', ← Polynomial.rootMultiplicity_pos hne]
    omega
  · rw [count_roots, nsmul_eq_mul, mul_comm]

lemma charpoly_eq_prod_roots (M : Matrix n n ℂ) :
    M.charpoly = (M.charpoly.roots.map fun μ => X - C μ).prod :=
  (prod_multiset_X_sub_C_of_monic_of_roots_card_eq (Matrix.charpoly_monic M)
    (IsAlgClosed.splits M.charpoly).natDegree_eq_card_roots.symm).symm

lemma card_roots_charpoly (M : Matrix n n ℂ) :
    Multiset.card M.charpoly.roots = Fintype.card n := by
  rw [← Matrix.charpoly_natDegree_eq_dim M]
  exact (IsAlgClosed.splits M.charpoly).natDegree_eq_card_roots.symm

/-- `det(I − uM) = ∏_μ (1 − uμ)` over the roots of the characteristic polynomial. -/
theorem det_one_sub_smul_eq_prod_roots (M : Matrix n n ℂ) (u : ℂ) :
    det (1 - u • M) = (M.charpoly.roots.map fun μ => 1 - u * μ).prod := by
  by_cases hu : u = 0
  · subst hu; simp
  · have hm : 1 - u • M = u • (scalar n u⁻¹ - M) := by
      rw [smul_sub, Matrix.scalar_apply, ← Matrix.smul_one_eq_diagonal, smul_smul,
        mul_inv_cancel₀ hu, one_smul]
    have hev := congrArg (Polynomial.eval u⁻¹) (charpoly_eq_prod_roots M)
    rw [eval_charpoly, eval_multiset_prod, Multiset.map_map] at hev
    rw [hm, det_smul, hev, ← card_roots_charpoly M]
    rw [show u ^ Multiset.card M.charpoly.roots =
        (M.charpoly.roots.map fun _ => u).prod by simp]
    rw [← Multiset.prod_map_mul]
    congr 1
    refine Multiset.map_congr rfl fun μ _ => ?_
    simp only [Function.comp_apply, eval_sub, eval_X, eval_C]
    field_simp

end Roots

/-! ### The zeta function -/

/-- The Ihara zeta function `Z(u) = exp(∑_{m ≥ 1} N_m u^m / m)`. -/
def iharaZeta (u : ℂ) : ℂ :=
  exp (∑' m : ℕ, (cycleCount G (m + 1) : ℂ) * u ^ (m + 1) / (m + 1))

/-- Each row of `B` has at most `deg(d.snd)` nonzero entries. -/
lemma row_sum_hashimoto_le (d : G.Dart) :
    ∑ e, ‖hashimoto G d e‖ ≤ G.degree d.snd := by
  have h : ∀ e, ‖hashimoto G d e‖ ≤ if e.fst = d.snd then 1 else 0 := by
    intro e
    unfold hashimoto
    by_cases h1 : d.snd = e.fst ∧ e ≠ d.symm
    · rw [if_pos h1, if_pos h1.1.symm]; simp
    · rw [if_neg h1]; split_ifs <;> simp
  refine (Finset.sum_le_sum fun e _ => h e).trans ?_
  rw [Finset.sum_boole, G.dart_fst_fiber_card_eq_degree]

lemma hasSum_multiset_log (u : ℂ) (t : Multiset ℂ) (ht : ∀ μ ∈ t, ‖u * μ‖ < 1) :
    HasSum (fun m : ℕ => (t.map fun μ => (u * μ) ^ (m + 1) / (m + 1)).sum)
      (t.map fun μ => -log (1 - u * μ)).sum := by
  induction t using Multiset.induction_on with
  | empty => simp [hasSum_zero]
  | cons a t ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons]
    exact (hasSum_taylorSeries_neg_log' (ht a (Multiset.mem_cons_self a t))).add
      (ih fun μ hμ => ht μ (Multiset.mem_cons_of_mem hμ))

/-- **The Ihara zeta function is the reciprocal of `det(I − uB)`** near `0`. -/
theorem iharaZeta_mul_det {R : ℝ} (hR : ∀ d, ∑ e, ‖hashimoto G d e‖ ≤ R) {u : ℂ}
    (hu : ‖u‖ * R < 1) : iharaZeta G u * det (1 - u • hashimoto G) = 1 := by
  set s := (hashimoto G).charpoly.roots
  have hroot : ∀ μ ∈ s, ‖u * μ‖ < 1 := by
    intro μ hμ
    have hne : (hashimoto G).charpoly ≠ 0 := (Matrix.charpoly_monic _).ne_zero
    have hle := norm_le_of_isRoot_charpoly (hashimoto G) hR ((mem_roots hne).mp hμ)
    rw [norm_mul]
    calc ‖u‖ * ‖μ‖ ≤ ‖u‖ * R := mul_le_mul_of_nonneg_left hle (norm_nonneg u)
      _ < 1 := hu
  -- the series is a finite sum of logarithm series
  have hterm : ∀ m : ℕ, (cycleCount G (m + 1) : ℂ) * u ^ (m + 1) / (m + 1) =
      (s.map fun μ => (u * μ) ^ (m + 1) / (m + 1)).sum := by
    intro m
    rw [← trace_hashimoto_pow, trace_pow_eq_sum_roots]
    have : ∀ μ : ℂ, (u * μ) ^ (m + 1) / (m + 1) = μ ^ (m + 1) * (u ^ (m + 1) / (m + 1)) := by
      intro μ; ring
    simp_rw [this]
    rw [Multiset.sum_map_mul_right]
    ring
  have hsum : HasSum (fun m : ℕ => (cycleCount G (m + 1) : ℂ) * u ^ (m + 1) / (m + 1))
      (s.map fun μ => -log (1 - u * μ)).sum := by
    simp_rw [hterm]
    exact hasSum_multiset_log u s hroot
  rw [iharaZeta, hsum.tsum_eq, exp_multiset_sum, det_one_sub_smul_eq_prod_roots,
    Multiset.map_map, ← Multiset.prod_map_mul]
  refine (Multiset.prod_eq_one fun x hx => ?_)
  obtain ⟨μ, hμ, rfl⟩ := Multiset.mem_map.mp hx
  have hne : 1 - u * μ ≠ 0 := by
    intro h
    have := hroot μ hμ
    rw [show u * μ = 1 by linear_combination -h, norm_one] at this
    exact lt_irrefl _ this
  simp only [Function.comp_apply, Complex.exp_neg, Complex.exp_log hne]
  exact inv_mul_cancel₀ hne

/-- `Z(u) = det(I − uB)⁻¹` for `‖u‖ · maxdeg < 1`. -/
theorem iharaZeta_eq_inv_det {u : ℂ} (hu : ‖u‖ * Fintype.card V < 1) :
    iharaZeta G u = (det (1 - u • hashimoto G))⁻¹ := by
  have hR : ∀ d, ∑ e, ‖hashimoto G d e‖ ≤ (Fintype.card V : ℝ) := fun d =>
    (row_sum_hashimoto_le G d).trans (by exact_mod_cast (G.degree_lt_card_verts _).le)
  exact eq_inv_of_mul_eq_one_left (iharaZeta_mul_det G hR hu)

/-- **Ihara's theorem** for the zeta function of cycle counts: for a `(q+1)`-regular graph,
`q ≥ 1`, `Z(u) = exp(∑ N_m u^m / m)` equals `det(I − uB)⁻¹` for `‖u‖ (q + 1) < 1`, so its poles
are the zeros of `det(I − uB)`; those in `1/q < ‖u‖ < 1` all lie on `‖u‖ = 1/√q` iff `G` is
Ramanujan. -/
theorem ihara_theorem {q : ℕ} (hq : 1 ≤ q) (hreg : G.IsRegularOfDegree (q + 1)) :
    (∀ u : ℂ, ‖u‖ * ((q : ℝ) + 1) < 1 → iharaZeta G u = (det (1 - u • hashimoto G))⁻¹) ∧
      (IharaRH G q ↔ IsRamanujan G q) := by
  refine ⟨fun u hu => ?_, ihara_rh_iff_ramanujan G hq hreg⟩
  have hR : ∀ d, ∑ e, ‖hashimoto G d e‖ ≤ (q : ℝ) + 1 := fun d =>
    (row_sum_hashimoto_le G d).trans (by rw [hreg.degree_eq]; push_cast; rfl)
  exact eq_inv_of_mul_eq_one_left (iharaZeta_mul_det G hR hu)

/-! ### Small checks of the cycle count, by kernel evaluation -/

/-- The triangle has `6` closed non-backtracking cycles of length `3` (two orientations, three
starting darts). -/
theorem cycleCount_triangle : cycleCount (⊤ : SimpleGraph (Fin 3)) 3 = 6 := by decide

/-- `K₄` has `24` of length `3` (four triangles) and none of length `2`. -/
theorem cycleCount_K4_three : cycleCount (⊤ : SimpleGraph (Fin 4)) 3 = 24 := by decide

theorem cycleCount_K4_two : cycleCount (⊤ : SimpleGraph (Fin 4)) 2 = 0 := by decide

end LeanClassics.IharaZeta
