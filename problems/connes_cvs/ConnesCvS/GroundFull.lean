import ConnesCvS.WindowR2Hi

/-!
# Connes's x = 2 ground state is the ground state of the WHOLE truncated form, every `N ≥ 1`

`WindowR2Hi.I_neg_ground_weil` proves `I(t) < 0` (no hypothesis, every `N ≥ 1`) for an even eigenvector `ξ` of
Connes's x = 2 form, but its statement drops the clause that `μ` is the LEAST eigenvalue, and even
`WeilGround.weil_ground_exists` only says `μ` is least on the even block `SW N`. A "ground state" claim needs `μ` to be
the least eigenvalue of the full truncated matrix `cvsMatrix aW bW` on `{−N, …, N}` (odd vectors included). This file
proves exactly that, for the same `ξ` the chain uses.

| Lean name | statement |
|---|---|
| `qform_refl` | the form is invariant under `v ↦ v(−·)` (`aW` even, `bW` odd) |
| `qform_split` | `Q(v) = Q(v_even) + Q(v_odd)` |
| `qform_even` | for even `e`: `Q(e) = 2 η·(SW N) η` with `η_k = w_k e_k`, and `Σ e² = 2 η·η` |
| `qform_odd` | for odd `o`: `Q(o) = 2 Σ_{j,k ≥ 1} O_jk o_j o_k` (the odd block of `OddPD`), `Σ o² = 2 Σ_{j ≥ 1} o_j²` |
| **`full_min`** | `μ ≤` every eigenvalue of `SW N` ⟹ `μ Σ_{|i| ≤ N} v_i² ≤ Q(v)` for EVERY `v` (Rayleigh, whole form) |
| **`full_strict`** | and `<` whenever `v` is not even (odd block is strictly above `μ`, `OddRowsHi.oddPD_x2`) |
| **`I_neg_ground_state`** | every `N ≥ 1`, no hypothesis: an even `ξ ≠ 0`, `ξ_0 ≥ 0`, eigenvector of the full form at `μ`, `μ` the least value of the Rayleigh quotient of the full form, every minimiser even, and `I(t) < 0` |

So `μ` is the least eigenvalue of the full `(2N+1) × (2N+1)` matrix, `ξ` is an eigenvector for it, and the whole
`μ`-eigenspace is even. NOT claimed: simplicity of `μ` inside the even block (that `ξ` is unique up to scale). No
`sorry`, no new axiom.
-/

open Real Finset Matrix

noncomputable section

namespace ConnesCvS.GroundFull

open WindowSign WeilCvS WeilGround EveryNX2 OddRowTest OddRowsLow WindowShape LemmaEX2 GroundLower WindowR2Low

/-- `Σ_{|i| ≤ N} v_i²`. -/
def nrm (N : ℕ) (v : ℤ → ℝ) : ℝ := ∑ i ∈ idx N, v i ^ 2

lemma sum_idx_neg (N : ℕ) (f : ℤ → ℝ) : ∑ i ∈ idx N, f (-i) = ∑ i ∈ idx N, f i := by
  rw [sum_idx_split, sum_idx_split N f, neg_zero]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  rw [neg_neg, add_comm]

lemma cvs_negneg (i j : ℤ) : cvsMatrix aW bW (-i) (-j) = cvsMatrix aW bW i j := by
  rw [cvs_neg aW_even bW_odd, neg_neg]

theorem qform_refl (N : ℕ) (v : ℤ → ℝ) : qform N aW bW (fun i => v (-i)) = qform N aW bW v := by
  unfold qform
  rw [← sum_idx_neg N (fun i => ∑ j ∈ idx N, cvsMatrix aW bW i j * v i * v j)]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_idx_neg N (fun j => cvsMatrix aW bW (-i) j * v (-i) * v j)]
  refine sum_congr rfl fun j _ => ?_
  rw [cvs_negneg]

lemma nrm_refl (N : ℕ) (v : ℤ → ℝ) : nrm N (fun i => v (-i)) = nrm N v := by
  unfold nrm; exact sum_idx_neg N (fun i => v i ^ 2)

lemma qform_par (N : ℕ) (x y : ℤ → ℝ) :
    qform N aW bW (fun i => x i + y i) + qform N aW bW (fun i => x i - y i) =
      2 * qform N aW bW x + 2 * qform N aW bW y := by
  unfold qform
  simp only [mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  ring

lemma nrm_par (N : ℕ) (x y : ℤ → ℝ) :
    nrm N (fun i => x i + y i) + nrm N (fun i => x i - y i) = 2 * nrm N x + 2 * nrm N y := by
  unfold nrm
  simp only [mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  ring

/-- Even part `(v_i + v_{−i})/2`. -/
def ev (v : ℤ → ℝ) : ℤ → ℝ := fun i => (v i + v (-i)) / 2
/-- Odd part `(v_i − v_{−i})/2`. -/
def od (v : ℤ → ℝ) : ℤ → ℝ := fun i => (v i - v (-i)) / 2

lemma ev_even (v : ℤ → ℝ) (i : ℤ) : ev v (-i) = ev v i := by unfold ev; rw [neg_neg, add_comm]
lemma od_odd (v : ℤ → ℝ) (i : ℤ) : od v (-i) = -od v i := by unfold od; rw [neg_neg]; ring

lemma ev_add_od (v : ℤ → ℝ) : (fun i => ev v i + od v i) = v := by funext i; unfold ev od; ring
lemma ev_sub_od (v : ℤ → ℝ) : (fun i => ev v i - od v i) = fun i => v (-i) := by funext i; unfold ev od; ring

theorem qform_split (N : ℕ) (v : ℤ → ℝ) :
    qform N aW bW v = qform N aW bW (ev v) + qform N aW bW (od v) := by
  have h := qform_par N (ev v) (od v)
  rw [ev_add_od, ev_sub_od, qform_refl] at h
  linarith

theorem nrm_split (N : ℕ) (v : ℤ → ℝ) : nrm N v = nrm N (ev v) + nrm N (od v) := by
  have h := nrm_par N (ev v) (od v)
  rw [ev_add_od, ev_sub_od, nrm_refl] at h
  linarith

/-! ## The odd block -/

theorem qform_odd {N : ℕ} {o : ℤ → ℝ} (ho : ∀ i, o (-i) = -o i) :
    qform N aW bW o = 2 * ∑ j ∈ pos N, ∑ k ∈ pos N, oddM aW bW j k * o j * o k := by
  have h0 : o 0 = 0 := by have := ho 0; rw [neg_zero] at this; linarith
  unfold qform
  rw [sum_idx_split]
  simp only [h0, mul_zero, zero_mul, sum_const_zero, zero_add, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_idx_split, sum_idx_split]
  simp only [h0, mul_zero, zero_add, ← sum_add_distrib]
  refine sum_congr rfl fun k _ => ?_
  simp only [ho, cvs_neg aW_even bW_odd, neg_neg, oddM]
  ring

theorem nrm_odd {N : ℕ} {o : ℤ → ℝ} (ho : ∀ i, o (-i) = -o i) : nrm N o = 2 * ∑ j ∈ pos N, o j ^ 2 := by
  have h0 : o 0 = 0 := by have := ho 0; rw [neg_zero] at this; linarith
  unfold nrm
  rw [sum_idx_split, h0, mul_sum]
  simp only [ho]
  rw [zero_pow two_ne_zero, zero_add]
  exact sum_congr rfl fun j _ => by ring

/-! ## The even block -/

lemma wS_one {k : ℕ} (hk : 1 ≤ k) : wS k = 1 := by
  unfold wS; split_ifs with h
  · omega
  · rfl

lemma wS0_sq : wS 0 * wS 0 = 1 / 2 := by
  simp only [wS, ↓reduceIte]
  rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

/-- `η_k = w_k e_k`. -/
def etaOf (N : ℕ) (e : ℤ → ℝ) : Fin (N + 1) → ℝ := fun k => wS k * e (k : ℕ)

lemma qform_eq_apply (N : ℕ) (v : ℤ → ℝ) : qform N aW bW v = ∑ i ∈ idx N, v i * qapply N aW bW v i := by
  unfold qform qapply
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  ring

theorem qform_even {N : ℕ} {e : ℤ → ℝ} (he : ∀ i, e (-i) = e i) :
    qform N aW bW e = 2 * (etaOf N e ⬝ᵥ (SW N *ᵥ etaOf N e)) := by
  have hξ : ∀ i ∈ idx N, e (-i) = e i := fun i _ => he i
  rw [qform_eq_apply, sum_idx_split]
  have hp : ∀ j ∈ pos N, e j * qapply N aW bW e j + e (-j) * qapply N aW bW e (-j) =
      2 * (e j * qapply N aW bW e j) := by
    intro j _; rw [he, qapply_neg aW_even bW_odd hξ]; ring
  rw [sum_congr rfl hp, sum_pos_eq N (fun j => 2 * (e j * qapply N aW bW e j))]
  have h0 : qapply N aW bW e 0 = Bq 0 0 / 2 * e 0 + ∑ m ∈ Finset.Icc 1 N, Bq 0 m * e m := by
    exact_mod_cast qapply_nat hξ 0
  rw [h0]
  have hq : ∀ n ∈ Finset.Icc 1 N, 2 * (e n * qapply N aW bW e n) =
      2 * (e n * (Bq n 0 / 2 * e 0 + ∑ m ∈ Finset.Icc 1 N, Bq n m * e m)) := fun n _ => by
    rw [qapply_nat hξ n]
  rw [sum_congr rfl hq]
  -- the right-hand side
  have hR : etaOf N e ⬝ᵥ (SW N *ᵥ etaOf N e) = ∑ i : Fin (N + 1), wS i * e (i : ℕ) *
      ∑ j : Fin (N + 1), wS i * wS j * Bq i j * (wS j * e (j : ℕ)) := rfl
  rw [hR]
  rw [sum_fin_eq N (fun i => wS i * e (i : ℕ) * ∑ j : Fin (N + 1), wS i * wS j * Bq i j * (wS j * e (j : ℕ)))]
  have hin : ∀ i : ℕ, ∑ j : Fin (N + 1), wS i * wS j * Bq i j * (wS j * e (j : ℕ)) =
      wS i * wS 0 * Bq i 0 * (wS 0 * e ((0 : ℕ) : ℤ)) +
        ∑ m ∈ Finset.Icc 1 N, wS i * wS m * Bq i m * (wS m * e (m : ℕ)) :=
    fun i => sum_fin_eq N (fun j => wS i * wS j * Bq i j * (wS j * e (j : ℕ)))
  simp only [hin]
  have hrow : ∀ n : ℕ, ∑ m ∈ Finset.Icc 1 N, wS n * wS m * Bq n m * (wS m * e (m : ℕ)) =
      wS n * ∑ m ∈ Finset.Icc 1 N, Bq n m * e m := by
    intro n; rw [mul_sum]; refine sum_congr rfl fun m hm => ?_
    rw [wS_one (Finset.mem_Icc.mp hm).1]; ring
  simp only [hrow]
  have hcol : ∑ n ∈ Finset.Icc 1 N, wS n * e (n : ℕ) *
      (wS n * wS 0 * Bq n 0 * (wS 0 * e ((0 : ℕ) : ℤ)) + wS n * ∑ m ∈ Finset.Icc 1 N, Bq n m * e m) =
      ∑ n ∈ Finset.Icc 1 N, e n * (wS 0 * wS 0 * Bq n 0 * e 0 + ∑ m ∈ Finset.Icc 1 N, Bq n m * e m) := by
    refine sum_congr rfl fun n hn => ?_
    rw [wS_one (Finset.mem_Icc.mp hn).1]; push_cast; ring
  rw [hcol]
  have hs := wS0_sq
  set s := wS 0
  have hsum : ∑ n ∈ Finset.Icc 1 N, 2 * (e n * (Bq n 0 / 2 * e 0 + ∑ m ∈ Finset.Icc 1 N, Bq n m * e m)) =
      2 * ∑ n ∈ Finset.Icc 1 N, e n * (s * s * Bq n 0 * e 0 + ∑ m ∈ Finset.Icc 1 N, Bq n m * e m) := by
    rw [mul_sum]; refine sum_congr rfl fun n _ => ?_; rw [hs]; ring
  push_cast at hsum ⊢
  rw [hsum]
  linear_combination (-(2 * Bq 0 0 * e 0 ^ 2 * (s * s + 1 / 2) + 2 * e 0 * ∑ m ∈ Finset.Icc 1 N, Bq 0 m * e m)) * hs

theorem nrm_even {N : ℕ} {e : ℤ → ℝ} (he : ∀ i, e (-i) = e i) : nrm N e = 2 * (etaOf N e ⬝ᵥ etaOf N e) := by
  unfold nrm
  rw [sum_idx_split]
  simp only [he]
  rw [sum_pos_eq N (fun j => e j ^ 2 + e j ^ 2)]
  simp only [dotProduct, etaOf]
  rw [sum_fin_eq N (fun k => wS k * e (k : ℕ) * (wS k * e (k : ℕ)))]
  have hs := wS0_sq
  have hrow : ∑ m ∈ Finset.Icc 1 N, wS m * e (m : ℕ) * (wS m * e (m : ℕ)) = ∑ m ∈ Finset.Icc 1 N, e m ^ 2 := by
    refine sum_congr rfl fun m hm => ?_; rw [wS_one (Finset.mem_Icc.mp hm).1]; ring
  rw [hrow, mul_add, mul_sum]
  push_cast
  have : wS 0 * e 0 * (wS 0 * e 0) = (wS 0 * wS 0) * e 0 ^ 2 := by ring
  rw [this, hs]
  congr 1
  · ring
  · exact sum_congr rfl fun _ _ => by ring

/-! ## The whole form -/

theorem qform_even_ge {N : ℕ} {μ : ℝ} (hmin : ∀ j, μ ≤ (SW_herm N).eigenvalues j) {e : ℤ → ℝ}
    (he : ∀ i, e (-i) = e i) : μ * nrm N e ≤ qform N aW bW e := by
  rw [qform_even he, nrm_even he]
  have := rayleigh_le (SW_herm N) hmin (etaOf N e)
  linarith

theorem qform_odd_ge {N : ℕ} (hN : 1 ≤ N) {μ : ℝ} (hmin : ∀ j, μ ≤ (SW_herm N).eigenvalues j) {o : ℤ → ℝ}
    (ho : ∀ i, o (-i) = -o i) : μ * nrm N o ≤ qform N aW bW o ∧
      ((∃ j ∈ pos N, o j ≠ 0) → μ * nrm N o < qform N aW bW o) := by
  have H := OddRowsHi.oddPD_x2 hN hmin
  rw [qform_odd ho, nrm_odd ho]
  by_cases hx : ∃ j ∈ pos N, o j ≠ 0
  · have := H o hx
    exact ⟨by linarith, fun _ => by linarith⟩
  · push Not at hx
    have h1 : ∑ j ∈ pos N, o j ^ 2 = 0 := sum_eq_zero fun j hj => by rw [hx j hj]; ring
    have h2 : ∑ j ∈ pos N, ∑ k ∈ pos N, oddM aW bW j k * o j * o k = 0 :=
      sum_eq_zero fun j hj => sum_eq_zero fun k _ => by rw [hx j hj]; ring
    rw [h1, h2]
    exact ⟨by simp, fun ⟨j, hj, hne⟩ => absurd (hx j hj) hne⟩

/-- **`μ` is the least value of the Rayleigh quotient of Connes's WHOLE truncated x = 2 form** (every `v` on
`{−N, …, N}`, even or not), as soon as `μ ≤` every eigenvalue of the even block `SW N`. -/
theorem full_min {N : ℕ} (hN : 1 ≤ N) {μ : ℝ} (hmin : ∀ j, μ ≤ (SW_herm N).eigenvalues j) (v : ℤ → ℝ) :
    μ * nrm N v ≤ qform N aW bW v := by
  rw [qform_split, nrm_split]
  have h1 := qform_even_ge hmin (ev_even v)
  have h2 := (qform_odd_ge hN hmin (od_odd v)).1
  linarith

/-- **Strict for every non-even `v`**: the `μ`-minimisers of the whole form are all even. -/
theorem full_strict {N : ℕ} (hN : 1 ≤ N) {μ : ℝ} (hmin : ∀ j, μ ≤ (SW_herm N).eigenvalues j) {v : ℤ → ℝ}
    (hv : ∃ i ∈ idx N, v (-i) ≠ v i) : μ * nrm N v < qform N aW bW v := by
  obtain ⟨i, hi, hne⟩ := hv
  have hoi : od v i ≠ 0 := by unfold od; intro h; apply hne; linarith
  have hj : ∃ j ∈ pos N, od v j ≠ 0 := by
    have hi' := Finset.mem_Icc.mp hi
    rcases lt_trichotomy i 0 with h | h | h
    · refine ⟨-i, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
      rw [od_odd]; exact neg_ne_zero.mpr hoi
    · subst h; exfalso; apply hne; rw [neg_zero]
    · exact ⟨i, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hoi⟩
  rw [qform_split, nrm_split]
  have h1 := qform_even_ge hmin (ev_even v)
  have h2 := (qform_odd_ge hN hmin (od_odd v)).2 hj
  linarith

/-- **Connes's x = 2 GROUND STATE, every `N ≥ 1`, no hypothesis.** There are an even `ξ ≠ 0` with `ξ_0 ≥ 0` and a real
`μ` such that: `ξ` solves Connes's eigen-equation (`WeilEig`) and is an eigenvector of the whole truncated matrix
`cvsMatrix aW bW` on `{−N, …, N}` with eigenvalue `μ`; `μ Σ v² ≤ Q(v)` for EVERY `v` (so `μ` is the least eigenvalue
of the whole `(2N+1) × (2N+1)` form, attained at `ξ`); the inequality is strict for every non-even `v` (so every
eigenvector at `μ` is even); and `I(t) < 0` at every zero `t > 0` of `F_N` off the lattice. -/
theorem I_neg_ground_state {N : ℕ} (hN : 1 ≤ N) :
    ∃ (ξ : ℤ → ℝ) (μ : ℝ), (∀ i : ℤ, ξ (-i) = ξ i) ∧ WeilEig N ξ μ ∧ (∃ i ∈ idx N, ξ i ≠ 0) ∧ 0 ≤ ξ 0 ∧
      (∀ i ∈ idx N, qapply N aW bW ξ i = μ * ξ i) ∧
      qform N aW bW ξ = μ * ∑ i ∈ idx N, ξ i ^ 2 ∧
      (∀ v : ℤ → ℝ, μ * ∑ i ∈ idx N, v i ^ 2 ≤ qform N aW bW v) ∧
      (∀ v : ℤ → ℝ, (∃ i ∈ idx N, v (-i) ≠ v i) → μ * ∑ i ∈ idx N, v i ^ 2 < qform N aW bW v) ∧
      ∀ {t : ℝ}, 0 < t → Real.sin (t * (Real.log 2 / 2)) ≠ 0 →
        ∫ y in (-(Real.log 2 / 2))..(Real.log 2 / 2),
          SineForm.cosPoly (Real.log 2) N (endA ξ) y * Real.cos (t * y) = 0 →
        Isum (Real.log 2) t N ξ < 0 := by
  obtain ⟨ξ, μ, hev, hW, hne, h0, hmin, hI⟩ := WindowShape.I_neg_ground_weil_R12 hN
  have hξ : ∀ i ∈ idx N, ξ (-i) = ξ i := fun i _ => hev i
  have heig := heig_of_weilEig hξ hW
  have hμ : -1 / 50 ≤ μ := by have := weilEig_ge hN hev hW hne; unfold mW2 at this; linarith
  have hμ' := ground_lt_fiftieth hN hmin
  have hR := rowEq_of_ground hN hev hW hne h0 hmin
  have hα0 : -1 / 10 ≤ alphaStar := by
    linarith [aLo_le, show ((aLo : ℚ) : ℝ) = -2007 / 100000 by unfold aLo; push_cast; ring]
  have R1 : R1Shape N aW bW alphaStar μ := WindowR1.r1Shape_of_tail WindowR1Tail.r1Tail hα0 alpha_nonpos hμ'
  have R2 := r2Shape_of hR hμ hμ' (Or.inr WindowR2Hi.r2Hi)
  refine ⟨ξ, μ, hev, hW, hne, h0, heig, ?_, fun v => full_min hN hmin v, fun v hv => full_strict hN hmin hv,
    fun {t} ht hlat hF => hI ht (OddRowsHi.oddPD_x2 hN hmin) R1 R2 hlat hF⟩
  rw [qform_eq_apply, mul_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [heig i hi]; ring

end ConnesCvS.GroundFull
