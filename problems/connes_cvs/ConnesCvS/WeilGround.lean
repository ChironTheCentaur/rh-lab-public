import ConnesCvS.WeilCvS

/-!
# Lean rung K-L6a, part 2: Connes's x = 2 form has a ground state at every truncation `N`

`WeilCvS.WeilEig N ξ μ` is Connes's eigen-equation for an even `ξ`, `Σ_m wt_m Bq(n, m) ξ_m = μ ξ_n` with `wt_0 = 1/2`.
With `w_0 = 1/√2`, `w_k = 1` (so `w_k² = wt_k`) it is the eigen-equation of the symmetric matrix
`SW N = [w_n w_m Bq(n, m)]` (`Bq_symm` from `WeilBilinear.Bent_symm`) in `η_k = w_k ξ_k`.

| Lean name | statement |
|---|---|
| `SW_herm` | `SW N` is symmetric (Hermitian over `ℝ`) |
| `weilEig_of_SW` | an eigenvector `η` of `SW N` gives `WeilEig N (liftXi N η) μ` (`ξ_{±k} = η_k / w_k`) |
| **`weil_ground_exists`** | every `N`: an even `ξ ≠ 0`, `ξ_0 ≥ 0`, with `WeilEig N ξ μ` at the least eigenvalue `μ` of `SW N` |
| **`I_neg_ground_weil`** | every `N ≥ 1`: that ground state has `I(t) < 0` at every zero `t > 0` of `F_N` off the lattice, given `LemmaA Cb bW`, `OddPD N aW bW μ`, W2, W3 (named Props) |

So the hypotheses `WeilEig`, evenness, `ξ ≠ 0`, `ξ_0 ≥ 0` of `WeilCvS.I_neg_everyN_weil` are satisfiable for every
`N` (non-vacuity), by Connes's actual ground state. No `sorry`, no new axiom.
-/

open Real Finset Matrix

noncomputable section

namespace ConnesCvS.WeilGround

open WeilCvS WeilBilinear WindowSign EntryClosed

lemma Bq_symm (n m : ℕ) : Bq n m = Bq m n := by
  unfold Bq; rw [Bent_symm, add_comm]

/-- `w_0 = 1/√2`, `w_k = 1`: `w_k² = wt_k` symmetrises `WeilEig`. -/
def wS (k : ℕ) : ℝ := if k = 0 then 1 / Real.sqrt 2 else 1

/-- The symmetrised truncated form: `S_nm = w_n w_m Bq n m`, `0 ≤ n, m ≤ N`. -/
def SW (N : ℕ) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ := fun i j => wS i * wS j * Bq i j

theorem SW_herm (N : ℕ) : (SW N).IsHermitian := by
  ext i j
  simp only [conjTranspose_apply, star_trivial, SW, Bq_symm]
  ring

lemma sum_fin_eq (N : ℕ) (f : ℕ → ℝ) : ∑ j : Fin (N + 1), f j = f 0 + ∑ m ∈ Finset.Icc 1 N, f m := by
  rw [Fin.sum_univ_eq_sum_range (fun j => f j), Finset.sum_range_succ', add_comm]
  congr 1
  rw [Finset.range_eq_Ico, Finset.sum_Ico_add' f 0 N 1, zero_add]
  congr 1

lemma wS_pos (k : ℕ) : 0 < wS k := by unfold wS; split_ifs <;> positivity

/-- `η` on `ℕ`, zero beyond `N`. -/
def etaN (N : ℕ) (η : Fin (N + 1) → ℝ) (k : ℕ) : ℝ := if h : k ≤ N then η ⟨k, Nat.lt_succ_of_le h⟩ else 0

/-- The even vector `ξ_{±k} = η_k / w_k` of an eigenvector `η` of `SW N`. -/
def liftXi (N : ℕ) (η : Fin (N + 1) → ℝ) (i : ℤ) : ℝ := etaN N η i.natAbs / wS i.natAbs

lemma liftXi_nat (N : ℕ) (η : Fin (N + 1) → ℝ) (m : ℕ) : liftXi N η m = etaN N η m / wS m := by
  simp [liftXi]

lemma liftXi_zero (N : ℕ) (η : Fin (N + 1) → ℝ) : liftXi N η 0 = etaN N η 0 / wS 0 := by
  simp [liftXi]

lemma liftXi_even (N : ℕ) (η : Fin (N + 1) → ℝ) (i : ℤ) : liftXi N η (-i) = liftXi N η i := by
  simp [liftXi, Int.natAbs_neg]

lemma etaN_fin (N : ℕ) (η : Fin (N + 1) → ℝ) (j : Fin (N + 1)) : etaN N η j = η j := by
  have : (j : ℕ) ≤ N := Nat.lt_succ_iff.mp j.2
  simp [etaN, this]

/-- An eigenvector of the symmetrised form gives Connes's eigen-equation `WeilEig`. -/
theorem weilEig_of_SW {N : ℕ} {η : Fin (N + 1) → ℝ} {μ : ℝ} (h : SW N *ᵥ η = μ • η) :
    WeilEig N (liftXi N η) μ := by
  intro n hn
  have hrow := congrFun h ⟨n, Nat.lt_succ_of_le hn⟩
  simp only [mulVec, dotProduct, SW, Pi.smul_apply, smul_eq_mul] at hrow
  have e : ∀ j : Fin (N + 1), wS n * wS j * Bq n j * η j =
      (fun k : ℕ => wS n * wS k * Bq n k * etaN N η k) j := fun j => by simp only [etaN_fin]
  rw [Finset.sum_congr rfl fun j _ => e j, sum_fin_eq N (fun k : ℕ => wS n * wS k * Bq n k * etaN N η k)] at hrow
  have hη : η ⟨n, Nat.lt_succ_of_le hn⟩ = etaN N η n := by simp [etaN, hn]
  rw [hη] at hrow
  have hw0 : wS 0 = 1 / Real.sqrt 2 := by simp [wS]
  have hwm : ∀ m ∈ Finset.Icc 1 N, wS m = 1 := fun m hm => by
    have : m ≠ 0 := by simp only [Finset.mem_Icc] at hm; omega
    simp [wS, this]
  have hs : 0 < Real.sqrt 2 := by positivity
  have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hw := wS_pos n
  simp only [liftXi_nat, Nat.cast_zero]
  have hsum : ∑ m ∈ Finset.Icc 1 N, wS n * wS m * Bq n m * etaN N η m =
      wS n * ∑ m ∈ Finset.Icc 1 N, Bq n m * (etaN N η m / wS m) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [hwm m hm]; ring
  rw [hsum, hw0] at hrow
  rw [liftXi_zero, hw0]
  have hinv : 1 / Real.sqrt 2 = Real.sqrt 2 / 2 := by
    rw [div_eq_div_iff hs.ne' two_ne_zero]; linarith
  rw [hinv] at hrow ⊢
  set X := ∑ m ∈ Finset.Icc 1 N, Bq n m * (etaN N η m / wS m)
  have e1 : Bq n 0 / 2 * (etaN N η 0 / (Real.sqrt 2 / 2)) = Real.sqrt 2 / 2 * Bq n 0 * etaN N η 0 := by
    calc Bq n 0 / 2 * (etaN N η 0 / (Real.sqrt 2 / 2)) = Bq n 0 * etaN N η 0 * (1 / Real.sqrt 2) := by
          field_simp
      _ = _ := by rw [hinv]; ring
  rw [e1, mul_div_assoc', eq_div_iff hw.ne', ← hrow]
  ring

/-- **Connes's x = 2 form has a ground state at every truncation `N`:** an even `ξ ≠ 0` with `ξ_0 ≥ 0` solving
Connes's eigen-equation (`WeilEig`) at the least eigenvalue `μ` of the (symmetrised) truncated form. -/
theorem weil_ground_exists (N : ℕ) :
    ∃ (ξ : ℤ → ℝ) (μ : ℝ), (∀ i : ℤ, ξ (-i) = ξ i) ∧ WeilEig N ξ μ ∧ (∃ i ∈ idx N, ξ i ≠ 0) ∧ 0 ≤ ξ 0 ∧
      ∀ j, μ ≤ (SW_herm N).eigenvalues j := by
  obtain ⟨j0, -, hj0⟩ := Finset.exists_min_image Finset.univ (SW_herm N).eigenvalues Finset.univ_nonempty
  set μ := (SW_herm N).eigenvalues j0
  set v : Fin (N + 1) → ℝ := ⇑((SW_herm N).eigenvectorBasis j0) with hvdef
  have hv : SW N *ᵥ v = μ • v := (SW_herm N).mulVec_eigenvectorBasis j0
  have hv0 : ∃ k, v k ≠ 0 := by
    by_contra hc
    push_neg at hc
    have hn := (SW_herm N).eigenvectorBasis.orthonormal.1 j0
    have hz : (SW_herm N).eigenvectorBasis j0 = 0 := by
      ext k; exact hc k
    rw [hz, norm_zero] at hn
    exact zero_ne_one hn
  set sg : ℝ := if v 0 < 0 then -1 else 1 with hsg
  have hsg0 : sg ≠ 0 := by rw [hsg]; split_ifs <;> norm_num
  set η : Fin (N + 1) → ℝ := sg • v with hηdef
  have hη : SW N *ᵥ η = μ • η := by rw [hηdef, mulVec_smul, hv, smul_comm]
  refine ⟨liftXi N η, μ, liftXi_even N η, weilEig_of_SW hη, ?_, ?_, fun j => hj0 j (Finset.mem_univ _)⟩
  · obtain ⟨k, hk⟩ := hv0
    refine ⟨((k : ℕ) : ℤ), ?_, ?_⟩
    · have : (k : ℕ) ≤ N := Nat.lt_succ_iff.mp k.2
      simp only [idx, Finset.mem_Icc]; omega
    · rw [liftXi_nat, etaN_fin]
      exact div_ne_zero (by simp [hηdef, hsg0, hk]) (wS_pos _).ne'
  · rw [liftXi_zero]
    have h0 : etaN N η 0 = η 0 := etaN_fin N η 0
    rw [h0]
    refine div_nonneg ?_ (wS_pos 0).le
    simp only [hηdef, Pi.smul_apply, smul_eq_mul, hsg]
    split_ifs with h <;> nlinarith

/-- **The x = 2 chain on the ground state of Connes's form, every `N ≥ 1`:** the ground state `ξ` of
`weil_ground_exists` (eigenvalue `μ`, the least eigenvalue of the truncated form) satisfies `I(t) < 0` at every zero
`t > 0` of `F_N` off the lattice, given Lemma A for `bW`, H3 (`OddPD N aW bW μ`), W2 and W3 as named Props. -/
theorem I_neg_ground_weil {N : ℕ} (hN : 1 ≤ N) :
    ∃ (ξ : ℤ → ℝ) (μ : ℝ), (∀ i : ℤ, ξ (-i) = ξ i) ∧ WeilEig N ξ μ ∧ (∃ i ∈ idx N, ξ i ≠ 0) ∧ 0 ≤ ξ 0 ∧
      (∀ j, μ ≤ (SW_herm N).eigenvalues j) ∧
      ∀ {t Cb : ℝ}, 0 < t → EveryNX2.LemmaA Cb bW → OddPD N aW bW μ → EveryNX2.WindowW2 N ξ → EveryNX2.WindowW3 N ξ →
        Real.sin (t * (Real.log 2 / 2)) ≠ 0 →
        ∫ y in (-(Real.log 2 / 2))..(Real.log 2 / 2),
          SineForm.cosPoly (Real.log 2) N (EveryNX2.endA ξ) y * Real.cos (t * y) = 0 →
        EveryNX2.Isum (Real.log 2) t N ξ < 0 := by
  obtain ⟨ξ, μ, hev, hW, hne, h0, hmin⟩ := weil_ground_exists N
  exact ⟨ξ, μ, hev, hW, hne, h0, hmin, fun ht hA H3 W2 W3 hlat hF =>
    I_neg_everyN_weil ht hN (fun i _ => hev i) hW hne h0 hA H3 W2 W3 hlat hF⟩

end ConnesCvS.WeilGround