import ConnesCvS.CertTools
import ConnesCvS.GenSpectral
import ConnesCvS.UnimodalCert

/-!
# Chain step L2d, part b: interval matrix + integer certificates ⇒ a simple ground state with a unimodal test function

A real symmetric `(N+1) × (N+1)` matrix `B` known only to `|B_ij − M0_ij/S0| ≤ dS/S0`, and the weights `w`
(the generalized eigenproblem `B a = l W a`, `W = diag(w)`). Integer data, all checked by the kernel:

* `hc1`: a residual-tolerant `L D Lᵀ` certificate for `T1 (M0 − mS W)` (so `B − (mS/S0) W ⪰ 0`);
* `hc2`: one for `T2 (F2 (M0 − cS W) + KS (WU)(WU)ᵀ)` (so `B ⪰ (cS/S0) W` on `(WU)^⊥`);
* `hg3`, `hg4`: Rayleigh quotient of the trial vector `U` below `c`, residual `≤ R`;
* `he`: the Davis–Kahan radius in sup norm is `≤ eN/eD`;
* `hck`, `hmg`, `hend`: the unimodality certificate of `UnimodalCert` around the centre `U`.

Conclusion: a generalized eigenpair `(l, a)` with `0 < l`, `l` the smallest generalized eigenvalue and simple (every
eigenvalue below `cS/S0` equals `l` with eigenvector a multiple of `a`), and the test function
`h = Σ a_n cos(c_n y)` symmetric decreasing on `[−L/2, L/2]` with `h(0) > 0`, for every `L > 0`.
-/

open Real Finset Matrix

namespace ConnesCvS.EvenGround

open PsdCert CertTools GenSpectral PolyPos UnimodalCert SineForm Autocorr

/-- `Uᵀ M U` over `ℤ`. -/
def qform (n : ℕ) (M : ℕ → ℕ → ℤ) (U : ℕ → ℤ) : ℤ := lsum n fun i => lsum n fun j => U i * M i j * U j
/-- `Σ |U_i|`. -/
def l1 (n : ℕ) (U : ℕ → ℤ) : ℤ := lsum n fun i => |U i|
/-- `Σ w_i U_i²`. -/
def wnorm (n : ℕ) (w U : ℕ → ℤ) : ℤ := lsum n fun i => w i * U i ^ 2
/-- `(M U)_k`. -/
def mv (n : ℕ) (M : ℕ → ℕ → ℤ) (U : ℕ → ℤ) (k : ℕ) : ℤ := lsum n fun j => M k j * U j
/-- `Σ_k (|(M U)_k − μS w_k U_k| + dS Σ|U|)²`. -/
def resid (n : ℕ) (M : ℕ → ℕ → ℤ) (w U : ℕ → ℤ) (μS : ℤ) (dS : ℕ) : ℤ :=
  lsum n fun k => (|mv n M U k - μS * w k * U k| + dS * l1 n U) ^ 2
/-- A vector on `Fin n`, extended by `0` to `ℕ`. -/
noncomputable def extV (n : ℕ) (a : Fin n → ℝ) : ℕ → ℝ := fun j => if h : j < n then a ⟨j, h⟩ else 0

lemma dot_mulVec_eq {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) (y : Fin n → ℝ) :
    y ⬝ᵥ (B *ᵥ y) = ∑ i, ∑ j, y i * B i j * y j := by
  simp only [dotProduct, mulVec, mul_sum]; exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

theorem ground_of_certs {N : ℕ} (M0 : ℕ → ℕ → ℤ) {S0 : ℕ} (hS0 : 0 < S0) (w : ℕ → ℤ) {wmin : ℤ}
    (hwmin : 0 < wmin) (hw : ∀ k < N + 1, wmin ≤ w k) (U : ℕ → ℤ) {dS : ℕ}
    {mS T1 σ1 ρ1 : ℤ} {L1 : List (List ℤ)} {D1 : List ℤ}
    (hc1 : certOKr (N + 1) (fun i j => T1 * (M0 i j - if i = j then mS * w i else 0)) L1 D1 σ1 ρ1 = true)
    (hT1 : 0 < T1) (hm0 : 0 < mS) (hg1 : (N + 1 : ℤ) * dS * T1 ≤ σ1 - (N + 1) * ρ1)
    {cS KS F2 T2 σ2 ρ2 : ℤ} {L2 : List (List ℤ)} {D2 : List ℤ}
    (hc2 : certOKr (N + 1) (fun i j => T2 * (F2 * (M0 i j - if i = j then cS * w i else 0) +
      KS * (w i * U i) * (w j * U j))) L2 D2 σ2 ρ2 = true)
    (hT2 : 0 < T2) (hF2 : 0 < F2) (hg2 : (N + 1 : ℤ) * dS * T2 * F2 ≤ σ2 - (N + 1) * ρ2)
    (hg3 : qform (N + 1) M0 U + dS * l1 (N + 1) U ^ 2 < cS * wnorm (N + 1) w U)
    {μS R2 : ℤ} (hμ : μS < cS) (hg4 : resid (N + 1) M0 w U μS dS ≤ wmin * R2)
    {eN eD : ℕ} (heD : 0 < eD) (he : R2 * eD ^ 2 ≤ eN ^ 2 * wmin * (cS - μS) ^ 2)
    {k : ℕ} {Mg : ℤ} (hck : check k (pcoef N U Mg) = true)
    (hmg : (eN : ℤ) * lsum (N + 1) (fun n => (n : ℤ) ^ 2) ≤ Mg * eD)
    (hend : (eN : ℤ) * (N + 1) < eD * lsum (N + 1) (fun n => (-1) ^ n * U n))
    (B : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) (hBs : B.IsSymm)
    (hB : ∀ i j : Fin (N + 1), |B i j - M0 i j / S0| ≤ dS / S0) {L : ℝ} (hL : 0 < L) :
    ∃ (l : ℝ) (a : Fin (N + 1) → ℝ), (∀ k, (B *ᵥ a) k = l * w k * a k) ∧ a ≠ 0 ∧ 0 < l ∧
      (∀ (l' : ℝ) (b : Fin (N + 1) → ℝ), (∀ k, (B *ᵥ b) k = l' * w k * b k) → b ≠ 0 →
        l ≤ l' ∧ (l' < cS / S0 → l' = l ∧ ∃ s : ℝ, b = s • a)) ∧
      SymmDecreasing (cut L (cosPoly L N (extV (N + 1) a))) ∧ 0 < cosPoly L N (extV (N + 1) a) 0 := by
  set S : ℝ := (S0 : ℝ) with hSdef
  have hS : 0 < S := Nat.cast_pos.mpr hS0
  set δ : ℝ := dS / S
  have hδ : 0 ≤ δ := by positivity
  set wr : Fin (N + 1) → ℝ := fun k => (w k : ℝ)
  have hwr : ∀ k : Fin (N + 1), (wmin : ℝ) ≤ wr k := fun k => by simp only [wr]; exact_mod_cast hw k k.2
  have hwminr : (0 : ℝ) < wmin := by exact_mod_cast hwmin
  have hwpos : ∀ k, 0 < wr k := fun k => hwminr.trans_le (hwr k)
  set ur : Fin (N + 1) → ℝ := fun k => (U k : ℝ)
  have hE : ∀ i j : Fin (N + 1), |B i j - M0 i j / S| ≤ δ := fun i j => by simpa [S, δ] using hB i j
  -- G1
  have G1 : ∀ y, (mS / S) * wdot wr y y ≤ y ⬝ᵥ (B *ᵥ y) := by
    intro y
    have h := quad_ge_of_certr hc1 (S := T1 * S) (by positivity) (δ := δ)
      (fun i j => B i j - if (i : ℕ) = j then mS / S * w i else 0) (fun i j => by
        have : (B i j - if (i : ℕ) = j then mS / S * w i else 0) -
            ((T1 * (M0 i j - if (i : ℕ) = j then mS * w i else 0) : ℤ) : ℝ) / (T1 * S) = B i j - M0 i j / S := by
          have hT : (T1 : ℝ) ≠ 0 := by exact_mod_cast hT1.ne'
          split_ifs <;> push_cast <;> field_simp <;> ring
        rw [this]; exact hE i j) y
    have hlhs : 0 ≤ ((σ1 - ((N + 1 : ℕ) : ℝ) * ρ1) / (T1 * S) - ((N + 1 : ℕ) : ℝ) * δ) := by
      have h1 : (((N + 1 : ℕ) : ℝ) * dS * T1) ≤ σ1 - ((N + 1 : ℕ) : ℝ) * ρ1 := by exact_mod_cast hg1
      have hT : (0 : ℝ) < T1 := by exact_mod_cast hT1
      rw [sub_nonneg, le_div_iff₀ (by positivity)]
      simp only [δ]; field_simp; nlinarith
    have hq : ∑ i, ∑ j, y i * (B i j - if (i : ℕ) = j then mS / S * w i else 0) * y j =
        y ⬝ᵥ (B *ᵥ y) - (mS / S) * wdot wr y y := by
      rw [dot_mulVec_eq, wdot, mul_sum, ← sum_sub_distrib]
      refine sum_congr rfl fun i _ => ?_
      simp_rw [mul_sub, sub_mul, sum_sub_distrib]
      congr 1
      simp only [Fin.val_inj, mul_ite, mul_zero, ite_mul, zero_mul, sum_ite_eq, mem_univ, ite_true, wr]; ring
    nlinarith [mul_nonneg hlhs (sum_nonneg fun i (_ : i ∈ univ) => sq_nonneg (y i))]
  -- G2
  have G2 : ∀ y, wdot wr ur y = 0 → (cS / S) * wdot wr y y ≤ y ⬝ᵥ (B *ᵥ y) := by
    intro y hy
    set K : ℝ := KS / (F2 * S)
    have hF : (F2 : ℝ) ≠ 0 := by exact_mod_cast hF2.ne'
    have hT : (T2 : ℝ) ≠ 0 := by exact_mod_cast hT2.ne'
    have hT2r : (0 : ℝ) < T2 := by exact_mod_cast hT2
    have hF2r : (0 : ℝ) < F2 := by exact_mod_cast hF2
    have h := quad_ge_of_certr hc2 (S := T2 * (F2 * S)) (by positivity) (δ := δ)
      (fun i j => B i j - (if (i : ℕ) = j then cS / S * w i else 0) + K * (w i * U i) * (w j * U j)) (fun i j => by
        have : (B i j - (if (i : ℕ) = j then cS / S * w i else 0) + K * (w i * U i) * (w j * U j)) -
            ((T2 * (F2 * (M0 i j - if (i : ℕ) = j then cS * w i else 0) + KS * (w i * U i) * (w j * U j)) : ℤ) : ℝ) /
              (T2 * (F2 * S)) = B i j - M0 i j / S := by
          simp only [K]; split_ifs <;> push_cast <;> field_simp <;> ring
        rw [this]; exact hE i j) y
    have hlhs : 0 ≤ ((σ2 - ((N + 1 : ℕ) : ℝ) * ρ2) / (T2 * (F2 * S)) - ((N + 1 : ℕ) : ℝ) * δ) := by
      have h1 : (((N + 1 : ℕ) : ℝ) * dS * T2 * F2) ≤ σ2 - ((N + 1 : ℕ) : ℝ) * ρ2 := by exact_mod_cast hg2
      have : (0 : ℝ) < T2 := by exact_mod_cast hT2
      have : (0 : ℝ) < F2 := by exact_mod_cast hF2
      rw [sub_nonneg, le_div_iff₀ (by positivity)]
      simp only [δ]; field_simp; nlinarith
    have hwU : ∑ i : Fin (N + 1), (w i * U i : ℝ) * y i = 0 := by
      rw [← hy, wdot]
    have hq : ∑ i : Fin (N + 1), ∑ j : Fin (N + 1), y i * (B i j - (if (i : ℕ) = j then cS / S * w i else 0) + K * (w i * U i) * (w j * U j)) * y j =
        y ⬝ᵥ (B *ᵥ y) - (cS / S) * wdot wr y y := by
      have hr1 : ∑ i : Fin (N + 1), ∑ j : Fin (N + 1), y i * (K * (w i * U i) * (w j * U j)) * y j =
          K * (∑ i : Fin (N + 1), (w i * U i : ℝ) * y i) * (∑ j : Fin (N + 1), (w j * U j : ℝ) * y j) := by
        rw [mul_assoc, sum_mul_sum, mul_sum]; refine sum_congr rfl fun i _ => ?_
        rw [mul_sum]; exact sum_congr rfl fun j _ => by ring
      have hsplit : ∀ i j : Fin (N + 1), y i * (B i j - (if (i : ℕ) = j then cS / S * w i else 0) +
          K * (w i * U i) * (w j * U j)) * y j = y i * B i j * y j -
          y i * (if (i : ℕ) = j then cS / S * w i else 0) * y j + y i * (K * (w i * U i) * (w j * U j)) * y j :=
        fun i j => by ring
      simp_rw [hsplit, sum_add_distrib, sum_sub_distrib]
      simp only [hr1, hwU, mul_zero, add_zero]
      rw [← dot_mulVec_eq, wdot, mul_sum]
      congr 1
      refine sum_congr rfl fun i _ => ?_
      simp only [Fin.val_inj, mul_ite, mul_zero, ite_mul, zero_mul, sum_ite_eq, mem_univ, ite_true, wr]; ring
    nlinarith [mul_nonneg hlhs (sum_nonneg fun i (_ : i ∈ univ) => sq_nonneg (y i))]
  -- integer facts
  have hqf : ∑ i : Fin (N + 1), ∑ j : Fin (N + 1), ur i * ((M0 i j : ℝ) / S) * ur j = (qform (N + 1) M0 U : ℝ) / S := by
    have := isum2_cast (n := N + 1) (fun i j => U i * M0 i j * U j)
    rw [qform, ← this, sum_div]; refine sum_congr rfl fun i _ => ?_
    rw [sum_div]; exact sum_congr rfl fun j _ => by simp only [ur]; push_cast; ring
  have hl1 : ∑ i : Fin (N + 1), |ur i| = (l1 (N + 1) U : ℝ) := by
    rw [l1, ← isum_cast]; exact sum_congr rfl fun i _ => by simp [ur]
  have hwn : wdot wr ur ur = (wnorm (N + 1) w U : ℝ) := by
    rw [wnorm, ← isum_cast, wdot]; exact sum_congr rfl fun i _ => by simp [wr, ur]; ring
  -- G3
  have G3 : ur ⬝ᵥ (B *ᵥ ur) < (cS / S) * wdot wr ur ur := by
    have herr := quad_abs_err ur (fun i j => B i j - M0 i j / S) hE
    have hsp : ur ⬝ᵥ (B *ᵥ ur) = ∑ i : Fin (N + 1), ∑ j : Fin (N + 1), ur i * ((M0 i j : ℝ) / S) * ur j +
        ∑ i : Fin (N + 1), ∑ j : Fin (N + 1), ur i * (B i j - M0 i j / S) * ur j := by
      rw [dot_mulVec_eq, ← sum_add_distrib]; refine sum_congr rfl fun i _ => ?_
      rw [← sum_add_distrib]; exact sum_congr rfl fun j _ => by ring
    rw [hsp, hqf, hwn]; rw [hl1] at herr
    have h3 : ((qform (N + 1) M0 U + dS * l1 (N + 1) U ^ 2 : ℤ) : ℝ) < ((cS * wnorm (N + 1) w U : ℤ) : ℝ) := by exact_mod_cast hg3
    push_cast at h3
    have : (qform (N + 1) M0 U : ℝ) / S + δ * (l1 (N + 1) U : ℝ) ^ 2 < cS / S * wnorm (N + 1) w U := by
      simp only [δ]; rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_lt_div_iff_of_pos_right hS]; linarith
    linarith [le_abs_self (∑ i : Fin (N + 1), ∑ j : Fin (N + 1), ur i * (B i j - M0 i j / S) * ur j)]
  -- G4
  have hR2 : 0 ≤ R2 := by
    have : 0 ≤ resid (N + 1) M0 w U μS dS := by
      rw [resid, lsum_eq]; exact sum_nonneg fun k _ => sq_nonneg _
    nlinarith
  set R : ℝ := Real.sqrt ((R2 : ℝ) / S ^ 2)
  have hRsq : R ^ 2 = (R2 : ℝ) / S ^ 2 := Real.sq_sqrt (by positivity)
  have G4 : ∑ k, ((B *ᵥ ur) k - (μS / S) * wr k * ur k) ^ 2 / wr k ≤ R ^ 2 := by
    rw [hRsq]
    have hk : ∀ k : Fin (N + 1), |(B *ᵥ ur) k - (μS / S) * wr k * ur k| ≤
        ((|mv (N + 1) M0 U k - μS * w k * U k| + dS * l1 (N + 1) U : ℤ) : ℝ) / S := by
      intro k
      have hmv : ((mv (N + 1) M0 U k : ℤ) : ℝ) = ∑ j : Fin (N + 1), (M0 k j : ℝ) * ur j := by
        rw [mv, ← isum_cast]; exact sum_congr rfl fun j _ => by simp [ur]
      have hBk : |(B *ᵥ ur) k - (mv (N + 1) M0 U k : ℝ) / S| ≤ δ * l1 (N + 1) U := by
        rw [hmv, ← hl1, mulVec, dotProduct, sum_div, ← sum_sub_distrib, mul_sum]
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
        rw [show B k j * ur j - (M0 k j : ℝ) * ur j / S = (B k j - M0 k j / S) * ur j by ring, abs_mul]
        exact mul_le_mul_of_nonneg_right (hE k j) (abs_nonneg _)
      push_cast
      have : (B *ᵥ ur) k - (μS / S) * wr k * ur k = ((mv (N + 1) M0 U k : ℝ) - μS * w k * U k) / S +
          ((B *ᵥ ur) k - (mv (N + 1) M0 U k : ℝ) / S) := by simp only [wr, ur]; field_simp; ring
      rw [this]
      refine (abs_add_le _ _).trans ?_
      rw [abs_div, abs_of_pos hS, add_div]
      have : δ * (l1 (N + 1) U : ℝ) = (dS : ℝ) * l1 (N + 1) U / S := by simp only [δ]; ring
      linarith
    calc ∑ k, ((B *ᵥ ur) k - (μS / S) * wr k * ur k) ^ 2 / wr k
        ≤ ∑ k : Fin (N + 1), (((|mv (N + 1) M0 U k - μS * w k * U k| + dS * l1 (N + 1) U : ℤ) : ℝ) / S) ^ 2 / wmin := by
          refine sum_le_sum fun k _ => ?_
          have h1 := hk k
          have h2 : ((B *ᵥ ur) k - (μS / S) * wr k * ur k) ^ 2 ≤
              (((|mv (N + 1) M0 U k - μS * w k * U k| + dS * l1 (N + 1) U : ℤ) : ℝ) / S) ^ 2 := by
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
          calc _ ≤ (((|mv (N + 1) M0 U k - μS * w k * U k| + dS * l1 (N + 1) U : ℤ) : ℝ) / S) ^ 2 / wr k :=
                div_le_div_of_nonneg_right h2 (hwpos k).le
            _ ≤ _ := div_le_div_of_nonneg_left (sq_nonneg _) hwminr (hwr k)
      _ = (resid (N + 1) M0 w U μS dS : ℝ) / S ^ 2 / wmin := by
          rw [resid, ← isum_cast, ← sum_div]
          congr 1; rw [sum_div]; exact sum_congr rfl fun k _ => by push_cast; rw [div_pow]
      _ ≤ (R2 : ℝ) / S ^ 2 := by
          rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
          have : (resid (N + 1) M0 w U μS dS : ℝ) ≤ wmin * R2 := by exact_mod_cast hg4
          nlinarith [sq_nonneg S]
  -- the ground state
  have hBsym : B.IsSymm := hBs
  obtain ⟨l, a, hla, hane, hml, hlc, hmin, hdk⟩ := gen_simple_ground B hBsym wr hwpos ur (m := mS / S) (c := cS / S)
    (μ := μS / S) (R := R) G1 G2 G3 (by rw [div_lt_div_iff_of_pos_right hS]; exact_mod_cast hμ) G4
  have hmr : (0 : ℝ) < mS := by exact_mod_cast hm0
  have hl0 : 0 < l := lt_of_lt_of_le (by positivity) hml
  refine ⟨l, a, hla, hane, hl0, hmin, ?_⟩
  -- sup bound from the Davis–Kahan enclosure
  have hμr : (μS : ℝ) < cS := by exact_mod_cast hμ
  have hcm : 0 < (cS : ℝ) - μS := by linarith
  set e : ℝ := (eN : ℝ) / eD
  have heDr : (0 : ℝ) < eD := by exact_mod_cast heD
  have hsup : ∀ j : Fin (N + 1), |a j - U j / 1| ≤ e := by
    intro j
    have h1 : wdot wr (ur - a) (ur - a) * ((cS / S) - (μS / S)) ^ 2 ≤ R2 / S ^ 2 := by rw [← hRsq]; exact hdk
    have h2 : (wmin : ℝ) * (ur j - a j) ^ 2 ≤ wdot wr (ur - a) (ur - a) := by
      rw [wdot]
      calc (wmin : ℝ) * (ur j - a j) ^ 2 ≤ wr j * (ur - a) j * (ur - a) j := by
            simp only [Pi.sub_apply]
            nlinarith [hwr j, sq_nonneg (ur j - a j)]
        _ ≤ _ := single_le_sum (f := fun k => wr k * (ur - a) k * (ur - a) k)
              (fun k _ => by rw [mul_assoc]; exact mul_nonneg (hwpos k).le (mul_self_nonneg _)) (mem_univ j)
    have h3 : ((cS / S) - (μS / S)) ^ 2 = ((cS : ℝ) - μS) ^ 2 / S ^ 2 := by field_simp
    rw [h3] at h1
    have h4 : (wmin : ℝ) * (ur j - a j) ^ 2 * ((cS : ℝ) - μS) ^ 2 ≤ R2 := by
      have := mul_le_mul_of_nonneg_right h2 (div_nonneg (sq_nonneg ((cS : ℝ) - μS)) (sq_nonneg S))
      have h5 := this.trans h1
      rw [mul_div_assoc', div_le_div_iff_of_pos_right (by positivity)] at h5; linarith
    have h6 : (R2 : ℝ) * eD ^ 2 ≤ eN ^ 2 * wmin * ((cS : ℝ) - μS) ^ 2 := by exact_mod_cast he
    have he0 : 0 ≤ e := by positivity
    have hpos : 0 < (wmin : ℝ) * ((cS : ℝ) - μS) ^ 2 := by positivity
    have h8 : ((wmin : ℝ) * ((cS : ℝ) - μS) ^ 2) * ((ur j - a j) ^ 2 * (eD : ℝ) ^ 2) ≤
        ((wmin : ℝ) * ((cS : ℝ) - μS) ^ 2) * (eN : ℝ) ^ 2 :=
      calc ((wmin : ℝ) * ((cS : ℝ) - μS) ^ 2) * ((ur j - a j) ^ 2 * (eD : ℝ) ^ 2)
          = ((wmin : ℝ) * (ur j - a j) ^ 2 * ((cS : ℝ) - μS) ^ 2) * (eD : ℝ) ^ 2 := by ring
        _ ≤ (R2 : ℝ) * (eD : ℝ) ^ 2 := mul_le_mul_of_nonneg_right h4 (sq_nonneg _)
        _ ≤ (eN : ℝ) ^ 2 * wmin * ((cS : ℝ) - μS) ^ 2 := h6
        _ = _ := by ring
    have h7 : (ur j - a j) ^ 2 ≤ e ^ 2 := by
      have := le_of_mul_le_mul_left h8 hpos
      simp only [e, div_pow]; rw [le_div_iff₀ (by positivity)]; exact this
    rw [div_one, abs_sub_comm]
    exact abs_le.mpr (abs_le_of_sq_le_sq' h7 he0)
  refine unimodal_of_check (A := U) (D := 1) (M := Mg) (e := e) hL one_pos hck ?_ ?_ ?_
  · intro m hm
    have hm' : m < N + 1 := mem_range.mp hm
    simp only [extV, hm', ↓reduceDIte]; exact hsup ⟨m, hm'⟩
  · have : ((eN * lsum (N + 1) (fun n => (n : ℤ) ^ 2) : ℤ) : ℝ) ≤ ((Mg * eD : ℤ) : ℝ) := by exact_mod_cast hmg
    push_cast at this
    rw [lsum_eq] at this; push_cast at this
    rw [div_one, div_mul_eq_mul_div, div_le_iff₀ heDr]; linarith
  · have : ((eN * (N + 1) : ℤ) : ℝ) < ((eD * lsum (N + 1) (fun n => (-1) ^ n * U n) : ℤ) : ℝ) := by exact_mod_cast hend
    push_cast at this
    rw [lsum_eq] at this; push_cast at this
    simp only [div_one]
    rw [div_mul_eq_mul_div, div_lt_iff₀ heDr]; linarith

end ConnesCvS.EvenGround
