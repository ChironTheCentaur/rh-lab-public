import ConnesCvS.EntryClosedX3
import ConnesCvS.WeilGround
import ConnesCvS.WindowEnd

/-!
# Connes x = 3, Lean rung XL-1: the x = 3 form is a CvS matrix, its ground state, and E0 at x = 3

This is `WeilCvS` + `WeilGround` at `L = log 3`.
The new piece is the prime term `−√2 log 2 (F1 + F2)(log 2)/2` of `EntryClosedX3.Bclosed3`: off the diagonal it is the
displacement entry `P2 sP3 n m` of `sP3 k = √2 log 2 sin(c_k log 2)/(2π)` (`prime_off`), the same algebra as the sine
moments (`WeilCvS.alg_Ik` with `sin(c_k log 2)` in place of `S_b(c_k)`). So with `L = log 3`, `c_k = 2πk/L`,

    bPos3 k = 8 sinh²(L/4) k/(L(c_k² + 1/4)) + (S_{1/2}(c_k) + Σ_j S_{2j+5/2}(c_k))/π + √2 log 2 sin(c_k log 2)/(2π),

and the diagonal `aW3` is read off `Bclosed3` as at x = 2.

| Lean name | statement |
|---|---|
| **`bclosed3_cvs`** | every `n, m : ℕ`: `(2/L) σ Bclosed3 n m = cvsMatrix aW3 bW3 n m + cvsMatrix aW3 bW3 n (−m)` |
| `bent3_cvs` | the same with `(Bent (log 3) n m).re` |
| `heig_of_weilEig3` | Connes's x = 3 eigen-equation `WeilEig3` for even `ξ` is the CvS eigen-equation of `cvsMatrix aW3 bW3` |
| **`weil_ground3_exists`** | every `N`: an even `ξ ≠ 0`, `ξ_0 ≥ 0`, `WeilEig3 N ξ μ` at the least eigenvalue `μ` of `SW3 N` |
| `H3X3` | named Prop: H3 at x = 3 for every `N ≥ 1` (`OddPD N aW3 bW3 μ` for the least eigenvalue `μ`) |
| **`eN_ne_zero_x3`** | every `N ≥ 1`: the x = 3 ground state has window-end value `e_N = s/2 ≠ 0`, given `H3X3` |

Float spot check of the normalisation (not a certificate): `bPos3 k` from the formula above agrees with
`weil_matrix.WeilData(3, ·)` `b_k` to 15 digits at k = 1, 2, 3, 7 (computation record). No `sorry`, no new axiom.
-/

open Real Finset Matrix

noncomputable section

namespace ConnesCvS.WeilCvSX3

open EntryClosed EntryClosedX3 WeilBilinear SineForm WindowSign EveryNX2 WeilCvS WeilGround

/-! ## The CCM entries at x = 3 in closed form -/

/-- The sine moment `S_b(c_k)` at `L = log 3`. -/
def SS3 (b : ℝ) (k : ℕ) : ℝ := Sf b (cc (Real.log 3) k) (Real.exp (-(b * Real.log 3)))

/-- The pole part of `b_k` at `L = log 3`. -/
def bPole3 (k : ℕ) : ℝ := 8 * Real.sinh (Real.log 3 / 4) ^ 2 * k / (Real.log 3 * (cc (Real.log 3) k ^ 2 + 1 / 4))

/-- The prime part of `b_k`: the `p = 2` term at `L = log 3`. -/
def sP3 (k : ℕ) : ℝ := Real.sqrt 2 * Real.log 2 * Real.sin (cc (Real.log 3) k * Real.log 2) / (2 * π)

/-- **`b_k` of Connes's x = 3 matrix in closed form** (`k ≥ 0`). -/
def bPos3 (k : ℕ) : ℝ := bPole3 k + (SS3 (1 / 2) k + ∑' j : ℕ, SS3 (2 * j + 5 / 2) k) / π + sP3 k

/-- `b` extended oddly to `ℤ`. -/
def bW3 (i : ℤ) : ℝ := if 0 ≤ i then bPos3 i.toNat else -bPos3 (-i).toNat

/-- The diagonal `a` of Connes's x = 3 matrix, read off `Bclosed3`. -/
def aW3 (i : ℤ) : ℝ :=
  if i = 0 then Bclosed3 0 0 / Real.log 3
  else 2 / Real.log 3 * Bclosed3 i.natAbs i.natAbs - bPos3 i.natAbs / i.natAbs

/-! ## Basic facts -/

lemma cc3_eq (k : ℕ) : cc (Real.log 3) k = (2 * π / Real.log 3) * k := by unfold cc; ring

lemma SS3_zero (b : ℝ) : SS3 b 0 = 0 := by simp [SS3, Sf, cc]

lemma bPos3_zero : bPos3 0 = 0 := by simp [bPos3, bPole3, SS3_zero, sP3, cc]

lemma bW3_nat (n : ℕ) : bW3 n = bPos3 n := by simp [bW3]

lemma bW3_neg_nat (n : ℕ) : bW3 (-(n : ℤ)) = -bPos3 n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [bW3, bPos3_zero]
  · have : ¬ (0 ≤ -(n : ℤ)) := by omega
    unfold bW3; rw [if_neg this]; simp

theorem bW3_odd (i : ℤ) : bW3 (-i) = -bW3 i := by
  rcases le_or_gt 0 i with h | h
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le h
    rw [bW3_neg_nat, bW3_nat]
  · obtain ⟨n, hn⟩ : ∃ n : ℕ, i = -(n : ℤ) := ⟨(-i).toNat, by omega⟩
    subst hn
    rw [neg_neg, bW3_neg_nat, bW3_nat, neg_neg]

theorem aW3_even (i : ℤ) : aW3 (-i) = aW3 i := by
  unfold aW3; simp [Int.natAbs_neg]

theorem summable_SS3 (k : ℕ) : Summable fun j : ℕ => SS3 (2 * j + 5 / 2) k := by
  set c := cc (Real.log 3) k
  have hs : Summable fun j : ℕ => |c| * (1 / ((j : ℝ) + 1) ^ 2) := by
    refine Summable.mul_left _ ?_
    have := (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)
    simpa using this
  refine Summable.of_norm_bounded hs fun j => ?_
  rw [Real.norm_eq_abs]
  have hb : (0 : ℝ) < 2 * j + 5 / 2 := by positivity
  have hE0 : 0 ≤ Real.exp (-((2 * (j : ℝ) + 5 / 2) * Real.log 3)) := (Real.exp_pos _).le
  have hE1 : Real.exp (-((2 * (j : ℝ) + 5 / 2) * Real.log 3)) ≤ 1 := by
    rw [Real.exp_le_one_iff]; nlinarith [log3_pos]
  refine (abs_Sf_le hb hE0 hE1).trans ?_
  rw [mul_one_div]
  apply div_le_div_of_nonneg_left (abs_nonneg _) (by positivity)
  have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  nlinarith

theorem summable_SS3_fun (k : ℕ) : Summable fun j : ℕ => SS3 (2 * (j : ℝ) + 5 / 2) k := summable_SS3 k

/-! ## Off-diagonal entries are displacement entries -/

/-- The off-diagonal `Ik` entry at `L = log 3`. -/
theorem Ik_off3 {n m : ℕ} (h : n ≠ m) (b : ℝ) :
    2 / Real.log 3 * (-1) ^ (n + m) * Ik (Real.log 3) n m b = -(1 / π) * P2 (SS3 b) n m := by
  have h00 : ¬ (n = 0 ∧ m = 0) := fun ⟨h1, h2⟩ => h (h1.trans h2.symm)
  unfold Ik P2 SS3
  rw [if_neg h00, if_neg h]
  simp only [cc3_eq]
  have e1 : 2 * π / Real.log 3 * n + 2 * π / Real.log 3 * m = 2 * π / Real.log 3 * ((n : ℝ) + m) := by ring
  have e2 : 2 * π / Real.log 3 * n - 2 * π / Real.log 3 * m = 2 * π / Real.log 3 * ((n : ℝ) - m) := by ring
  rw [e1, e2]
  exact alg_Ik (A := Sf b (2 * π / Real.log 3 * n) (Real.exp (-(b * Real.log 3))))
    (B := Sf b (2 * π / Real.log 3 * m) (Real.exp (-(b * Real.log 3)))) (sigma_sq n m) log3_pos.ne' (nm_ne h)
    (nm_add_ne h)

/-- The off-diagonal pole entry at `L = log 3`. -/
theorem pole_off3 {n m : ℕ} (h : n ≠ m) :
    2 / Real.log 3 * (-1) ^ (n + m) * poleR (Real.log 3) n m = P2 bPole3 n m := by
  unfold poleR P2 bPole3
  simp only [cc3_eq]
  have hn : (2 * π / Real.log 3 * n) ^ 2 + 1 / 4 ≠ 0 := by positivity
  have hm : (2 * π / Real.log 3 * m) ^ 2 + 1 / 4 ≠ 0 := by positivity
  rw [alg_pole (sigma_sq n m) log3_pos.ne' (nm_ne h) (nm_add_ne h) hn hm]

/-- **The off-diagonal prime entry** (the new piece at x = 3): `−√2 log 2 (F1 + F2)(log 2)/2` is `P2 sP3`. -/
theorem prime_off {n m : ℕ} (h : n ≠ m) :
    2 / Real.log 3 * (-1) ^ (n + m) *
        (-(Real.sqrt 2 * Real.log 2 * ((F1 (Real.log 3) n m (Real.log 2) + F2 (Real.log 3) n m (Real.log 2)) / 2))) =
      P2 sP3 n m := by
  have h00 : ¬ (n = 0 ∧ m = 0) := fun ⟨h1, h2⟩ => h (h1.trans h2.symm)
  have key : 2 / Real.log 3 * (-1) ^ (n + m) *
      (F1 (Real.log 3) n m (Real.log 2) + F2 (Real.log 3) n m (Real.log 2)) =
      -(1 / π) * P2 (fun k => Real.sin (cc (Real.log 3) k * Real.log 2)) n m := by
    unfold F1 F2 P2
    rw [if_neg h00, if_neg h]
    simp only [cc3_eq]
    have e1 : 2 * π / Real.log 3 * n + 2 * π / Real.log 3 * m = 2 * π / Real.log 3 * ((n : ℝ) + m) := by ring
    have e2 : 2 * π / Real.log 3 * n - 2 * π / Real.log 3 * m = 2 * π / Real.log 3 * ((n : ℝ) - m) := by ring
    rw [e1, e2]
    exact alg_Ik (A := Real.sin (2 * π / Real.log 3 * n * Real.log 2))
      (B := Real.sin (2 * π / Real.log 3 * m * Real.log 2)) (sigma_sq n m) log3_pos.ne' (nm_ne h) (nm_add_ne h)
  have e : 2 / Real.log 3 * (-1) ^ (n + m) *
      (-(Real.sqrt 2 * Real.log 2 * ((F1 (Real.log 3) n m (Real.log 2) + F2 (Real.log 3) n m (Real.log 2)) / 2))) =
      -(Real.sqrt 2 * Real.log 2 / 2) * (2 / Real.log 3 * (-1) ^ (n + m) *
        (F1 (Real.log 3) n m (Real.log 2) + F2 (Real.log 3) n m (Real.log 2))) := by ring
  rw [e, key]
  unfold P2 sP3
  have hπ := Real.pi_ne_zero
  field_simp

lemma P2_comb3 (f g h p : ℕ → ℝ) (n m : ℕ) :
    P2 (fun k => f k + (g k + h k) / π + p k) n m = P2 f n m + (P2 g n m + P2 h n m) / π + P2 p n m := by
  unfold P2; ring

lemma k0_off3 {n m : ℕ} (h : n ≠ m) : k0 (Real.log 3) n m = 0 := by
  have h00 : ¬ (n = 0 ∧ m = 0) := fun ⟨h1, h2⟩ => h (h1.trans h2.symm)
  simp [k0, h00, h]

/-- Off the diagonal: `(2/L) σ Bclosed3 n m = P2 bPos3 n m`. -/
theorem bclosed3_off {n m : ℕ} (h : n ≠ m) :
    2 / Real.log 3 * (-1) ^ (n + m) * Bclosed3 n m = P2 bPos3 n m := by
  have hsum : Summable fun j : ℕ => Ik (Real.log 3) n m (2 * j + 5 / 2) := by
    have hI : ∀ j : ℕ, Ik (Real.log 3) n m (2 * j + 5 / 2) =
        -(Real.log 3 / 2 * (-1) ^ (n + m)) * (1 / π) * P2 (SS3 (2 * j + 5 / 2)) n m := by
      intro j
      have := Ik_off3 h (2 * j + 5 / 2)
      have hσ := sigma_sq n m
      have hL := log3_pos.ne'
      calc Ik (Real.log 3) n m (2 * j + 5 / 2)
          = (Real.log 3 / 2 * (-1) ^ (n + m)) * (2 / Real.log 3 * (-1) ^ (n + m) *
              Ik (Real.log 3) n m (2 * j + 5 / 2)) := by
            have h1 : Real.log 3 / 2 * (-1) ^ (n + m) * (2 / Real.log 3 * (-1) ^ (n + m)) = 1 := by
              calc Real.log 3 / 2 * (-1) ^ (n + m) * (2 / Real.log 3 * (-1) ^ (n + m))
                  = ((-1 : ℝ) ^ (n + m) * (-1) ^ (n + m)) * (Real.log 3 / 2 * (2 / Real.log 3)) := by ring
                _ = 1 := by rw [hσ]; field_simp
            rw [← mul_assoc, h1, one_mul]
        _ = _ := by rw [this]; ring
    simp_rw [hI]
    refine Summable.mul_left _ ?_
    unfold P2
    exact (((summable_SS3 n).sub (summable_SS3 m)).div_const _).add
      (((summable_SS3 n).add (summable_SS3 m)).div_const _)
  unfold Bclosed3
  simp only [k0_off3 h, mul_zero, zero_div, zero_sub, add_zero]
  rw [tsum_neg]
  have e : ∀ w x y z : ℝ, 2 / Real.log 3 * (-1) ^ (n + m) * (w - x - y + -z) =
      2 / Real.log 3 * (-1) ^ (n + m) * w + 2 / Real.log 3 * (-1) ^ (n + m) * (-x) -
        2 / Real.log 3 * (-1) ^ (n + m) * y - 2 / Real.log 3 * (-1) ^ (n + m) * z := by
    intro w x y z; ring
  rw [e, pole_off3 h, prime_off h, Ik_off3 h, ← tsum_mul_left]
  simp_rw [Ik_off3 h]
  unfold bPos3
  rw [P2_comb3, P2_tsum summable_SS3_fun]
  rw [tsum_mul_left]
  ring

/-- **The even block of `cvsMatrix aW3 bW3` is Connes's x = 3 Weil form**, every `n, m : ℕ`. -/
theorem bclosed3_cvs (n m : ℕ) :
    2 / Real.log 3 * (-1) ^ (n + m) * Bclosed3 n m =
      cvsMatrix aW3 bW3 n m + cvsMatrix aW3 bW3 n (-(m : ℤ)) := by
  have hL := log3_pos.ne'
  rcases eq_or_ne n m with rfl | h
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [cvsMatrix, aW3]; ring
    · have hne : (n : ℤ) ≠ -(n : ℤ) := by omega
      have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
      have hn0 : (n : ℤ) ≠ 0 := by exact_mod_cast hn.ne'
      have hσ : (-1 : ℝ) ^ (n + n) = 1 := by rw [← two_mul, pow_mul]; norm_num
      simp only [cvsMatrix, if_pos rfl, if_neg hne, bW3_nat, bW3_neg_nat, hσ]
      unfold aW3
      rw [if_neg hn0, Int.natAbs_natCast]
      push_cast
      field_simp
      ring
  · have h1 : (n : ℤ) ≠ (m : ℤ) := by exact_mod_cast h
    have h2 : (n : ℤ) ≠ -(m : ℤ) := by
      intro h'; apply h; omega
    rw [bclosed3_off h]
    simp only [cvsMatrix, if_neg h1, if_neg h2, bW3_nat, bW3_neg_nat, P2]
    push_cast
    ring

/-- `bclosed3_cvs` with Connes's form itself, `Bent (log 3) n m`. -/
theorem bent3_cvs (n m : ℕ) :
    2 / Real.log 3 * (-1) ^ (n + m) * (Bent (Real.log 3) n m).re =
      cvsMatrix aW3 bW3 n m + cvsMatrix aW3 bW3 n (-(m : ℤ)) := by
  rw [Bent_log3_closed, Complex.ofReal_re, bclosed3_cvs]

/-! ## Connes's x = 3 eigen-equation -/

/-- `(2/L) σ Re Bent(n, m)` at `L = log 3`: the entry `q(n, m) + q(n, −m)` (`bent3_cvs`). -/
def Bq3 (n m : ℕ) : ℝ := 2 / Real.log 3 * (-1) ^ (n + m) * (Bent (Real.log 3) n m).re

/-- **Connes's x = 3 eigen-equation at truncation `N`, for an even vector**, in the entries of Connes's form. -/
def WeilEig3 (N : ℕ) (ξ : ℤ → ℝ) (μ : ℝ) : Prop :=
  ∀ n : ℕ, n ≤ N → Bq3 n 0 / 2 * ξ 0 + ∑ m ∈ Finset.Icc 1 N, Bq3 n m * ξ m = μ * ξ n

theorem qapply_nat3 {N : ℕ} {ξ : ℤ → ℝ} (hξ : ∀ i ∈ idx N, ξ (-i) = ξ i) (n : ℕ) :
    qapply N aW3 bW3 ξ n = Bq3 n 0 / 2 * ξ 0 + ∑ m ∈ Finset.Icc 1 N, Bq3 n m * ξ m := by
  unfold qapply
  rw [sum_idx_split]
  have h0 : Bq3 n 0 = 2 * cvsMatrix aW3 bW3 n 0 := by
    unfold Bq3; rw [bent3_cvs]; simp; ring
  rw [h0]
  congr 1
  · ring
  · have e : ∀ j ∈ pos N, cvsMatrix aW3 bW3 n j * ξ j + cvsMatrix aW3 bW3 n (-j) * ξ (-j) =
        (cvsMatrix aW3 bW3 n j + cvsMatrix aW3 bW3 n (-j)) * ξ j := by
      intro j hj
      have hji : j ∈ idx N := by simp only [pos, idx, Finset.mem_Icc] at hj ⊢; omega
      rw [hξ j hji]; ring
    rw [Finset.sum_congr rfl e, sum_pos_eq N (fun j => (cvsMatrix aW3 bW3 n j + cvsMatrix aW3 bW3 n (-j)) * ξ j)]
    refine Finset.sum_congr rfl fun m _ => ?_
    unfold Bq3; rw [bent3_cvs]

/-- Connes's x = 3 eigen-equation for an even `ξ` is the CvS eigen-equation of `cvsMatrix aW3 bW3`. -/
theorem heig_of_weilEig3 {N : ℕ} {ξ : ℤ → ℝ} {μ : ℝ} (hξ : ∀ i ∈ idx N, ξ (-i) = ξ i) (hW : WeilEig3 N ξ μ) :
    ∀ i ∈ idx N, qapply N aW3 bW3 ξ i = μ * ξ i := by
  intro i hi
  have hb : ∀ n : ℕ, (n : ℤ) ∈ idx N → qapply N aW3 bW3 ξ n = μ * ξ n := by
    intro n hn
    have hnN : n ≤ N := by simp only [idx, Finset.mem_Icc] at hn; omega
    rw [qapply_nat3 hξ n, hW n hnN]
  rcases le_or_gt 0 i with h | h
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le h
    exact hb n hi
  · obtain ⟨n, hn⟩ : ∃ n : ℕ, i = -(n : ℤ) := ⟨(-i).toNat, by omega⟩
    subst hn
    have hn' : (n : ℤ) ∈ idx N := by simp only [idx, Finset.mem_Icc] at hi ⊢; omega
    rw [qapply_neg aW3_even bW3_odd hξ, hb n hn', hξ _ hn']

/-! ## The ground state at x = 3 -/

lemma Bq3_symm (n m : ℕ) : Bq3 n m = Bq3 m n := by
  unfold Bq3; rw [Bent_symm, add_comm]

/-- The symmetrised truncated x = 3 form: `S_nm = w_n w_m Bq3 n m`, `0 ≤ n, m ≤ N`. -/
def SW3 (N : ℕ) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ := fun i j => wS i * wS j * Bq3 i j

theorem SW3_herm (N : ℕ) : (SW3 N).IsHermitian := by
  ext i j
  simp only [conjTranspose_apply, star_trivial, SW3, Bq3_symm]
  ring

/-- An eigenvector of `SW3 N` gives Connes's x = 3 eigen-equation. -/
theorem weilEig3_of_SW3 {N : ℕ} {η : Fin (N + 1) → ℝ} {μ : ℝ} (h : SW3 N *ᵥ η = μ • η) :
    WeilEig3 N (liftXi N η) μ := by
  intro n hn
  have hrow := congrFun h ⟨n, Nat.lt_succ_of_le hn⟩
  simp only [mulVec, dotProduct, SW3, Pi.smul_apply, smul_eq_mul] at hrow
  have e : ∀ j : Fin (N + 1), wS n * wS j * Bq3 n j * η j =
      (fun k : ℕ => wS n * wS k * Bq3 n k * etaN N η k) j := fun j => by simp only [etaN_fin]
  rw [Finset.sum_congr rfl fun j _ => e j, sum_fin_eq N (fun k : ℕ => wS n * wS k * Bq3 n k * etaN N η k)] at hrow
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
  have hsum : ∑ m ∈ Finset.Icc 1 N, wS n * wS m * Bq3 n m * etaN N η m =
      wS n * ∑ m ∈ Finset.Icc 1 N, Bq3 n m * (etaN N η m / wS m) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [hwm m hm]; ring
  rw [hsum, hw0] at hrow
  rw [liftXi_zero, hw0]
  have hinv : 1 / Real.sqrt 2 = Real.sqrt 2 / 2 := by
    rw [div_eq_div_iff hs.ne' two_ne_zero]; linarith
  rw [hinv] at hrow ⊢
  set X := ∑ m ∈ Finset.Icc 1 N, Bq3 n m * (etaN N η m / wS m)
  have e1 : Bq3 n 0 / 2 * (etaN N η 0 / (Real.sqrt 2 / 2)) = Real.sqrt 2 / 2 * Bq3 n 0 * etaN N η 0 := by
    calc Bq3 n 0 / 2 * (etaN N η 0 / (Real.sqrt 2 / 2)) = Bq3 n 0 * etaN N η 0 * (1 / Real.sqrt 2) := by
          field_simp
      _ = _ := by rw [hinv]; ring
  rw [e1, mul_div_assoc', eq_div_iff hw.ne', ← hrow]
  ring

/-- **Connes's x = 3 form has a ground state at every truncation `N`.** -/
theorem weil_ground3_exists (N : ℕ) :
    ∃ (ξ : ℤ → ℝ) (μ : ℝ), (∀ i : ℤ, ξ (-i) = ξ i) ∧ WeilEig3 N ξ μ ∧ (∃ i ∈ idx N, ξ i ≠ 0) ∧ 0 ≤ ξ 0 ∧
      ∀ j, μ ≤ (SW3_herm N).eigenvalues j := by
  obtain ⟨j0, -, hj0⟩ := Finset.exists_min_image Finset.univ (SW3_herm N).eigenvalues Finset.univ_nonempty
  set μ := (SW3_herm N).eigenvalues j0
  set v : Fin (N + 1) → ℝ := ⇑((SW3_herm N).eigenvectorBasis j0) with hvdef
  have hv : SW3 N *ᵥ v = μ • v := (SW3_herm N).mulVec_eigenvectorBasis j0
  have hv0 : ∃ k, v k ≠ 0 := by
    by_contra hc
    push Not at hc
    have hn := (SW3_herm N).eigenvectorBasis.orthonormal.1 j0
    have hz : (SW3_herm N).eigenvectorBasis j0 = 0 := by
      ext k; exact hc k
    rw [hz, norm_zero] at hn
    exact zero_ne_one hn
  set sg : ℝ := if v 0 < 0 then -1 else 1 with hsg
  have hsg0 : sg ≠ 0 := by rw [hsg]; split_ifs <;> norm_num
  set η : Fin (N + 1) → ℝ := sg • v with hηdef
  have hη : SW3 N *ᵥ η = μ • η := by rw [hηdef, mulVec_smul, hv, smul_comm]
  refine ⟨liftXi N η, μ, liftXi_even N η, weilEig3_of_SW3 hη, ?_, ?_, fun j => hj0 j (Finset.mem_univ _)⟩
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

/-! ## E0 at x = 3 -/

/-- **H3 at x = 3 for every `N` (named Prop; rungs XL-2..XL-8 of the plan discharge it).** For every `N ≥ 1` and the least
eigenvalue `μ` of the truncated x = 3 form, the odd block of `cvsMatrix aW3 bW3` minus `μ` is positive definite. -/
def H3X3 : Prop :=
  ∀ N : ℕ, 1 ≤ N → ∀ μ : ℝ, (∀ j, μ ≤ (SW3_herm N).eigenvalues j) → OddPD N aW3 bW3 μ

/-- **E0 at x = 3, every `N ≥ 1`:** Connes's x = 3 ground state (`weil_ground3_exists`) has window-end value
`e_N = s/2 ≠ 0`, given `H3X3`. -/
theorem eN_ne_zero_x3 (H : H3X3) {N : ℕ} (hN : 1 ≤ N) :
    ∃ (ξ : ℤ → ℝ) (μ : ℝ), (∀ i : ℤ, ξ (-i) = ξ i) ∧ WeilEig3 N ξ μ ∧ (∃ i ∈ idx N, ξ i ≠ 0) ∧ 0 ≤ ξ 0 ∧
      (∀ j, μ ≤ (SW3_herm N).eigenvalues j) ∧ eN N ξ = sN N ξ / 2 ∧ eN N ξ ≠ 0 := by
  obtain ⟨ξ, μ, hev, hW, hne, h0, hmin⟩ := weil_ground3_exists N
  have hE := WindowEnd.eN_ne_zero (fun i _ => bW3_odd i) (fun i _ => hev i) (heig_of_weilEig3 (fun i _ => hev i) hW)
    hne (H N hN μ hmin)
  exact ⟨ξ, μ, hev, hW, hne, h0, hmin, hE.1, hE.2⟩

end ConnesCvS.WeilCvSX3
