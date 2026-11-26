import ConnesCvS.EntryClosed
import ConnesCvS.EveryNX2

/-!
# Lean rung K-L6a: the x = 2 chain on Connes's own Weil form, every `N`

`EveryNX2.I_neg_everyN_lemmaA` holds for ANY `(a, b)`. This file ties it to Connes's x = 2 Weil form
`WeilBilinear.Bent (log 2) n m` (`= literatureRHS` of the basis test function, every `n, m`).

With `L = log 2`, `c_k = 2πk/L`, `σ = (−1)^(n+m)` and `EntryClosed.Bclosed` (`= Bent (log 2)`, `Bent_log2_closed`):

* `bPos k = 8 sinh²(L/4) k/(L(c_k² + 1/4)) + (S_{1/2}(c_k) + Σ_j S_{2j+5/2}(c_k))/π`, `S_b(c) = c(1 − e^{−bL})/(b² + c²)`
  (the sine moments of `EntryClosed.Sf`): the CCM entry `b_k` in closed form; `bW` its odd extension to `ℤ`.
* `aW` the diagonal: `aW 0 = Bclosed 0 0 / L`, `aW (±n) = (2/L) Bclosed n n − bPos n / n`.

| Lean name | statement |
|---|---|
| **`bclosed_cvs`** | every `n, m : ℕ`: `(2/L) σ Bclosed n m = cvsMatrix aW bW n m + cvsMatrix aW bW n (−m)` |
| `bent_cvs` | the same with `(Bent (log 2) n m).re` |
| `qapply_even_nat` | for even `ξ`, `(Q ξ)_n = Σ_{m ≤ N} wt_m (2/L) σ Bent(n, m) ξ_m` (`wt_0 = 1/2`, else `1`) |
| `WeilEig` | Connes's x = 2 eigen-equation at truncation `N`, written in `Bent` entries |
| `heig_of_weilEig` | `WeilEig N ξ μ` and `ξ` even give `qapply N aW bW ξ = μ ξ` on `{−N, …, N}` |
| **`I_neg_everyN_weil`** | every `N ≥ 1`, `ξ` an even eigenvector of Connes's x = 2 form (`WeilEig`), `ξ_0 ≥ 0`, with `LemmaA Cb bW`, `OddPD N aW bW μ`, W2, W3 as named Props: `I(t) < 0` at every zero `t > 0` of `F_N` off the lattice |

Float check of the normalisation `2/L` (not a certificate): `(τ_nm + τ_n,−m)/(σ Bclosed n m) = 2/log 2` at 7 entries
against `problems/connes_approximants/weil_matrix.py` (computation record, SCOPE_KL6.md).
Still named Props here: `LemmaA Cb bW` (K-L6b), `OddPD N aW bW μ` (K-L6c), `WindowW2/W3` (K-L6d). No `sorry`.
-/

open Real Finset

noncomputable section

namespace ConnesCvS.WeilCvS

open EntryClosed WeilBilinear SineForm WindowSign EveryNX2

/-! ## The CCM entries in closed form -/

/-- The sine moment `S_b(c_k) = c_k (1 − e^{−bL})/(b² + c_k²)` at `L = log 2`. -/
def SS (b : ℝ) (k : ℕ) : ℝ := Sf b (cc (Real.log 2) k) (Real.exp (-(b * Real.log 2)))

/-- The pole part of `b_k`. -/
def bPole (k : ℕ) : ℝ := 8 * Real.sinh (Real.log 2 / 4) ^ 2 * k / (Real.log 2 * (cc (Real.log 2) k ^ 2 + 1 / 4))

/-- **`b_k` of Connes's x = 2 matrix in closed form** (`k ≥ 0`). -/
def bPos (k : ℕ) : ℝ := bPole k + (SS (1 / 2) k + ∑' j : ℕ, SS (2 * j + 5 / 2) k) / π

/-- `b` extended oddly to `ℤ`. -/
def bW (i : ℤ) : ℝ := if 0 ≤ i then bPos i.toNat else -bPos (-i).toNat

/-- The diagonal `a` of Connes's x = 2 matrix, read off `Bclosed`. -/
def aW (i : ℤ) : ℝ :=
  if i = 0 then Bclosed 0 0 / Real.log 2
  else 2 / Real.log 2 * Bclosed i.natAbs i.natAbs - bPos i.natAbs / i.natAbs

/-! ## Basic facts -/

lemma log2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)

lemma cc_eq (k : ℕ) : cc (Real.log 2) k = (2 * π / Real.log 2) * k := by unfold cc; ring

lemma SS_zero (b : ℝ) : SS b 0 = 0 := by simp [SS, Sf, cc]

lemma bPole_zero : bPole 0 = 0 := by simp [bPole]

lemma bPos_zero : bPos 0 = 0 := by simp [bPos, bPole_zero, SS_zero]

lemma bW_nat (n : ℕ) : bW n = bPos n := by simp [bW]

lemma bW_neg_nat (n : ℕ) : bW (-(n : ℤ)) = -bPos n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [bW, bPos_zero]
  · have : ¬ (0 ≤ -(n : ℤ)) := by omega
    unfold bW; rw [if_neg this]; simp

theorem bW_odd (i : ℤ) : bW (-i) = -bW i := by
  rcases le_or_gt 0 i with h | h
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le h
    rw [bW_neg_nat, bW_nat]
  · obtain ⟨n, hn⟩ : ∃ n : ℕ, i = -(n : ℤ) := ⟨(-i).toNat, by omega⟩
    subst hn
    rw [neg_neg, bW_neg_nat, bW_nat, neg_neg]

theorem aW_even (i : ℤ) : aW (-i) = aW i := by
  unfold aW; simp [Int.natAbs_neg]

/-! ## Summability of the sine moments over `j` -/

lemma abs_Sf_le {b c E : ℝ} (hb : 0 < b) (hE0 : 0 ≤ E) (hE1 : E ≤ 1) :
    |Sf b c E| ≤ |c| / b ^ 2 := by
  unfold Sf
  have hD : 0 < b ^ 2 + c ^ 2 := by positivity
  rw [abs_div, abs_mul, abs_of_pos hD, abs_of_nonneg (by linarith : 0 ≤ 1 - E)]
  rw [div_le_div_iff₀ hD (by positivity)]
  have : |c| * (1 - E) ≤ |c| := by nlinarith [abs_nonneg c]
  nlinarith [abs_nonneg c, sq_nonneg c]

theorem summable_SS (k : ℕ) : Summable fun j : ℕ => SS (2 * j + 5 / 2) k := by
  set c := cc (Real.log 2) k
  have hs : Summable fun j : ℕ => |c| * (1 / ((j : ℝ) + 1) ^ 2) := by
    refine Summable.mul_left _ ?_
    have := (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)
    simpa using this
  refine Summable.of_norm_bounded hs fun j => ?_
  rw [Real.norm_eq_abs]
  have hb : (0 : ℝ) < 2 * j + 5 / 2 := by positivity
  have hE0 : 0 ≤ Real.exp (-((2 * (j : ℝ) + 5 / 2) * Real.log 2)) := (Real.exp_pos _).le
  have hE1 : Real.exp (-((2 * (j : ℝ) + 5 / 2) * Real.log 2)) ≤ 1 := by
    rw [Real.exp_le_one_iff]; nlinarith [log2_pos]
  refine (abs_Sf_le hb hE0 hE1).trans ?_
  rw [mul_one_div]
  apply div_le_div_of_nonneg_left (abs_nonneg _) (by positivity)
  have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  nlinarith

/-- `summable_SS` as a statement about the family `j ↦ SS (2j + 5/2)`. -/
theorem summable_SS_fun (k : ℕ) : Summable fun j : ℕ => SS (2 * (j : ℝ) + 5 / 2) k := summable_SS k

/-! ## The displacement form `P2` -/

/-- `P2 β n m = (β_n − β_m)/(n − m) + (β_n + β_m)/(n + m)`: the even-block entry `q(n, m) + q(n, −m)`. -/
def P2 (β : ℕ → ℝ) (n m : ℕ) : ℝ := (β n - β m) / ((n : ℝ) - m) + (β n + β m) / ((n : ℝ) + m)

lemma nm_ne {n m : ℕ} (h : n ≠ m) : (n : ℝ) - m ≠ 0 := sub_ne_zero.2 (by exact_mod_cast h)

lemma nm_add_ne {n m : ℕ} (h : n ≠ m) : (n : ℝ) + m ≠ 0 := by
  have : (0 : ℝ) < n + m := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have : 0 < m := Nat.pos_of_ne_zero (Ne.symm h); simp; exact_mod_cast this
    · have : (0 : ℝ) < n := by exact_mod_cast hn
      positivity
  exact this.ne'

lemma sigma_sq (n m : ℕ) : (-1 : ℝ) ^ (n + m) * (-1) ^ (n + m) = 1 := by
  rw [← pow_add, ← two_mul, pow_mul]; norm_num

lemma alg_Ik {A B σ L n m : ℝ} (hσ : σ * σ = 1) (hL : L ≠ 0) (hd : n - m ≠ 0) (ha : n + m ≠ 0) :
    2 / L * σ * (-(σ * (B + A) / (2 * π / L * (n + m))) + σ * (B - A) / (2 * π / L * (n - m))) =
      -(1 / π) * ((A - B) / (n - m) + (A + B) / (n + m)) := by
  have hπ := Real.pi_ne_zero
  have key : 2 / L * σ * (-(σ * (B + A) / (2 * π / L * (n + m))) + σ * (B - A) / (2 * π / L * (n - m))) =
      (σ * σ) * (2 / L * (-(B + A) / (2 * π / L * (n + m)) + (B - A) / (2 * π / L * (n - m)))) := by ring
  rw [key, hσ, one_mul]
  field_simp
  ring

lemma alg_pole {σ L κ s n m : ℝ} (hσ : σ * σ = 1) (hL : L ≠ 0) (hd : n - m ≠ 0) (ha : n + m ≠ 0)
    (_hn : (κ * n) ^ 2 + 1 / 4 ≠ 0) (_hm : (κ * m) ^ 2 + 1 / 4 ≠ 0) :
    2 / L * σ * (2 * σ * s / (((κ * n) ^ 2 + 1 / 4) * ((κ * m) ^ 2 + 1 / 4))) =
      (8 * s * n / (L * ((κ * n) ^ 2 + 1 / 4)) - 8 * s * m / (L * ((κ * m) ^ 2 + 1 / 4))) / (n - m) +
      (8 * s * n / (L * ((κ * n) ^ 2 + 1 / 4)) + 8 * s * m / (L * ((κ * m) ^ 2 + 1 / 4))) / (n + m) := by
  have key : 2 / L * σ * (2 * σ * s / (((κ * n) ^ 2 + 1 / 4) * ((κ * m) ^ 2 + 1 / 4))) =
      (σ * σ) * (4 * s / (L * (((κ * n) ^ 2 + 1 / 4) * ((κ * m) ^ 2 + 1 / 4)))) := by
    field_simp; ring
  rw [key, hσ, one_mul]
  field_simp
  ring

/-- The off-diagonal `Ik` entry is a displacement entry in the sine moments. -/
theorem Ik_off {n m : ℕ} (h : n ≠ m) (b : ℝ) :
    2 / Real.log 2 * (-1) ^ (n + m) * Ik (Real.log 2) n m b =
      -(1 / π) * P2 (fun k => Sf b (cc (Real.log 2) k) (Real.exp (-(b * Real.log 2)))) n m := by
  have h00 : ¬ (n = 0 ∧ m = 0) := fun ⟨h1, h2⟩ => h (h1.trans h2.symm)
  unfold Ik P2
  rw [if_neg h00, if_neg h]
  simp only [cc_eq]
  have e1 : 2 * π / Real.log 2 * n + 2 * π / Real.log 2 * m = 2 * π / Real.log 2 * ((n : ℝ) + m) := by ring
  have e2 : 2 * π / Real.log 2 * n - 2 * π / Real.log 2 * m = 2 * π / Real.log 2 * ((n : ℝ) - m) := by ring
  rw [e1, e2]
  exact alg_Ik (A := Sf b (2 * π / Real.log 2 * n) (Real.exp (-(b * Real.log 2))))
    (B := Sf b (2 * π / Real.log 2 * m) (Real.exp (-(b * Real.log 2)))) (sigma_sq n m) log2_pos.ne' (nm_ne h)
    (nm_add_ne h)

/-- The off-diagonal pole entry is a displacement entry in `bPole`. -/
theorem pole_off {n m : ℕ} (h : n ≠ m) :
    2 / Real.log 2 * (-1) ^ (n + m) * poleR (Real.log 2) n m = P2 bPole n m := by
  unfold poleR P2 bPole
  simp only [cc_eq]
  have hn : (2 * π / Real.log 2 * n) ^ 2 + 1 / 4 ≠ 0 := by positivity
  have hm : (2 * π / Real.log 2 * m) ^ 2 + 1 / 4 ≠ 0 := by positivity
  rw [alg_pole (sigma_sq n m) log2_pos.ne' (nm_ne h) (nm_add_ne h) hn hm]

/-! ## Linearity of `P2` -/

lemma P2_comb (f g h : ℕ → ℝ) (n m : ℕ) :
    P2 (fun k => f k + (g k + h k) / π) n m = P2 f n m + (P2 g n m + P2 h n m) / π := by
  unfold P2; ring

lemma P2_tsum {F : ℕ → ℕ → ℝ} (hs : ∀ k, Summable fun j => F j k) (n m : ℕ) :
    P2 (fun k => ∑' j, F j k) n m = ∑' j, P2 (F j) n m := by
  unfold P2
  rw [← (hs n).tsum_sub (hs m), ← (hs n).tsum_add (hs m), ← tsum_div_const, ← tsum_div_const,
    ← (((hs n).sub (hs m)).div_const _).tsum_add (((hs n).add (hs m)).div_const _)]

lemma SS_eq (b : ℝ) : (fun k => Sf b (cc (Real.log 2) k) (Real.exp (-(b * Real.log 2)))) = SS b := rfl

/-! ## The even block of `cvsMatrix aW bW` is Connes's x = 2 form -/

lemma k0_off {n m : ℕ} (h : n ≠ m) : k0 (Real.log 2) n m = 0 := by
  have h00 : ¬ (n = 0 ∧ m = 0) := fun ⟨h1, h2⟩ => h (h1.trans h2.symm)
  simp [k0, h00, h]

/-- Off the diagonal: `(2/L) σ Bclosed n m = P2 bPos n m`. -/
theorem bclosed_off {n m : ℕ} (h : n ≠ m) :
    2 / Real.log 2 * (-1) ^ (n + m) * Bclosed n m = P2 bPos n m := by
  have hsum : Summable fun j : ℕ => Ik (Real.log 2) n m (2 * j + 5 / 2) := by
    have hI : ∀ j : ℕ, Ik (Real.log 2) n m (2 * j + 5 / 2) =
        -(Real.log 2 / 2 * (-1) ^ (n + m)) * (1 / π) * P2 (SS (2 * j + 5 / 2)) n m := by
      intro j
      have := Ik_off h (2 * j + 5 / 2)
      rw [SS_eq] at this
      have hσ := sigma_sq n m
      have hL := log2_pos.ne'
      calc Ik (Real.log 2) n m (2 * j + 5 / 2)
          = (Real.log 2 / 2 * (-1) ^ (n + m)) * (2 / Real.log 2 * (-1) ^ (n + m) *
              Ik (Real.log 2) n m (2 * j + 5 / 2)) := by
            have h1 : Real.log 2 / 2 * (-1) ^ (n + m) * (2 / Real.log 2 * (-1) ^ (n + m)) = 1 := by
              calc Real.log 2 / 2 * (-1) ^ (n + m) * (2 / Real.log 2 * (-1) ^ (n + m))
                  = ((-1 : ℝ) ^ (n + m) * (-1) ^ (n + m)) * (Real.log 2 / 2 * (2 / Real.log 2)) := by ring
                _ = 1 := by rw [hσ]; field_simp
            rw [← mul_assoc, h1, one_mul]
        _ = _ := by rw [this]; ring
    simp_rw [hI]
    refine Summable.mul_left _ ?_
    unfold P2
    exact (((summable_SS n).sub (summable_SS m)).div_const _).add (((summable_SS n).add (summable_SS m)).div_const _)
  unfold Bclosed
  simp only [k0_off h, mul_zero, zero_div, zero_sub, add_zero]
  rw [tsum_neg]
  have e : ∀ x y z : ℝ, 2 / Real.log 2 * (-1) ^ (n + m) * (x - y + -z) =
      2 / Real.log 2 * (-1) ^ (n + m) * x - 2 / Real.log 2 * (-1) ^ (n + m) * y -
        2 / Real.log 2 * (-1) ^ (n + m) * z := by intro x y z; ring
  rw [e, pole_off h, Ik_off h, SS_eq, ← tsum_mul_left]
  simp_rw [Ik_off h, SS_eq]
  unfold bPos
  rw [P2_comb, P2_tsum summable_SS_fun]
  rw [tsum_mul_left]
  ring

/-- **The even block of `cvsMatrix aW bW` is Connes's x = 2 Weil form**, every `n, m : ℕ`. -/
theorem bclosed_cvs (n m : ℕ) :
    2 / Real.log 2 * (-1) ^ (n + m) * Bclosed n m =
      cvsMatrix aW bW n m + cvsMatrix aW bW n (-(m : ℤ)) := by
  have hL := log2_pos.ne'
  rcases eq_or_ne n m with rfl | h
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [cvsMatrix, aW]; ring
    · have hne : (n : ℤ) ≠ -(n : ℤ) := by omega
      have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
      have hn0 : (n : ℤ) ≠ 0 := by exact_mod_cast hn.ne'
      have hσ : (-1 : ℝ) ^ (n + n) = 1 := by rw [← two_mul, pow_mul]; norm_num
      simp only [cvsMatrix, if_pos rfl, if_neg hne, bW_nat, bW_neg_nat, hσ]
      unfold aW
      rw [if_neg hn0, Int.natAbs_natCast]
      push_cast
      field_simp
      ring
  · have h1 : (n : ℤ) ≠ (m : ℤ) := by exact_mod_cast h
    have h2 : (n : ℤ) ≠ -(m : ℤ) := by
      intro h'; apply h; omega
    rw [bclosed_off h]
    simp only [cvsMatrix, if_neg h1, if_neg h2, bW_nat, bW_neg_nat, P2]
    push_cast
    ring

/-- `bclosed_cvs` with Connes's form itself: `Bent (log 2) n m = literatureRHS (kb (log 2) n m)`. -/
theorem bent_cvs (n m : ℕ) :
    2 / Real.log 2 * (-1) ^ (n + m) * (Bent (Real.log 2) n m).re =
      cvsMatrix aW bW n m + cvsMatrix aW bW n (-(m : ℤ)) := by
  rw [Bent_log2_closed, Complex.ofReal_re, bclosed_cvs]

/-! ## Connes's eigen-equation in `Bent` entries gives the CvS eigen-equation -/

/-- `(2/L) σ Re Bent(n, m)`: the entry `q(n, m) + q(n, −m)` of Connes's x = 2 form (`bent_cvs`). -/
def Bq (n m : ℕ) : ℝ := 2 / Real.log 2 * (-1) ^ (n + m) * (Bent (Real.log 2) n m).re

/-- **Connes's x = 2 eigen-equation at truncation `N`, for an even vector**, written in the entries of Connes's
form: row `n` of `QW_N ξ = μ ξ`, i.e. `q(n,0) ξ_0 + Σ_{m=1}^N (q(n,m) + q(n,−m)) ξ_m = μ ξ_n` with
`q(n,0) = Bq n 0 / 2`. -/
def WeilEig (N : ℕ) (ξ : ℤ → ℝ) (μ : ℝ) : Prop :=
  ∀ n : ℕ, n ≤ N → Bq n 0 / 2 * ξ 0 + ∑ m ∈ Finset.Icc 1 N, Bq n m * ξ m = μ * ξ n

lemma cvs_neg {α β : ℤ → ℝ} (hα : ∀ i, α (-i) = α i) (hβ : ∀ i, β (-i) = -β i) (i j : ℤ) :
    cvsMatrix α β (-i) j = cvsMatrix α β i (-j) := by
  unfold cvsMatrix
  by_cases h : i = -j
  · subst h; simp [hα]
  · have h' : -i ≠ j := fun h'' => h (by omega)
    rw [if_neg h', if_neg h, hβ, hβ]
    have hd : (i : ℝ) + j ≠ 0 := by
      intro h0; apply h; exact_mod_cast (show (i : ℝ) = -j by linarith)
    push_cast
    rw [show -(i : ℝ) - j = -((i : ℝ) + j) by ring, show (i : ℝ) - -j = (i : ℝ) + j by ring]
    field_simp
    ring

theorem qapply_neg {N : ℕ} {α β ξ : ℤ → ℝ} (hα : ∀ i, α (-i) = α i) (hβ : ∀ i, β (-i) = -β i)
    (hξ : ∀ i ∈ idx N, ξ (-i) = ξ i) (i : ℤ) : qapply N α β ξ (-i) = qapply N α β ξ i := by
  unfold qapply
  rw [sum_idx_split, sum_idx_split]
  simp only [cvs_neg hα hβ, neg_zero, neg_neg]
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  have hji : j ∈ idx N := by simp only [pos, idx, Finset.mem_Icc] at hj ⊢; omega
  rw [hξ j hji]
  ring

theorem qapply_nat {N : ℕ} {ξ : ℤ → ℝ} (hξ : ∀ i ∈ idx N, ξ (-i) = ξ i) (n : ℕ) :
    qapply N aW bW ξ n = Bq n 0 / 2 * ξ 0 + ∑ m ∈ Finset.Icc 1 N, Bq n m * ξ m := by
  unfold qapply
  rw [sum_idx_split]
  have h0 : Bq n 0 = 2 * cvsMatrix aW bW n 0 := by
    unfold Bq; rw [bent_cvs]; simp; ring
  rw [h0]
  congr 1
  · ring
  · have e : ∀ j ∈ pos N, cvsMatrix aW bW n j * ξ j + cvsMatrix aW bW n (-j) * ξ (-j) =
        (cvsMatrix aW bW n j + cvsMatrix aW bW n (-j)) * ξ j := by
      intro j hj
      have hji : j ∈ idx N := by simp only [pos, idx, Finset.mem_Icc] at hj ⊢; omega
      rw [hξ j hji]; ring
    rw [Finset.sum_congr rfl e, sum_pos_eq N (fun j => (cvsMatrix aW bW n j + cvsMatrix aW bW n (-j)) * ξ j)]
    refine Finset.sum_congr rfl fun m _ => ?_
    unfold Bq; rw [bent_cvs]

/-- Connes's eigen-equation (`WeilEig`) for an even `ξ` is the CvS eigen-equation of `cvsMatrix aW bW`. -/
theorem heig_of_weilEig {N : ℕ} {ξ : ℤ → ℝ} {μ : ℝ} (hξ : ∀ i ∈ idx N, ξ (-i) = ξ i) (hW : WeilEig N ξ μ) :
    ∀ i ∈ idx N, qapply N aW bW ξ i = μ * ξ i := by
  intro i hi
  have hb : ∀ n : ℕ, (n : ℤ) ∈ idx N → qapply N aW bW ξ n = μ * ξ n := by
    intro n hn
    have hnN : n ≤ N := by simp only [idx, Finset.mem_Icc] at hn; omega
    rw [qapply_nat hξ n, hW n hnN]
  rcases le_or_gt 0 i with h | h
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le h
    exact hb n hi
  · obtain ⟨n, hn⟩ : ∃ n : ℕ, i = -(n : ℤ) := ⟨(-i).toNat, by omega⟩
    subst hn
    have hn' : (n : ℤ) ∈ idx N := by simp only [idx, Finset.mem_Icc] at hi ⊢; omega
    rw [qapply_neg aW_even bW_odd hξ, hb n hn', hξ _ hn']

/-! ## The chain on Connes's x = 2 form -/

/-- **The x = 2 chain on Connes's own Weil form, every `N ≥ 1`:** if `ξ ≠ 0` is an even eigenvector of Connes's x = 2
form truncated at `N` (`WeilEig`, entries `Bent (log 2) n m`) with eigenvalue `μ` and `ξ_0 ≥ 0`, then, given Lemma A
for `bW`, H3 (`OddPD N aW bW μ`), W2 and W3 as named Props, `I(t) = Σ_{|m| ≤ N} ξ_m²/((2πm/L)² − t²) < 0` at every
zero `t > 0` of `F_N` off the lattice (`L = log 2`). -/
theorem I_neg_everyN_weil {t : ℝ} (ht : 0 < t) {N : ℕ} (hN : 1 ≤ N) {ξ : ℤ → ℝ} {μ Cb : ℝ}
    (hξ : ∀ i ∈ idx N, ξ (-i) = ξ i) (hW : WeilEig N ξ μ) (hne : ∃ i ∈ idx N, ξ i ≠ 0) (h0 : 0 ≤ ξ 0)
    (hA : LemmaA Cb bW) (H3 : OddPD N aW bW μ) (W2 : WindowW2 N ξ) (W3 : WindowW3 N ξ)
    (hlat : Real.sin (t * (Real.log 2 / 2)) ≠ 0)
    (hF : ∫ y in (-(Real.log 2 / 2))..(Real.log 2 / 2), cosPoly (Real.log 2) N (endA ξ) y * Real.cos (t * y) = 0) :
    Isum (Real.log 2) t N ξ < 0 :=
  I_neg_everyN_lemmaA log2_pos ht hN (fun i _ => bW_odd i) hξ (heig_of_weilEig hξ hW) hne h0 hA H3 W2 W3 hlat hF
