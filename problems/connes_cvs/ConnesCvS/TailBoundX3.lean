import ConnesCvS.EntryBoundsX3
import ConnesCvS.TailOps

/-!
# Connes x = 3, Lean rung XL-5: the tail operator bound `T_N ≥ NU(J1)` for every `N`, no hypothesis

Written proof of the python version:
`problems/connes_approximants/X3_E2.md` Step 1. The tail block is the odd block `O_jk = q(j,k) − q(j,−k)` of
`cvsMatrix aW3 bW3` restricted to indices `j, k > J1`; here it is any finite index set `S ⊆ (J1, ∞)`, so the bound
holds for every `N` at once.

For `j, k ≥ 1`, `O = diag(a) + Tp − Hk` with `Tp_jk = (b_j − b_k)/(j − k)` (`0/0 = 0` on the diagonal) and
`Hk_jk = (b_j + b_k)/(j + k)` (`oddM_nat`). With `b_j = 1/4 + P_b sin(θj) + R_j`, `abs(R_j) ≤ E_b/j`
(`EntryBoundsX3.rb3_bound`, `θ = 2π log 2/log 3`):

* `Σ a_j x_j² ≥ (log(J1+1) − log log 3 − P_a − (21/25)/(J1+1)) Σ x_j²` (`EntryBoundsX3.diag_lower3_flat`);
* `abs(xᵀ Hk x) = 2 abs(Σ b_j x_j x_k/(j+k)) ≤ 2π B_MAX Σ x_j²` (`TailOps.hilbert_diag`, Hilbert's inequality);
* `abs(Σ (sin θj − sin θk)/(j − k) x_j x_k) ≤ θ Σ x_j²` (`TailOps.toep_bound`, `π ≤ θ ≤ 2π`);
* `abs(Σ (R_j − R_k)/(j − k) x_j x_k) ≤ (1/200) Σ x_j²` for `J1 ≥ 100` (`TailOps.comm_hs`, Hilbert–Schmidt, in place
  of X3_E2's discrete Hilbert transform bound `2π E_b/(J1+1)`).

| Lean name | statement |
|---|---|
| `oddM_nat` | for `j, k ≥ 1`: `oddM aW3 bW3 j k = [j = k] a_j + (b_j − b_k)/(j − k) − (b_j + b_k)/(j + k)` |
| `NU3` | `NU(J1) = log(J1+1) − (log log 3 + P_a) − (21/25)/(J1+1) − 2π B_MAX − P_b θ − 1/200` |
| **`tail_bound`** | every `J1 ≥ 100`, every finite `S ⊆ (J1, ∞) ∩ ℕ`, every `x`: `NU(J1) Σ_S x_j² ≤ Σ_{j,k∈S} O_jk x_j x_k` |
| `tail_bound_int` | the same over `S : Finset ℤ` with every element `> J1` (the indexing of `WindowSign.OddPD`) |
| `NU3_100` | `97/100 ≤ NU(100)` |
| **`tail_bound_100`** | `J1 = 100`: `(97/100) Σ_S x_j² ≤ Σ_{j,k∈S} O_jk x_j x_k` for every finite `S ⊆ (100, ∞) ∩ ℤ` |

`P_b θ = √2 (log 2)²/log 3` (`Pb3_th3`). Comparison (all for the x = 3 tail block above `J1 = 100`):

| quantity | value | kind |
|---|---|---|
| float gate NU(100) (`gate/count.py`, X3_E1 constants, `C_A` = X3_E1's) | 0.985 | float, scoping |
| this file, `NU3 100` exact expression | about 0.9756 (float evaluation of the closed form, not a certificate) | Lean expression |
| **this file, `NU3_100`** | **97/100** | Lean, proved |
| true tail bottom | far above: X3_E2.md section 4 has float `λ_min(T_K) ≈ 4.5` at `J1 = 160` | float, one `N` |

No `sorry`, no new axiom.
-/

open Real Finset

noncomputable section

namespace ConnesCvS.TailBoundX3

open ConnesCvS WindowSign WeilCvSX3 EntryBoundsX3 TailOps SineForm EntryClosedX3

/-! ## The frequency `θ = 2π log 2/log 3` -/

/-- `θ = 2π log 2/log 3`. -/
def th3 : ℝ := 2 * π * Real.log 2 / Real.log 3

lemma theta3_eq (k : ℕ) : theta3 k = th3 * k := by
  unfold theta3 th3; rw [cc3_eq]; ring

lemma th3_ge : π ≤ th3 := by
  unfold th3
  have hL := log3_pos
  rw [le_div_iff₀ hL]
  have : Real.log 3 ≤ 2 * Real.log 2 := by
    rw [← Real.log_rpow (by norm_num)]; exact Real.log_le_log (by norm_num) (by norm_num)
  nlinarith [Real.pi_pos]

lemma th3_le : th3 ≤ 2 * π := by
  unfold th3
  have hL := log3_pos
  rw [div_le_iff₀ hL]
  have : Real.log 2 ≤ Real.log 3 := Real.log_le_log (by norm_num) (by norm_num)
  nlinarith [Real.pi_pos]

/-- `P_b θ = √2 (log 2)²/log 3`. -/
lemma Pb3_th3 : Pb3 * th3 = Real.sqrt 2 * Real.log 2 ^ 2 / Real.log 3 := by
  unfold Pb3 th3
  have := Real.pi_pos
  have := log3_pos
  field_simp

/-! ## The odd block on positive indices -/

/-- For `j, k ≥ 1`: `O_jk = [j = k] a_j + (b_j − b_k)/(j − k) − (b_j + b_k)/(j + k)`. -/
theorem oddM_nat {j k : ℕ} (hj : 1 ≤ j) (hk : 1 ≤ k) :
    oddM aW3 bW3 j k = (if j = k then aW3 j else 0) + (bPos3 j - bPos3 k) / ((j : ℝ) - k) -
      (bPos3 j + bPos3 k) / ((j : ℝ) + k) := by
  unfold oddM cvsMatrix
  have hne : (j : ℤ) ≠ -(k : ℤ) := by omega
  rw [if_neg hne, bW3_nat, bW3_neg_nat]
  by_cases h : j = k
  · subst h
    simp only [if_true, sub_self, div_zero, add_zero]
    push_cast; ring
  · have h' : (j : ℤ) ≠ (k : ℤ) := by exact_mod_cast h
    rw [if_neg h', if_neg h]
    simp only [bW3_nat]
    push_cast; ring

/-! ## The tail bound -/

/-- `NU(J1) = log(J1+1) − (log log 3 + P_a) − (21/25)/(J1+1) − 2π B_MAX − P_b θ − 1/200`. -/
def NU3 (J : ℕ) : ℝ :=
  Real.log ((J : ℝ) + 1) - (Real.log (Real.log 3) + Pa3) - 21 / 25 / ((J : ℝ) + 1) - 2 * π * BMAX3 -
    Pb3 * th3 - 1 / 200

/-- The remainder `R_j = b_j − 1/4 − P_b sin θj`. -/
def R3 (j : ℕ) : ℝ := bPos3 j - 1 / 4 - Pb3 * Real.sin (th3 * j)

/-- **The tail operator bound at x = 3, every `N`, no hypothesis.** For `J1 ≥ 100` and every finite
`S ⊆ (J1, ∞) ∩ ℕ`: `NU(J1) Σ_S x_j² ≤ Σ_{j,k∈S} O_jk x_j x_k`. -/
theorem tail_bound {J : ℕ} (hJ : 100 ≤ J) (S : Finset ℕ) (hS : ∀ j ∈ S, J < j) (x : ℕ → ℝ) :
    NU3 J * ∑ j ∈ S, x j ^ 2 ≤ ∑ j ∈ S, ∑ k ∈ S, oddM aW3 bW3 j k * x j * x k := by
  have hS1 : ∀ j ∈ S, 1 ≤ j := fun j hj => by have := hS j hj; omega
  set X := ∑ j ∈ S, x j ^ 2 with hXdef
  have hX0 : 0 ≤ X := sum_nonneg fun j _ => sq_nonneg _
  have hπ := Real.pi_pos
  have hJ1 : (101 : ℝ) ≤ (J : ℝ) + 1 := by
    have : (100 : ℝ) ≤ J := by exact_mod_cast hJ
    linarith
  -- the pieces
  set D := ∑ j ∈ S, aW3 j * x j ^ 2
  set Ts := ∑ j ∈ S, ∑ k ∈ S, (Real.sin (th3 * j) - Real.sin (th3 * k)) / ((j : ℝ) - k) * x j * x k
  set TR := ∑ j ∈ S, ∑ k ∈ S, (R3 j - R3 k) / ((j : ℝ) - k) * x j * x k
  set Hs := ∑ j ∈ S, ∑ k ∈ S, (bPos3 j * x j) * x k / ((j : ℝ) + k)
  have split : ∑ j ∈ S, ∑ k ∈ S, oddM aW3 bW3 j k * x j * x k = D + Pb3 * Ts + TR - 2 * Hs := by
    have e1 : ∀ j ∈ S, ∑ k ∈ S, oddM aW3 bW3 j k * x j * x k =
        aW3 j * x j ^ 2 + ∑ k ∈ S, (Pb3 * ((Real.sin (th3 * j) - Real.sin (th3 * k)) / ((j : ℝ) - k) * x j * x k) +
          (R3 j - R3 k) / ((j : ℝ) - k) * x j * x k - (bPos3 j * x j) * x k / ((j : ℝ) + k) -
            (bPos3 k * x k) * x j / ((k : ℝ) + j)) := by
      intro j hj
      rw [sum_congr rfl fun k hk => by rw [oddM_nat (hS1 j hj) (hS1 k hk)]]
      have hdiag : ∑ k ∈ S, (if j = k then aW3 j else 0) * x j * x k = aW3 j * x j ^ 2 := by
        rw [sum_eq_single j]
        · rw [ite_cond_eq_true _ _ (eq_self _)]; ring
        · intro k _ hk; rw [if_neg (Ne.symm hk)]; ring
        · intro h; exact absurd hj h
      rw [← hdiag, ← sum_add_distrib]
      refine sum_congr rfl fun k _ => ?_
      unfold R3
      rw [add_comm (k : ℝ) j]
      by_cases hjk : (j : ℝ) - k = 0
      · rw [hjk]; simp only [div_zero]; ring
      · field_simp; ring
    rw [sum_congr rfl e1, sum_add_distrib]
    simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum]
    have hsw : ∑ j ∈ S, ∑ k ∈ S, bPos3 k * x k * x j / ((k : ℝ) + j) = Hs := sum_comm
    rw [hsw]
    ring
  -- Toeplitz part
  have hTs : |Ts| ≤ th3 * X := toep_bound S x th3_ge th3_le
  -- remainder part, Hilbert–Schmidt
  have hTR : |TR| ≤ 1 / 200 * X := by
    have hR : ∀ j ∈ S, |R3 j| ≤ Eb3 / j := by
      intro j hj; unfold R3; rw [← theta3_eq]; exact rb3_bound (hS1 j hj)
    have hc := comm_hs S hS R3 (by unfold Eb3; norm_num) hR
    have hcs := hs_bound S (fun j k => (R3 j - R3 k) / ((j : ℝ) - k)) x
    have hpi : π ^ 2 < 10 := by nlinarith [Real.pi_lt_d2]
    have hsmall : 8 * π ^ 2 / 3 * Eb3 ^ 2 / ((J : ℝ) + 1) ≤ (1 / 200) ^ 2 := by
      unfold Eb3
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    have : TR ^ 2 ≤ (1 / 200 * X) ^ 2 := by
      calc TR ^ 2 ≤ (∑ j ∈ S, ∑ k ∈ S, ((R3 j - R3 k) / ((j : ℝ) - k)) ^ 2) * X ^ 2 := hcs
        _ ≤ (1 / 200) ^ 2 * X ^ 2 := by gcongr; exact hc.trans hsmall
        _ = (1 / 200 * X) ^ 2 := by ring
    exact abs_le_of_sq_le_sq this (by positivity)
  -- Hilbert part
  have hHs : |Hs| ≤ π * BMAX3 * X := by
    have hB : (0 : ℝ) < BMAX3 := by unfold BMAX3; norm_num
    refine hilbert_diag S hS1 (fun j => bPos3 j * x j) x hB fun j _ => ?_
    rw [abs_mul]
    have := abs_bW3_le j
    rw [bW3_nat] at this
    exact mul_le_mul_of_nonneg_right this (abs_nonneg _)
  -- diagonal part
  have hD : (Real.log ((J : ℝ) + 1) - (Real.log (Real.log 3) + Pa3) - 21 / 25 / ((J : ℝ) + 1)) * X ≤ D := by
    rw [hXdef, mul_sum]
    refine sum_le_sum fun j hj => ?_
    have hjJ : (J : ℝ) + 1 ≤ j := by have := hS j hj; exact_mod_cast this
    have h := diag_lower3_flat (hS1 j hj)
    have hlog : Real.log ((J : ℝ) + 1) ≤ Real.log j := Real.log_le_log (by linarith) hjJ
    have hinv : 21 / 25 / (j : ℝ) ≤ 21 / 25 / ((J : ℝ) + 1) :=
      div_le_div_of_nonneg_left (by norm_num) (by linarith) hjJ
    have : Real.log ((J : ℝ) + 1) - (Real.log (Real.log 3) + Pa3) - 21 / 25 / ((J : ℝ) + 1) ≤ aW3 j := by
      linarith
    exact mul_le_mul_of_nonneg_right this (sq_nonneg _)
  have hPb := Pb3_nonneg
  have hTs' : -(Pb3 * (th3 * X)) ≤ Pb3 * Ts := by
    have := (abs_le.1 hTs).1; nlinarith
  rw [split]
  unfold NU3
  have := (abs_le.1 hTR).1
  have := (abs_le.1 hHs).2
  nlinarith

/-- **The tail bound over `ℤ` indices** (the indexing of `WindowSign.OddPD`): for `J1 ≥ 100` and every finite
`S ⊆ ℤ` with every element `> J1`: `NU(J1) Σ_S x_j² ≤ Σ_{j,k∈S} O_jk x_j x_k`. -/
theorem tail_bound_int {J : ℕ} (hJ : 100 ≤ J) (S : Finset ℤ) (hS : ∀ j ∈ S, (J : ℤ) < j) (x : ℤ → ℝ) :
    NU3 J * ∑ j ∈ S, x j ^ 2 ≤ ∑ j ∈ S, ∑ k ∈ S, oddM aW3 bW3 j k * x j * x k := by
  have hinj : Set.InjOn Int.toNat S := by
    intro a ha b hb h
    have := hS a ha; have := hS b hb
    have h' : a.toNat = b.toNat := h
    omega
  have back : ∀ j ∈ S, ((j.toNat : ℕ) : ℤ) = j := fun j hj => by have := hS j hj; omega
  have h := tail_bound hJ (S.image Int.toNat)
    (by intro n hn; obtain ⟨j, hj, rfl⟩ := mem_image.1 hn; have := hS j hj; omega) (fun n => x n)
  rw [sum_image hinj, sum_image hinj] at h
  have hin : ∑ j ∈ S, ∑ k ∈ S.image Int.toNat, oddM aW3 bW3 ((j.toNat : ℕ) : ℤ) (k : ℤ) *
      x ((j.toNat : ℕ) : ℤ) * x (k : ℤ) = ∑ j ∈ S, ∑ k ∈ S, oddM aW3 bW3 ((j.toNat : ℕ) : ℤ) ((k.toNat : ℕ) : ℤ) *
      x ((j.toNat : ℕ) : ℤ) * x ((k.toNat : ℕ) : ℤ) := sum_congr rfl fun j _ => sum_image hinj
  rw [hin] at h
  have e1 : ∑ j ∈ S, x ((j.toNat : ℕ) : ℤ) ^ 2 = ∑ j ∈ S, x j ^ 2 :=
    sum_congr rfl fun j hj => by rw [back j hj]
  have e2 : ∑ j ∈ S, ∑ k ∈ S, oddM aW3 bW3 ((j.toNat : ℕ) : ℤ) ((k.toNat : ℕ) : ℤ) *
      x ((j.toNat : ℕ) : ℤ) * x ((k.toNat : ℕ) : ℤ) = ∑ j ∈ S, ∑ k ∈ S, oddM aW3 bW3 j k * x j * x k :=
    sum_congr rfl fun j hj => sum_congr rfl fun k hk => by rw [back j hj, back k hk]
  rwa [e1, e2] at h

/-! ## The numbers at `J1 = 100` -/

lemma log101_ge : (4.615 : ℝ) ≤ Real.log 101 := by
  have h81 : Real.log 81 = 4 * Real.log 3 := by
    rw [show (81 : ℝ) = 3 ^ 4 by norm_num, Real.log_pow]; norm_num
  have hx : |(20 / 101 : ℝ)| < 1 := by rw [abs_of_pos (by norm_num)]; norm_num
  have hs := Real.abs_log_sub_add_sum_range_le hx 5
  have hq : Real.log (1 - 20 / 101) = Real.log 81 - Real.log 101 := by
    rw [show (1 : ℝ) - 20 / 101 = 81 / 101 by norm_num, Real.log_div (by norm_num) (by norm_num)]
  rw [hq, h81, abs_of_pos (by norm_num : (0 : ℝ) < 20 / 101)] at hs
  have h3 := Real.log_three_gt_d9
  simp only [sum_range_succ, sum_range_zero] at hs
  norm_num at hs
  have := (abs_le.1 hs).2
  linarith

lemma loglog3_le : Real.log (Real.log 3) ≤ (0.09406 : ℝ) := by
  have hL := log3_pos
  have h3 := Real.log_three_lt_d9
  have h3' := Real.log_three_gt_d9
  set x := 1 - 1 / Real.log 3 with hxdef
  have hx0 : 0 < x := by
    rw [hxdef, sub_pos, div_lt_one hL]; linarith
  have hx1 : x ≤ 0.0897616 := by
    rw [hxdef, sub_le_comm, le_div_iff₀ hL]; nlinarith
  have hxa : |x| < 1 := by rw [abs_of_pos hx0]; linarith
  have hs := Real.abs_log_sub_add_sum_range_le hxa 4
  have hq : Real.log (1 - x) = -Real.log (Real.log 3) := by
    rw [hxdef, sub_sub_cancel, Real.log_div (by norm_num) hL.ne', Real.log_one]; ring
  rw [hq, abs_of_pos hx0] at hs
  simp only [sum_range_succ, sum_range_zero] at hs
  norm_num at hs
  have hup := (abs_le.1 hs).1
  have p1 : x ^ 2 ≤ 0.0897616 ^ 2 := pow_le_pow_left₀ hx0.le hx1 2
  have p2 : x ^ 3 ≤ 0.0897616 ^ 3 := pow_le_pow_left₀ hx0.le hx1 3
  have p3 : x ^ 4 ≤ 0.0897616 ^ 4 := pow_le_pow_left₀ hx0.le hx1 4
  have p4 : x ^ 5 ≤ 0.0897616 ^ 5 := pow_le_pow_left₀ hx0.le hx1 5
  have hden : x ^ 5 / (1 - x) ≤ 0.0897616 ^ 5 / (1 - 0.0897616) := by
    apply div_le_div₀ (by norm_num) p4 (by norm_num) (by linarith)
  norm_num at hden
  linarith

lemma Pb3_th3_le : Pb3 * th3 ≤ (0.61849 : ℝ) := by
  rw [Pb3_th3]
  obtain ⟨_, s2⟩ := LemmaEX2.sqrt2_bounds
  have l2 := Real.log_two_lt_d9
  have l0 := WeilCvS.log2_pos
  have h3 := Real.log_three_gt_d9
  have hL := log3_pos
  rw [div_le_iff₀ hL]
  have q : Real.log 2 ^ 2 ≤ 0.6931471808 ^ 2 := pow_le_pow_left₀ l0.le l2.le 2
  have q2 := mul_le_mul s2.le q (sq_nonneg _) (by norm_num : (0 : ℝ) ≤ 1.41421357)
  nlinarith

/-- **`NU(100) ≥ 97/100`.** -/
theorem NU3_100 : (97 / 100 : ℝ) ≤ NU3 100 := by
  unfold NU3
  have h1 := log101_ge
  have h2 := loglog3_le
  have h3 := Pa3_le
  have h4 := Pb3_th3_le
  have h5 := Real.pi_lt_d6
  norm_num
  unfold BMAX3
  linarith

/-- **The tail operator bound at `J1 = 100`, every `N`, no hypothesis**: for every finite `S ⊆ ℤ` with every element
`> 100` and every `x`, `(97/100) Σ_S x_j² ≤ Σ_{j,k∈S} O_jk x_j x_k`. -/
theorem tail_bound_100 (S : Finset ℤ) (hS : ∀ j ∈ S, (100 : ℤ) < j) (x : ℤ → ℝ) :
    97 / 100 * ∑ j ∈ S, x j ^ 2 ≤ ∑ j ∈ S, ∑ k ∈ S, oddM aW3 bW3 j k * x j * x k := by
  have h := tail_bound_int (le_refl 100) S (by exact_mod_cast hS) x
  have hX : 0 ≤ ∑ j ∈ S, x j ^ 2 := sum_nonneg fun j _ => sq_nonneg _
  nlinarith [NU3_100]

end ConnesCvS.TailBoundX3
