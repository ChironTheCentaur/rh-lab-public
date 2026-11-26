import ConnesCvS.EntryClosed

/-!
# Chain step L3c, part 3b (i): the j-series of an x = 2 entry, split

`Bclosed`'s series `Σ_j (k(0)/(j+1) − Ik(2j + 5/2))` (`EntryClosed`) is split termwise into three per-frequency series

    R1(c) = Σ_j (1/(2(j+1)) − b_j/(b_j² + c²)),  R2(c) = Σ_j c/(b_j² + c²),  R3(c) = Σ_j (b_j² − c²)/(b_j² + c²)²,

(`b_j = 2j + 5/2`), combined over `c ∈ {0, c_n, c_m}` (`Rsum`), plus a geometric part `Gsum` whose terms carry
`e^{−b_j L}` (`series_split`, `Bclosed_split`). `G_trunc` bounds the geometric truncation error. The three `R` series
are what part 3b (ii) gives certified tails for.
-/

open Real

namespace ConnesCvS.EntrySeries

open SineForm EntryClosed

/-- `b_j = 2j + 5/2`. -/
noncomputable def bj (j : ℕ) : ℝ := 2 * j + 5 / 2

lemma bj_pos (j : ℕ) : 0 < bj j := by unfold bj; positivity

lemma bj_ge (j : ℕ) : 2 * ((j : ℝ) + 1) ≤ bj j := by unfold bj; linarith

/-- Series summands. -/
noncomputable def r1 (c : ℝ) (j : ℕ) : ℝ := 1 / (2 * ((j : ℝ) + 1)) - bj j / (bj j ^ 2 + c ^ 2)
noncomputable def r2 (c : ℝ) (j : ℕ) : ℝ := c / (bj j ^ 2 + c ^ 2)
noncomputable def r3 (c : ℝ) (j : ℕ) : ℝ := (bj j ^ 2 - c ^ 2) / (bj j ^ 2 + c ^ 2) ^ 2

lemma summable_inv_sq : Summable (fun j : ℕ => 1 / ((j : ℝ) + 1) ^ 2) := by
  have := (Real.summable_one_div_nat_pow (p := 2)).2 (by norm_num)
  exact (summable_nat_add_iff 1).2 this |>.congr fun j => by push_cast; ring

lemma abs_r2_le (c : ℝ) (j : ℕ) : |r2 c j| ≤ |c| / 4 * (1 / ((j : ℝ) + 1) ^ 2) := by
  unfold r2
  have hb := bj_ge j
  have := bj_pos j
  have hj : (0 : ℝ) < (j : ℝ) + 1 := by positivity
  rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < bj j ^ 2 + c ^ 2), div_le_iff₀ (by positivity)]
  have : 4 * ((j : ℝ) + 1) ^ 2 ≤ bj j ^ 2 + c ^ 2 := by nlinarith [sq_nonneg c]
  have hc := abs_nonneg c
  calc |c| = |c| / 4 * (1 / ((j : ℝ) + 1) ^ 2) * (4 * ((j : ℝ) + 1) ^ 2) := by field_simp
    _ ≤ |c| / 4 * (1 / ((j : ℝ) + 1) ^ 2) * (bj j ^ 2 + c ^ 2) := by gcongr

lemma abs_r3_le (c : ℝ) (j : ℕ) : |r3 c j| ≤ 1 / 4 * (1 / ((j : ℝ) + 1) ^ 2) := by
  unfold r3
  have hb := bj_ge j
  have := bj_pos j
  have hj : (0 : ℝ) < (j : ℝ) + 1 := by positivity
  have hD : 4 * ((j : ℝ) + 1) ^ 2 ≤ bj j ^ 2 + c ^ 2 := by nlinarith [sq_nonneg c]
  have hDp : 0 < bj j ^ 2 + c ^ 2 := by positivity
  rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < (bj j ^ 2 + c ^ 2) ^ 2), div_le_iff₀ (by positivity)]
  have h1 : |bj j ^ 2 - c ^ 2| ≤ bj j ^ 2 + c ^ 2 := by
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg c, sq_nonneg (bj j)]
  calc |bj j ^ 2 - c ^ 2| ≤ bj j ^ 2 + c ^ 2 := h1
    _ = 1 / 4 * (1 / ((j : ℝ) + 1) ^ 2) * (4 * ((j : ℝ) + 1) ^ 2) * (bj j ^ 2 + c ^ 2) := by field_simp
    _ ≤ 1 / 4 * (1 / ((j : ℝ) + 1) ^ 2) * (bj j ^ 2 + c ^ 2) * (bj j ^ 2 + c ^ 2) := by gcongr
    _ = 1 / 4 * (1 / ((j : ℝ) + 1) ^ 2) * (bj j ^ 2 + c ^ 2) ^ 2 := by ring

lemma r1_eq (c : ℝ) (j : ℕ) : r1 c j = (bj j / 2 + c ^ 2) / (2 * ((j : ℝ) + 1) * (bj j ^ 2 + c ^ 2)) := by
  unfold r1
  have hj : (0 : ℝ) < (j : ℝ) + 1 := by positivity
  have hD : 0 < bj j ^ 2 + c ^ 2 := by have := bj_pos j; positivity
  field_simp
  unfold bj; ring

lemma abs_r1_le (c : ℝ) (j : ℕ) : |r1 c j| ≤ (1 + c ^ 2) / 4 * (1 / ((j : ℝ) + 1) ^ 2) := by
  rw [r1_eq]
  have hb := bj_ge j
  have hbp := bj_pos j
  have hj : (0 : ℝ) < (j : ℝ) + 1 := by positivity
  have hD : 0 < bj j ^ 2 + c ^ 2 := by positivity
  rw [abs_of_nonneg (by positivity), div_le_iff₀ (by positivity)]
  have e : (1 + c ^ 2) / 4 * (1 / ((j : ℝ) + 1) ^ 2) * (2 * ((j : ℝ) + 1) * (bj j ^ 2 + c ^ 2)) =
      (1 + c ^ 2) * (bj j ^ 2 + c ^ 2) / (2 * ((j : ℝ) + 1)) := by field_simp; ring
  rw [e, le_div_iff₀ (by positivity)]
  have hb1 : 1 ≤ bj j := by unfold bj; have := (Nat.cast_nonneg j : (0 : ℝ) ≤ j); linarith
  have h1 : (bj j / 2 + c ^ 2) * (2 * ((j : ℝ) + 1)) ≤ (bj j / 2 + c ^ 2) * bj j :=
    mul_le_mul_of_nonneg_left hb (by positivity)
  have h2 : c ^ 2 * bj j ≤ c ^ 2 * bj j ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg c)
  nlinarith [sq_nonneg c, mul_nonneg (sq_nonneg c) (sq_nonneg c)]

lemma summable_r1 (c : ℝ) : Summable (r1 c) :=
  Summable.of_norm_bounded (summable_inv_sq.mul_left _) fun j => by rw [Real.norm_eq_abs]; exact abs_r1_le c j
lemma summable_r2 (c : ℝ) : Summable (r2 c) :=
  Summable.of_norm_bounded (summable_inv_sq.mul_left _) fun j => by rw [Real.norm_eq_abs]; exact abs_r2_le c j
lemma summable_r3 (c : ℝ) : Summable (r3 c) :=
  Summable.of_norm_bounded (summable_inv_sq.mul_left _) fun j => by rw [Real.norm_eq_abs]; exact abs_r3_le c j

/-- The non-exponential parts of the moments. -/
noncomputable def SA (b c : ℝ) : ℝ := c / (b ^ 2 + c ^ 2)
noncomputable def LA (b c L : ℝ) : ℝ := (L * b * (b ^ 2 + c ^ 2) - (b ^ 2 - c ^ 2)) / (b ^ 2 + c ^ 2) ^ 2
noncomputable def LB (b c : ℝ) : ℝ := -((b ^ 2 - c ^ 2) / (b ^ 2 + c ^ 2) ^ 2)

/-- The common shape of `Ik`: a sine-moment part and a `(L − v) cos` part. -/
noncomputable def comb (L : ℝ) (n m : ℕ) (S Lc : ℝ → ℝ) : ℝ :=
  (if n = 0 ∧ m = 0 then Lc 0 else -((-1) ^ (n + m) * (S (cc L m) + S (cc L n)) / (cc L n + cc L m))) +
  (if n = m then Lc (cc L m) else (-1) ^ (n + m) * (S (cc L m) - S (cc L n)) / (cc L n - cc L m))

lemma Ik_eq (L : ℝ) (n m : ℕ) (b : ℝ) :
    Ik L n m b = comb L n m (SA b) (fun c => LA b c L) -
      Real.exp (-(b * L)) * comb L n m (SA b) (LB b) := by
  unfold Ik comb Sf LCf SA LA LB
  split_ifs <;> ring

/-- The per-term combination of the three series. -/
noncomputable def rcomb (L : ℝ) (n m : ℕ) (j : ℕ) : ℝ :=
  (if n = 0 ∧ m = 0 then L * r1 0 j + r3 0 j
    else (-1) ^ (n + m) * (r2 (cc L m) j + r2 (cc L n) j) / (cc L n + cc L m)) +
  (if n = m then L * r1 (cc L m) j + r3 (cc L m) j
    else -((-1) ^ (n + m) * (r2 (cc L m) j - r2 (cc L n) j) / (cc L n - cc L m)))

lemma term_eq (L : ℝ) (n m : ℕ) (j : ℕ) :
    k0 L n m / ((j : ℝ) + 1) - comb L n m (SA (bj j)) (fun c => LA (bj j) c L) = rcomb L n m j := by
  have hb := bj_pos j
  have hj : (j : ℝ) + 1 ≠ 0 := by positivity
  have hD0 : bj j ^ 2 + (0 : ℝ) ^ 2 ≠ 0 := by positivity
  have hDm : bj j ^ 2 + cc L m ^ 2 ≠ 0 := by positivity
  have hDn : bj j ^ 2 + cc L n ^ 2 ≠ 0 := by positivity
  unfold k0 comb rcomb SA LA r1 r2 r3
  split_ifs <;> field_simp <;> ring

/-- The three per-frequency series. -/
noncomputable def R1 (c : ℝ) : ℝ := ∑' j, r1 c j
noncomputable def R2 (c : ℝ) : ℝ := ∑' j, r2 c j
noncomputable def R3 (c : ℝ) : ℝ := ∑' j, r3 c j

/-- Their combination for the entry `(n, m)`. -/
noncomputable def Rsum (L : ℝ) (n m : ℕ) : ℝ :=
  (if n = 0 ∧ m = 0 then L * R1 0 + R3 0
    else (-1) ^ (n + m) * (R2 (cc L m) + R2 (cc L n)) / (cc L n + cc L m)) +
  (if n = m then L * R1 (cc L m) + R3 (cc L m)
    else -((-1) ^ (n + m) * (R2 (cc L m) - R2 (cc L n)) / (cc L n - cc L m)))

lemma hasSum_rcomb (L : ℝ) (n m : ℕ) : HasSum (rcomb L n m) (Rsum L n m) := by
  have h1 := fun c => (summable_r1 c).hasSum
  have h2 := fun c => (summable_r2 c).hasSum
  have h3 := fun c => (summable_r3 c).hasSum
  unfold rcomb Rsum
  refine HasSum.add ?_ ?_
  · split_ifs
    · exact ((h1 0).mul_left L).add (h3 0)
    · exact (((h2 _).add (h2 _)).mul_left _).div_const _
  · split_ifs
    · exact ((h1 _).mul_left L).add (h3 _)
    · exact ((((h2 _).sub (h2 _)).mul_left _).div_const _).neg

lemma abs_SA_le (j : ℕ) (c : ℝ) : |SA (bj j) c| ≤ 1 := by
  unfold SA
  have hb : 5 / 2 ≤ bj j := by unfold bj; have := (Nat.cast_nonneg j : (0 : ℝ) ≤ j); linarith
  rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < bj j ^ 2 + c ^ 2), div_le_one (by positivity)]
  nlinarith [abs_nonneg c, sq_abs c, sq_nonneg (|c| - 1)]

lemma abs_LB_le (j : ℕ) (c : ℝ) : |LB (bj j) c| ≤ 1 := by
  unfold LB
  have hb : 5 / 2 ≤ bj j := by unfold bj; have := (Nat.cast_nonneg j : (0 : ℝ) ≤ j); linarith
  have hD : 1 ≤ bj j ^ 2 + c ^ 2 := by nlinarith [sq_nonneg c]
  rw [abs_neg, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (bj j ^ 2 + c ^ 2) ^ 2),
    div_le_one (by positivity), abs_le]
  constructor <;> nlinarith [sq_nonneg c, sq_nonneg (bj j)]

/-- The size bound for the exponential part. -/
noncomputable def Kc (L : ℝ) (n m : ℕ) : ℝ :=
  (if n = 0 ∧ m = 0 then 1 else 2 / |cc L n + cc L m|) + (if n = m then 1 else 2 / |cc L n - cc L m|)

lemma abs_comb_B_le (L : ℝ) (n m : ℕ) (j : ℕ) : |comb L n m (SA (bj j)) (LB (bj j))| ≤ Kc L n m := by
  unfold comb Kc
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · split_ifs
    · exact abs_LB_le j 0
    · rw [abs_neg, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      gcongr
      exact (abs_add_le _ _).trans (by linarith [abs_SA_le j (cc L m), abs_SA_le j (cc L n)])
  · split_ifs
    · exact abs_LB_le j _
    · rw [abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      gcongr
      exact (abs_sub _ _).trans (by linarith [abs_SA_le j (cc L m), abs_SA_le j (cc L n)])

lemma exp_bj (L : ℝ) (j : ℕ) : Real.exp (-(bj j * L)) = Real.exp (-(5 / 2 * L)) * Real.exp (-(2 * L)) ^ j := by
  rw [← Real.exp_nat_mul, ← Real.exp_add]; unfold bj; ring_nf

lemma summable_G {L : ℝ} (hL : 0 < L) (n m : ℕ) :
    Summable (fun j => Real.exp (-(bj j * L)) * comb L n m (SA (bj j)) (LB (bj j))) := by
  have hq : Real.exp (-(2 * L)) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have hg : Summable (fun j : ℕ => Kc L n m * Real.exp (-(5 / 2 * L)) * Real.exp (-(2 * L)) ^ j) :=
    (summable_geometric_of_lt_one (Real.exp_pos _).le hq).mul_left _
  refine Summable.of_norm_bounded hg fun j => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), exp_bj]
  have := abs_comb_B_le L n m j
  have h0 : 0 ≤ Real.exp (-(5 / 2 * L)) * Real.exp (-(2 * L)) ^ j := by positivity
  nlinarith

/-- The geometric part. -/
noncomputable def Gsum (L : ℝ) (n m : ℕ) : ℝ := ∑' j, Real.exp (-(bj j * L)) * comb L n m (SA (bj j)) (LB (bj j))

/-- **The entry series split**: per-frequency series plus a geometric part. -/
theorem series_split {L : ℝ} (hL : 0 < L) (n m : ℕ) :
    ∑' j : ℕ, (k0 L n m / ((j : ℝ) + 1) - Ik L n m (2 * j + 5 / 2)) = Rsum L n m + Gsum L n m := by
  have e : ∀ j : ℕ, k0 L n m / ((j : ℝ) + 1) - Ik L n m (2 * j + 5 / 2) =
      rcomb L n m j + Real.exp (-(bj j * L)) * comb L n m (SA (bj j)) (LB (bj j)) := by
    intro j
    rw [← term_eq, show (2 * (j : ℝ) + 5 / 2) = bj j from rfl, Ik_eq]
    ring
  simp_rw [e]
  exact ((hasSum_rcomb L n m).add (summable_G hL n m).hasSum).tsum_eq

/-- **Truncation of the geometric part.** -/
theorem G_trunc {L : ℝ} (hL : 0 < L) (n m : ℕ) (J : ℕ) :
    |Gsum L n m - ∑ j ∈ Finset.range J, Real.exp (-(bj j * L)) * comb L n m (SA (bj j)) (LB (bj j))| ≤
      Kc L n m * Real.exp (-(5 / 2 * L)) * Real.exp (-(2 * L)) ^ J / (1 - Real.exp (-(2 * L))) := by
  set g := fun j => Real.exp (-(bj j * L)) * comb L n m (SA (bj j)) (LB (bj j)) with hg
  set q := Real.exp (-(2 * L))
  have hq : q < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have hq0 : 0 ≤ q := (Real.exp_pos _).le
  have hs := summable_G hL n m
  unfold Gsum
  rw [← hs.sum_add_tsum_nat_add J, add_sub_cancel_left]
  have hb : ∀ j, ‖g (j + J)‖ ≤ Kc L n m * Real.exp (-(5 / 2 * L)) * q ^ J * q ^ j := by
    intro j
    rw [Real.norm_eq_abs, hg]; dsimp only
    rw [abs_mul, abs_of_pos (Real.exp_pos _), exp_bj, pow_add]
    have := abs_comb_B_le L n m (j + J)
    have h0 : 0 ≤ Real.exp (-(5 / 2 * L)) * (q ^ j * q ^ J) := by positivity
    nlinarith
  have hgeo : Summable (fun j : ℕ => Kc L n m * Real.exp (-(5 / 2 * L)) * q ^ J * q ^ j) :=
    (summable_geometric_of_lt_one hq0 hq).mul_left _
  calc |∑' j, g (j + J)| = ‖∑' j, g (j + J)‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∑' j, Kc L n m * Real.exp (-(5 / 2 * L)) * q ^ J * q ^ j := tsum_of_norm_bounded hgeo.hasSum hb
    _ = Kc L n m * Real.exp (-(5 / 2 * L)) * q ^ J / (1 - q) := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one hq0 hq]; field_simp

/-- **`Bent` at `x = 2` after the split.** -/
theorem Bclosed_split (n m : ℕ) :
    Bclosed n m = poleR (Real.log 2) n m + (-Real.eulerMascheroniConstant - Real.log π) * k0 (Real.log 2) n m
      - Ik (Real.log 2) n m (1 / 2) + Rsum (Real.log 2) n m + Gsum (Real.log 2) n m := by
  unfold Bclosed
  rw [series_split (Real.log_pos (by norm_num))]
  ring

end ConnesCvS.EntrySeries
