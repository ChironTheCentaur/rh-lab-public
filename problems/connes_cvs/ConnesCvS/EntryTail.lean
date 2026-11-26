import ConnesCvS.EntrySeries

/-!
# Chain step L3c, part 3b (ii): certified tails of the three per-frequency series

`tail_trap` (from Mathlib's trapezoidal rule on each `[j, j+1]`): for `f` with antiderivative `F → 0` and
`|f''| ≤ M_j` on `[j, j+1]`, `Σ_{j ≥ J} f(j) = −F(J) + f(J)/2 + E` with `|E| ≤ Σ_{j ≥ J} M_j / 12`. Applied to the
summands of `R1`, `R2`, `R3` (as functions of `x`, with `b = 2x + 5/2`), with second-derivative majorants summed by
telescoping, it gives `R3_approx`, `R2_approx`, `R1_approx`: each series equals its first `J` terms plus an explicit
main tail term (rational for `R3`, `½ arctan(c/b_J)` for `R2`, `¼ log(b_J² + c²) − ½ log(b_J − ½)` for `R1`) up to an
explicit error of size `1/b_J³`, `|c|/b_J³`, `c²/b_J⁴`.
-/

open Real Set Filter Topology MeasureTheory intervalIntegral

namespace ConnesCvS.EntryTail

open EntrySeries

/-- The trapezoid error on one interval from pointwise first and second derivatives. -/
lemma trap_one {f f1 f2 : ℝ → ℝ} {a b M : ℝ} (hab : a < b)
    (hd : ∀ x ∈ Icc a b, HasDerivAt f (f1 x) x) (hd1 : ∀ x ∈ Icc a b, HasDerivAt f1 (f2 x) x)
    (hM : ∀ x ∈ Icc a b, |f2 x| ≤ M) (hM0 : 0 ≤ M) :
    |(b - a) * ((f a + f b) / 2) - ∫ x in a..b, f x| ≤ (b - a) ^ 3 * M / 12 := by
  have hs : uIcc a b = Icc a b := uIcc_of_le hab.le
  have hu : UniqueDiffOn ℝ (Icc a b) := uniqueDiffOn_Icc hab
  have hdw : ∀ x ∈ Icc a b, derivWithin f (Icc a b) x = f1 x := fun x hx =>
    (hd x hx).hasDerivWithinAt.derivWithin (hu x hx)
  have h_df : DifferentiableOn ℝ f (uIcc a b) := by
    rw [hs]; exact fun x hx => (hd x hx).differentiableAt.differentiableWithinAt
  have h_ddf : DifferentiableOn ℝ (derivWithin f (uIcc a b)) (uIcc a b) := by
    rw [hs]
    refine DifferentiableOn.congr (f := f1) (fun x hx => (hd1 x hx).differentiableAt.differentiableWithinAt) ?_
    exact fun x hx => hdw x hx
  have hbound : ∀ x, |iteratedDerivWithin 2 f (uIcc a b) x| ≤ M := by
    intro x
    rw [hs, iteratedDerivWithin_succ, iteratedDerivWithin_one]
    by_cases hx : x ∈ Icc a b
    · have e : derivWithin (derivWithin f (Icc a b)) (Icc a b) x = f2 x := by
        rw [derivWithin_congr (fun y hy => hdw y hy) (hdw x hx)]
        exact (hd1 x hx).hasDerivWithinAt.derivWithin (hu x hx)
      rw [e]; exact hM x hx
    · rw [derivWithin_zero_of_notMem_closure (by rwa [closure_Icc])]; simpa using hM0
  have h := trapezoidal_error_le h_df h_ddf hbound (N := 1) one_pos
  unfold trapezoidal_error trapezoidal_integral at h
  simp only [Nat.cast_one, div_one, Nat.sub_self, Finset.range_zero, Finset.sum_empty, add_zero, one_pow,
    mul_one] at h
  rwa [abs_of_pos (sub_pos.2 hab)] at h

/-- **Trapezoid tail**: `Σ_{j ≥ J} f(j) = −F(J) + f(J)/2 + E`, `|E| ≤ (Σ_{j ≥ J} M_j)/12`. -/
theorem tail_trap {f F f1 f2 : ℝ → ℝ} {J : ℕ} {M : ℕ → ℝ}
    (hF : ∀ x, (J : ℝ) ≤ x → HasDerivAt F (f x) x) (hlim : Tendsto F atTop (𝓝 0))
    (hd : ∀ x, (J : ℝ) ≤ x → HasDerivAt f (f1 x) x) (hd1 : ∀ x, (J : ℝ) ≤ x → HasDerivAt f1 (f2 x) x)
    (hM : ∀ j : ℕ, J ≤ j → ∀ x ∈ Icc (j : ℝ) (j + 1), |f2 x| ≤ M j) (hMs : Summable M)
    (hfs : Summable (fun j : ℕ => f j)) :
    |∑' j : ℕ, f (j + J : ℕ) - (-F J + f J / 2)| ≤ (∑' j : ℕ, M (j + J)) / 12 := by
  set e : ℕ → ℝ := fun j => (f (j + J : ℕ) + f (j + J + 1 : ℕ)) / 2 - (F (j + J + 1 : ℕ) - F (j + J : ℕ)) with he
  have hM0 : ∀ j : ℕ, J ≤ j → 0 ≤ M j := fun j hj =>
    (abs_nonneg _).trans (hM j hj j ⟨le_rfl, by linarith⟩)
  have hej : ∀ j : ℕ, |e j| ≤ M (j + J) / 12 := by
    intro j
    have hJ : J ≤ j + J := Nat.le_add_left J j
    have hJr : (J : ℝ) ≤ ((j + J : ℕ) : ℝ) := by exact_mod_cast hJ
    have h := trap_one (f := f) (f1 := f1) (f2 := f2) (a := ((j + J : ℕ) : ℝ)) (b := ((j + J : ℕ) : ℝ) + 1)
      (M := M (j + J)) (by linarith) (fun x hx => hd x (by linarith [hx.1]))
      (fun x hx => hd1 x (by linarith [hx.1])) (hM (j + J) hJ) (hM0 _ hJ)
    have hint : ∫ x in ((j + J : ℕ) : ℝ)..((j + J : ℕ) : ℝ) + 1, f x =
        F (((j + J : ℕ) : ℝ) + 1) - F ((j + J : ℕ) : ℝ) := by
      refine integral_eq_sub_of_hasDerivAt (fun x hx => hF x ?_) ?_
      · rw [uIcc_of_le (by linarith)] at hx; linarith [hx.1]
      · refine ContinuousOn.intervalIntegrable fun x hx => ?_
        rw [uIcc_of_le (by linarith)] at hx
        exact (hd x (by linarith [hx.1])).continuousAt.continuousWithinAt
    rw [hint] at h
    simp only [add_sub_cancel_left, one_pow, one_mul] at h
    have e1 : ((j + J + 1 : ℕ) : ℝ) = ((j + J : ℕ) : ℝ) + 1 := by push_cast; ring
    simp only [he, e1]
    exact h
  have hes : Summable e :=
    Summable.of_norm_bounded ((hMs.comp_injective (add_left_injective J)).div_const 12)
      fun j => by rw [Real.norm_eq_abs]; exact hej j
  have hf0 : Summable (fun j : ℕ => f (j + J : ℕ)) := hfs.comp_injective (add_left_injective J)
  have hf1 : Summable (fun j : ℕ => f (j + J + 1 : ℕ)) :=
    hfs.comp_injective (fun a b h => by simpa using h)
  -- the telescoping part
  set d : ℕ → ℝ := fun j => F (j + J + 1 : ℕ) - F (j + J : ℕ) with hdd
  have hd_eq : d = fun j => (f (j + J : ℕ) + f (j + J + 1 : ℕ)) / 2 - e j := by
    funext j; simp [he, hdd]
  have hds : Summable d := by rw [hd_eq]; exact ((hf0.add hf1).div_const 2).sub hes
  have hpart : ∀ N : ℕ, ∑ j ∈ Finset.range N, d j = F (N + J : ℕ) - F J := by
    intro N; induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, ih, hdd]; dsimp only
      rw [show N + 1 + J = N + J + 1 by ring]; ring
  have htend : Tendsto (fun N : ℕ => ∑ j ∈ Finset.range N, d j) atTop (𝓝 (0 - F J)) := by
    simp_rw [hpart]
    refine (hlim.comp ?_).sub_const _
    exact tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat J)
  have htsd : ∑' j, d j = -F J := by
    rw [zero_sub] at htend; exact tendsto_nhds_unique hds.hasSum.tendsto_sum_nat htend
  -- assemble: Σ f(j+J) = f(J)/2 + Σ (f(j+J)+f(j+J+1))/2 ... via Σ f(j+J+1) = Σ f(j+J) − f(J)
  have hshift : ∑' j : ℕ, f (j + J + 1 : ℕ) = ∑' j : ℕ, f (j + J : ℕ) - f J := by
    rw [hf0.tsum_eq_zero_add]; simp only [zero_add]
    have : (fun j : ℕ => f (j + 1 + J : ℕ)) = fun j : ℕ => f (j + J + 1 : ℕ) := by
      funext j; rw [show j + 1 + J = j + J + 1 by ring]
    rw [this]; ring
  have hsum_e : ∑' j, e j = ∑' j : ℕ, f (j + J : ℕ) - f J / 2 + F J := by
    have : e = fun j => (f (j + J : ℕ) + f (j + J + 1 : ℕ)) / 2 - d j := by funext j; simp [he, hdd]
    rw [this, ((hf0.add hf1).div_const 2).tsum_sub hds, tsum_div_const, (hf0.tsum_add hf1), hshift, htsd]
    ring
  have hbound : |∑' j, e j| ≤ (∑' j : ℕ, M (j + J)) / 12 := by
    have hMJ : Summable (fun j : ℕ => M (j + J) / 12) := (hMs.comp_injective (add_left_injective J)).div_const 12
    calc |∑' j, e j| = ‖∑' j, e j‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∑' j, M (j + J) / 12 := tsum_of_norm_bounded hMJ.hasSum fun j => by rw [Real.norm_eq_abs]; exact hej j
      _ = (∑' j : ℕ, M (j + J)) / 12 := tsum_div_const
  rw [hsum_e] at hbound
  convert hbound using 2
  ring


/-- Telescoping majorant: `0 ≤ a j ≤ t j − t (j+1)`, `t → 0` ⇒ `Σ a ≤ t 0`. -/
lemma tsum_le_of_telescope {a t : ℕ → ℝ} (ha : ∀ j, 0 ≤ a j) (hat : ∀ j, a j ≤ t j - t (j + 1))
    (ht : Tendsto t atTop (𝓝 0)) : Summable a ∧ ∑' j, a j ≤ t 0 := by
  have hpart : ∀ N, ∑ j ∈ Finset.range N, a j ≤ t 0 - t N := by
    intro N; induction N with
    | zero => simp
    | succ N ih => rw [Finset.sum_range_succ]; linarith [hat N]
  have htN : ∀ N, 0 ≤ t N := by
    intro N
    -- t is antitone and tends to 0
    have hanti : Antitone t := antitone_nat_of_succ_le fun j => by linarith [ha j, hat j]
    exact hanti.le_of_tendsto ht N
  have hs : Summable a := summable_of_sum_range_le ha (fun N => (hpart N).trans (by linarith [htN N]))
  exact ⟨hs, hs.tsum_le_of_sum_range_le fun N => (hpart N).trans (by linarith [htN N])⟩

lemma inv_pow4_le {β : ℝ} (hβ : 1 < β) : 1 / β ^ 4 ≤ (1 / (β - 1) ^ 3 - 1 / (β + 1) ^ 3) / 6 := by
  have h1 : 0 < β - 1 := by linarith
  rw [div_sub_div _ _ (by positivity) (by positivity), div_div, div_le_div_iff₀ (by positivity) (by positivity)]
  have : ((β - 1) * (β + 1)) ^ 3 ≤ β ^ 6 := by
    have h2 : (β - 1) * (β + 1) ≤ β ^ 2 := by nlinarith
    have h3 : 0 ≤ (β - 1) * (β + 1) := by positivity
    calc ((β - 1) * (β + 1)) ^ 3 ≤ (β ^ 2) ^ 3 := pow_le_pow_left₀ h3 h2 3
      _ = β ^ 6 := by ring
  nlinarith [pow_pos (show (0 : ℝ) < β by linarith) 4]

lemma inv_pow5_le {β : ℝ} (hβ : 1 < β) : 1 / β ^ 5 ≤ (1 / (β - 1) ^ 4 - 1 / (β + 1) ^ 4) / 8 := by
  have h1 : 0 < β - 1 := by linarith
  rw [div_sub_div _ _ (by positivity) (by positivity), div_div, div_le_div_iff₀ (by positivity) (by positivity)]
  have : ((β - 1) * (β + 1)) ^ 4 ≤ β ^ 8 := by
    have h2 : (β - 1) * (β + 1) ≤ β ^ 2 := by nlinarith
    have h3 : 0 ≤ (β - 1) * (β + 1) := by positivity
    calc ((β - 1) * (β + 1)) ^ 4 ≤ (β ^ 2) ^ 4 := pow_le_pow_left₀ h3 h2 4
      _ = β ^ 8 := by ring
  nlinarith [pow_pos (show (0 : ℝ) < β by linarith) 4, pow_pos (show (0 : ℝ) < β by linarith) 6]


noncomputable def bx (x : ℝ) : ℝ := 2 * x + 5 / 2

lemma hasDerivAt_bx (x : ℝ) : HasDerivAt bx 2 x := by
  unfold bx
  convert ((hasDerivAt_id x).const_mul 2).add_const (5 / 2 : ℝ) using 1 <;> first | rfl | ring

lemma comp_bx {g : ℝ → ℝ} {d x : ℝ} (h : HasDerivAt g d (bx x)) :
    HasDerivAt (fun x => g (bx x)) (d * 2) x := h.comp x (hasDerivAt_bx x)

lemma dD (c b : ℝ) : HasDerivAt (fun y => y ^ 2 + c ^ 2) (2 * b) b := by
  convert (hasDerivAt_pow 2 b).add_const (c ^ 2) using 1; push_cast; ring

lemma dDk (c b : ℝ) (k : ℕ) : HasDerivAt (fun y => (y ^ 2 + c ^ 2) ^ k) (k * (b ^ 2 + c ^ 2) ^ (k - 1) * (2 * b)) b :=
  (dD c b).pow k

/-! In the variable `b`. -/

lemma g2_d0 (c b : ℝ) (hb : 0 < b) :
    HasDerivAt (fun y => -(1 / 2) * Real.arctan (c / y)) (c / (b ^ 2 + c ^ 2) / 2) b := by
  have h1 : HasDerivAt (fun y => c / y) (-(c * 1) / b ^ 2) b := by
    convert (hasDerivAt_const b c).div (hasDerivAt_id' b) hb.ne' using 1 <;> simp
  convert (h1.arctan).const_mul (-(1 / 2) : ℝ) using 1
  field_simp

lemma g2_d1 (c b : ℝ) (hb : 0 < b) :
    HasDerivAt (fun y => c / (y ^ 2 + c ^ 2)) (-2 * b * c / (b ^ 2 + c ^ 2) ^ 2) b := by
  have hDp : b ^ 2 + c ^ 2 ≠ 0 := by positivity
  convert (hasDerivAt_const b c).div (dD c b) hDp using 1
  field_simp; ring

lemma g2_d2 (c b : ℝ) (hb : 0 < b) :
    HasDerivAt (fun y => -2 * y * c / (y ^ 2 + c ^ 2) ^ 2) (2 * c * (3 * b ^ 2 - c ^ 2) / (b ^ 2 + c ^ 2) ^ 3) b := by
  have hDp : b ^ 2 + c ^ 2 ≠ 0 := by positivity
  have hn : HasDerivAt (fun y => -2 * y * c) (-2 * 1 * c) b := ((hasDerivAt_id' b).const_mul (-2)).mul_const c
  convert hn.div (dDk c b 2) (pow_ne_zero 2 hDp) using 1
  field_simp; ring

lemma g3_d0 (c b : ℝ) (hb : 0 < b) :
    HasDerivAt (fun y => -(1 / 2) * (y / (y ^ 2 + c ^ 2))) ((b ^ 2 - c ^ 2) / (b ^ 2 + c ^ 2) ^ 2 / 2) b := by
  have hDp : b ^ 2 + c ^ 2 ≠ 0 := by positivity
  convert ((hasDerivAt_id' b).div (dD c b) hDp).const_mul (-(1 / 2) : ℝ) using 1
  field_simp; ring

lemma g3_d1 (c b : ℝ) (hb : 0 < b) :
    HasDerivAt (fun y => (y ^ 2 - c ^ 2) / (y ^ 2 + c ^ 2) ^ 2) (2 * b * (3 * c ^ 2 - b ^ 2) / (b ^ 2 + c ^ 2) ^ 3) b := by
  have hDp : b ^ 2 + c ^ 2 ≠ 0 := by positivity
  have hn : HasDerivAt (fun y => y ^ 2 - c ^ 2) (2 * b) b := by
    convert (hasDerivAt_pow 2 b).sub_const (c ^ 2) using 1 <;> (try push_cast) <;> ring
  convert hn.div (dDk c b 2) (pow_ne_zero 2 hDp) using 1
  field_simp; ring

lemma g3_d2 (c b : ℝ) (hb : 0 < b) :
    HasDerivAt (fun y => 2 * y * (3 * c ^ 2 - y ^ 2) / (y ^ 2 + c ^ 2) ^ 3)
      (6 * (b ^ 4 - 6 * b ^ 2 * c ^ 2 + c ^ 4) / (b ^ 2 + c ^ 2) ^ 4) b := by
  have hDp : b ^ 2 + c ^ 2 ≠ 0 := by positivity
  have hn : HasDerivAt (fun y => 2 * y * (3 * c ^ 2 - y ^ 2)) (2 * 1 * (3 * c ^ 2 - b ^ 2) + 2 * b * (0 - 2 * b)) b := by
    have h1 := (hasDerivAt_id' b).const_mul (2 : ℝ)
    have h2 : HasDerivAt (fun y => 3 * c ^ 2 - y ^ 2) (0 - 2 * b) b := by
      convert (hasDerivAt_const b (3 * c ^ 2)).sub (hasDerivAt_pow 2 b) using 1 <;> (try push_cast) <;> ring
    convert h1.mul h2 using 1 <;> ring
  convert hn.div (dDk c b 3) (pow_ne_zero 3 hDp) using 1
  field_simp; ring

lemma g1_d0 (c b : ℝ) (hb : 1 / 2 < b) :
    HasDerivAt (fun y => 1 / 2 * Real.log (y - 1 / 2) - 1 / 4 * Real.log (y ^ 2 + c ^ 2))
      ((1 / (b - 1 / 2) - b / (b ^ 2 + c ^ 2)) / 2) b := by
  have hb0 : 0 < b := by linarith
  have hDp : b ^ 2 + c ^ 2 ≠ 0 := by positivity
  have h1 : HasDerivAt (fun y => Real.log (y - 1 / 2)) (1 / (b - 1 / 2)) b := by
    convert ((hasDerivAt_id' b).sub_const (1 / 2 : ℝ)).log (by simp; linarith) using 1 <;> simp
  have h2 := (dD c b).log hDp
  convert (h1.const_mul (1 / 2 : ℝ)).sub (h2.const_mul (1 / 4 : ℝ)) using 1
  field_simp; ring

lemma g1_d1 (c b : ℝ) (hb : 1 / 2 < b) :
    HasDerivAt (fun y => 1 / (y - 1 / 2) - y / (y ^ 2 + c ^ 2))
      (-1 / (b - 1 / 2) ^ 2 - (c ^ 2 - b ^ 2) / (b ^ 2 + c ^ 2) ^ 2) b := by
  have hb0 : 0 < b := by linarith
  have hb1 : b - 1 / 2 ≠ 0 := by linarith
  have hDp : b ^ 2 + c ^ 2 ≠ 0 := by positivity
  have h1 : HasDerivAt (fun y => 1 / (y - 1 / 2)) (-(1 * 1) / (b - 1 / 2) ^ 2) b := by
    convert (hasDerivAt_const b (1 : ℝ)).div ((hasDerivAt_id' b).sub_const (1 / 2 : ℝ)) hb1 using 1 <;> simp
  convert h1.sub ((hasDerivAt_id' b).div (dD c b) hDp) using 1
  field_simp; ring

lemma g1_d2 (c b : ℝ) (hb : 1 / 2 < b) :
    HasDerivAt (fun y => -1 / (y - 1 / 2) ^ 2 - (c ^ 2 - y ^ 2) / (y ^ 2 + c ^ 2) ^ 2)
      (2 / (b - 1 / 2) ^ 3 - 2 * b * (b ^ 2 - 3 * c ^ 2) / (b ^ 2 + c ^ 2) ^ 3) b := by
  have hb0 : 0 < b := by linarith
  have hb1 : b - 1 / 2 ≠ 0 := by linarith
  have hDp : b ^ 2 + c ^ 2 ≠ 0 := by positivity
  have h1 : HasDerivAt (fun y => -1 / (y - 1 / 2) ^ 2) (-(-1 * (2 * (b - 1 / 2) * 1)) / ((b - 1 / 2) ^ 2) ^ 2) b := by
    have hp : HasDerivAt (fun y => (y - 1 / 2) ^ 2) (2 * (b - 1 / 2) * 1) b := by
      convert ((hasDerivAt_id' b).sub_const (1 / 2 : ℝ)).pow 2 using 1 <;> simp
    convert (hasDerivAt_const b (-1 : ℝ)).div hp (pow_ne_zero 2 hb1) using 1 <;> simp
  have hn : HasDerivAt (fun y => c ^ 2 - y ^ 2) (0 - 2 * b) b := by
    convert (hasDerivAt_const b (c ^ 2)).sub (hasDerivAt_pow 2 b) using 1 <;> (try push_cast) <;> ring
  convert h1.sub (hn.div (dDk c b 2) (pow_ne_zero 2 hDp)) using 1
  field_simp; ring


lemma bound3 (c : ℝ) {b : ℝ} (hb : 0 < b) :
    |6 * (b ^ 4 - 6 * b ^ 2 * c ^ 2 + c ^ 4) / (b ^ 2 + c ^ 2) ^ 4| ≤ 18 / b ^ 4 := by
  have hD : 0 < b ^ 2 + c ^ 2 := by positivity
  rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < (b ^ 2 + c ^ 2) ^ 4), div_le_div_iff₀ (by positivity) (by positivity)]
  have h1 : |6 * (b ^ 4 - 6 * b ^ 2 * c ^ 2 + c ^ 4)| ≤ 18 * (b ^ 2 + c ^ 2) ^ 2 := by
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg (b ^ 2 - c ^ 2), mul_nonneg (sq_nonneg b) (sq_nonneg c)]
  have h2 : b ^ 4 ≤ (b ^ 2 + c ^ 2) ^ 2 := by nlinarith [sq_nonneg c, sq_nonneg b, mul_nonneg (sq_nonneg b) (sq_nonneg c)]
  calc |6 * (b ^ 4 - 6 * b ^ 2 * c ^ 2 + c ^ 4)| * b ^ 4 ≤ 18 * (b ^ 2 + c ^ 2) ^ 2 * (b ^ 2 + c ^ 2) ^ 2 :=
        mul_le_mul h1 h2 (by positivity) (by positivity)
    _ = 18 * (b ^ 2 + c ^ 2) ^ 4 := by ring

lemma bound2 (c : ℝ) {b : ℝ} (hb : 0 < b) :
    |2 * c * (3 * b ^ 2 - c ^ 2) / (b ^ 2 + c ^ 2) ^ 3| ≤ 6 * |c| / b ^ 4 := by
  have hD : 0 < b ^ 2 + c ^ 2 := by positivity
  rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < (b ^ 2 + c ^ 2) ^ 3), div_le_div_iff₀ (by positivity) (by positivity)]
  have h1 : |2 * c * (3 * b ^ 2 - c ^ 2)| ≤ 6 * |c| * (b ^ 2 + c ^ 2) := by
    rw [abs_mul, abs_mul, abs_two, mul_assoc]
    have : |3 * b ^ 2 - c ^ 2| ≤ 3 * (b ^ 2 + c ^ 2) := by rw [abs_le]; constructor <;> nlinarith [sq_nonneg c, sq_nonneg b]
    nlinarith [abs_nonneg c]
  have h2 : b ^ 4 ≤ (b ^ 2 + c ^ 2) ^ 2 := by nlinarith [sq_nonneg c, sq_nonneg b, mul_nonneg (sq_nonneg b) (sq_nonneg c)]
  calc |2 * c * (3 * b ^ 2 - c ^ 2)| * b ^ 4 ≤ 6 * |c| * (b ^ 2 + c ^ 2) * (b ^ 2 + c ^ 2) ^ 2 :=
        mul_le_mul h1 h2 (by positivity) (by positivity)
    _ = 6 * |c| * (b ^ 2 + c ^ 2) ^ 3 := by ring

lemma bound1 (c : ℝ) {b : ℝ} (hb : 1 ≤ b) :
    |2 / (b - 1 / 2) ^ 3 - 2 * b * (b ^ 2 - 3 * c ^ 2) / (b ^ 2 + c ^ 2) ^ 3| ≤
      3 / (b - 1 / 2) ^ 4 + 12 * c ^ 2 / b ^ 5 := by
  have hb0 : 0 < b := by linarith
  have hb1 : 0 < b - 1 / 2 := by linarith
  have hD : 0 < b ^ 2 + c ^ 2 := by positivity
  set P := 1 / (b - 1 / 2) ^ 3 - 1 / b ^ 3 with hP
  set Q := 1 / b ^ 3 - b * (b ^ 2 - 3 * c ^ 2) / (b ^ 2 + c ^ 2) ^ 3 with hQ
  have e : 2 / (b - 1 / 2) ^ 3 - 2 * b * (b ^ 2 - 3 * c ^ 2) / (b ^ 2 + c ^ 2) ^ 3 = 2 * (P + Q) := by
    rw [hP, hQ]; ring
  have hPe : P = (3 / 2 * b ^ 2 - 3 / 4 * b + 1 / 8) / ((b - 1 / 2) ^ 3 * b ^ 3) := by
    rw [hP, div_sub_div _ _ (by positivity) (by positivity)]; congr 1 <;> ring
  have hQe : Q = (6 * b ^ 4 * c ^ 2 + 3 * b ^ 2 * c ^ 4 + c ^ 6) / (b ^ 3 * (b ^ 2 + c ^ 2) ^ 3) := by
    rw [hQ]; field_simp; ring
  have hP0 : 0 ≤ P := by rw [hPe]; apply div_nonneg _ (by positivity); nlinarith
  have hQ0 : 0 ≤ Q := by rw [hQe]; positivity
  have hP1 : P ≤ 3 / 2 / (b - 1 / 2) ^ 4 := by
    rw [hPe, div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 : (3 / 2 * b ^ 2 - 3 / 4 * b + 1 / 8) ≤ 3 / 2 * b ^ 2 := by nlinarith
    have h2 : (b - 1 / 2) ^ 4 ≤ (b - 1 / 2) ^ 3 * b := by
      have : (b - 1 / 2) ^ 4 = (b - 1 / 2) ^ 3 * (b - 1 / 2) := by ring
      rw [this]; exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    calc (3 / 2 * b ^ 2 - 3 / 4 * b + 1 / 8) * (b - 1 / 2) ^ 4 ≤ 3 / 2 * b ^ 2 * ((b - 1 / 2) ^ 3 * b) :=
          mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = 3 / 2 * ((b - 1 / 2) ^ 3 * b ^ 3) := by ring
  have hQ1 : Q ≤ 6 * c ^ 2 / b ^ 5 := by
    rw [hQe, div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 : 6 * b ^ 4 * c ^ 2 + 3 * b ^ 2 * c ^ 4 + c ^ 6 ≤ 6 * c ^ 2 * (b ^ 2 + c ^ 2) ^ 2 := by
      nlinarith [pow_nonneg (sq_nonneg c) 3, mul_nonneg (sq_nonneg b) (pow_nonneg (sq_nonneg c) 2)]
    have h2 : b ^ 5 * (6 * c ^ 2 * (b ^ 2 + c ^ 2) ^ 2) ≤ 6 * c ^ 2 * (b ^ 3 * (b ^ 2 + c ^ 2) ^ 3) := by
      have : b ^ 2 ≤ b ^ 2 + c ^ 2 := by nlinarith [sq_nonneg c]
      have h3 : b ^ 5 * (b ^ 2 + c ^ 2) ^ 2 ≤ b ^ 3 * (b ^ 2 + c ^ 2) ^ 3 := by
        have : b ^ 5 * (b ^ 2 + c ^ 2) ^ 2 = b ^ 3 * (b ^ 2 + c ^ 2) ^ 2 * b ^ 2 := by ring
        rw [this, show b ^ 3 * (b ^ 2 + c ^ 2) ^ 3 = b ^ 3 * (b ^ 2 + c ^ 2) ^ 2 * (b ^ 2 + c ^ 2) by ring]
        exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg c]) (by positivity)
      nlinarith [sq_nonneg c]
    nlinarith [pow_pos hb0 5]
  rw [e, abs_of_nonneg (by positivity)]
  have e1 : 3 / (b - 1 / 2) ^ 4 = 2 * (3 / 2 / (b - 1 / 2) ^ 4) := by ring
  have e2 : 12 * c ^ 2 / b ^ 5 = 2 * (6 * c ^ 2 / b ^ 5) := by ring
  rw [e1, e2]; linarith


/-! ### Tail sums of the majorants -/

lemma bj_succ (j : ℕ) : bj (j + 1) = bj j + 2 := by unfold bj; push_cast; ring

lemma bj_ge' (j : ℕ) : 5 / 2 ≤ bj j := by unfold bj; have := (Nat.cast_nonneg j : (0 : ℝ) ≤ j); linarith

lemma tendsto_bj : Tendsto bj atTop atTop := by
  unfold bj
  exact tendsto_atTop_add_const_right _ _ (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num))

lemma tendsto_inv_pow_shift (s : ℝ) (k : ℕ) (hk : k ≠ 0) (J : ℕ) :
    Tendsto (fun j : ℕ => 1 / (bj (j + J) - s) ^ k) atTop (𝓝 0) := by
  have h : Tendsto (fun j : ℕ => bj (j + J) - s) atTop atTop :=
    tendsto_atTop_add_const_right _ _ (tendsto_bj.comp (tendsto_add_atTop_nat J))
  simp_rw [one_div]
  exact (tendsto_inv_atTop_zero.comp (tendsto_pow_atTop hk |>.comp h))

lemma sum4 (J : ℕ) : Summable (fun j : ℕ => 1 / bj (j + J) ^ 4) ∧
    ∑' j : ℕ, 1 / bj (j + J) ^ 4 ≤ 1 / (bj J - 1) ^ 3 / 6 := by
  have := tsum_le_of_telescope (a := fun j : ℕ => 1 / bj (j + J) ^ 4)
    (t := fun j : ℕ => 1 / (bj (j + J) - 1) ^ 3 / 6) (fun j => by have := bj_pos (j + J); positivity)
    (fun j => by
      have h := inv_pow4_le (β := bj (j + J)) (by linarith [bj_ge' (j + J)])
      simp only [show j + 1 + J = (j + J) + 1 by ring, bj_succ]
      convert h using 2; ring_nf)
    (by simpa using (tendsto_inv_pow_shift 1 3 (by norm_num) J).div_const 6)
  simpa using this

lemma sum5 (J : ℕ) : Summable (fun j : ℕ => 1 / bj (j + J) ^ 5) ∧
    ∑' j : ℕ, 1 / bj (j + J) ^ 5 ≤ 1 / (bj J - 1) ^ 4 / 8 := by
  have := tsum_le_of_telescope (a := fun j : ℕ => 1 / bj (j + J) ^ 5)
    (t := fun j : ℕ => 1 / (bj (j + J) - 1) ^ 4 / 8) (fun j => by have := bj_pos (j + J); positivity)
    (fun j => by
      have h := inv_pow5_le (β := bj (j + J)) (by linarith [bj_ge' (j + J)])
      simp only [show j + 1 + J = (j + J) + 1 by ring, bj_succ]
      convert h using 2; ring_nf)
    (by simpa using (tendsto_inv_pow_shift 1 4 (by norm_num) J).div_const 8)
  simpa using this

lemma sum4h (J : ℕ) : Summable (fun j : ℕ => 1 / (bj (j + J) - 1 / 2) ^ 4) ∧
    ∑' j : ℕ, 1 / (bj (j + J) - 1 / 2) ^ 4 ≤ 1 / (bj J - 3 / 2) ^ 3 / 6 := by
  have := tsum_le_of_telescope (a := fun j : ℕ => 1 / (bj (j + J) - 1 / 2) ^ 4)
    (t := fun j : ℕ => 1 / (bj (j + J) - 3 / 2) ^ 3 / 6) (fun j => by
      have := bj_ge' (j + J); have : 0 < bj (j + J) - 1 / 2 := by linarith
      positivity)
    (fun j => by
      have h := inv_pow4_le (β := bj (j + J) - 1 / 2) (by linarith [bj_ge' (j + J)])
      simp only [show j + 1 + J = (j + J) + 1 by ring, bj_succ]
      convert h using 2; ring_nf)
    (by simpa using (tendsto_inv_pow_shift (3 / 2) 3 (by norm_num) J).div_const 6)
  simpa using this

lemma assemble {r : ℕ → ℝ} (hr : Summable r) {T E : ℝ} (J : ℕ) (h : |∑' j : ℕ, r (j + J) - T| ≤ E) :
    |∑' j, r j - (∑ j ∈ Finset.range J, r j + T)| ≤ E := by
  rw [← hr.sum_add_tsum_nat_add J]; convert h using 2; ring

lemma bx_pos {J : ℕ} {x : ℝ} (hx : (J : ℝ) ≤ x) : 0 < bx x := by
  unfold bx; have := (Nat.cast_nonneg J : (0 : ℝ) ≤ J); linarith

lemma bx_ge {j : ℕ} {x : ℝ} (hx : x ∈ Icc (j : ℝ) (j + 1)) : bj j ≤ bx x := by
  unfold bx bj; linarith [hx.1]

lemma tendsto_bx : Tendsto bx atTop atTop := by
  unfold bx; exact tendsto_atTop_add_const_right _ _ (tendsto_id.const_mul_atTop (by norm_num))

lemma inv_pow_mono {k : ℕ} {j : ℕ} {x : ℝ} (hx : x ∈ Icc (j : ℝ) (j + 1)) : 1 / bx x ^ k ≤ 1 / bj j ^ k :=
  one_div_le_one_div_of_le (pow_pos (bj_pos j) k) (pow_le_pow_left₀ (bj_pos j).le (bx_ge hx) k)

/-- **`R3` to `J` terms plus a rational tail**, error `≤ 1/(b_J − 1)³`. -/
theorem R3_approx (c : ℝ) (J : ℕ) :
    |R3 c - (∑ j ∈ Finset.range J, r3 c j + (bj J / (bj J ^ 2 + c ^ 2) / 2 + r3 c J / 2))| ≤
      1 / (bj J - 1) ^ 3 := by
  unfold R3
  refine assemble (summable_r3 c) J ?_
  have key := tail_trap (J := J) (f := fun x => (bx x ^ 2 - c ^ 2) / (bx x ^ 2 + c ^ 2) ^ 2)
    (F := fun x => -(1 / 2) * (bx x / (bx x ^ 2 + c ^ 2)))
    (f1 := fun x => 2 * bx x * (3 * c ^ 2 - bx x ^ 2) / (bx x ^ 2 + c ^ 2) ^ 3 * 2)
    (f2 := fun x => 6 * (bx x ^ 4 - 6 * bx x ^ 2 * c ^ 2 + c ^ 4) / (bx x ^ 2 + c ^ 2) ^ 4 * 2 * 2)
    (M := fun j => 72 * (1 / bj j ^ 4))
    (fun x hx => (comp_bx (g3_d0 c (bx x) (bx_pos hx))).congr_deriv (by ring))
    (by
      have h0 : Tendsto (fun x => bx x / (bx x ^ 2 + c ^ 2)) atTop (𝓝 0) := by
        refine squeeze_zero_norm' ?_ (tendsto_inv_atTop_zero.comp tendsto_bx)
        filter_upwards [tendsto_bx.eventually_gt_atTop 0] with x hx
        rw [Real.norm_eq_abs, abs_of_pos (by positivity), Function.comp_apply, div_le_iff₀ (by positivity)]
        rw [inv_mul_eq_div, le_div_iff₀ hx]; nlinarith [sq_nonneg c]
      simpa using h0.const_mul (-(1 / 2) : ℝ))
    (fun x hx => comp_bx (g3_d1 c (bx x) (bx_pos hx)))
    (fun x hx => (comp_bx (g3_d2 c (bx x) (bx_pos hx))).mul_const 2)
    (fun j _ x hx => by
      have hb := bx_ge hx
      have hbp := bj_pos j
      have hxp : 0 < bx x := lt_of_lt_of_le hbp hb
      have h1 := bound3 c hxp
      have h2 := inv_pow_mono (k := 4) hx
      rw [show 6 * (bx x ^ 4 - 6 * bx x ^ 2 * c ^ 2 + c ^ 4) / (bx x ^ 2 + c ^ 2) ^ 4 * 2 * 2 =
        4 * (6 * (bx x ^ 4 - 6 * bx x ^ 2 * c ^ 2 + c ^ 4) / (bx x ^ 2 + c ^ 2) ^ 4) by ring, abs_mul,
        abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      have : 18 / bx x ^ 4 = 18 * (1 / bx x ^ 4) := by ring
      nlinarith)
    (by simpa using ((sum4 0).1.mul_left 72))
    (summable_r3 c)
  have hM : (∑' j : ℕ, 72 * (1 / bj (j + J) ^ 4)) / 12 ≤ 1 / (bj J - 1) ^ 3 := by
    rw [tsum_mul_left]
    have := (sum4 J).2
    have h6 : 0 < bj J - 1 := by linarith [bj_ge' J]
    have : 72 * (1 / (bj J - 1) ^ 3 / 6) / 12 = 1 / (bj J - 1) ^ 3 := by ring
    nlinarith
  refine le_trans (le_of_eq ?_) (key.trans hM)
  congr 2
  simp only [neg_mul, neg_neg]
  show bj J / (bj J ^ 2 + c ^ 2) / 2 + r3 c J / 2 = 1 / 2 * (bj J / (bj J ^ 2 + c ^ 2)) + r3 c J / 2
  ring

/-- **`R2` to `J` terms plus `½ arctan(c/b_J)`**, error `≤ |c|/(3(b_J − 1)³)`. -/
theorem R2_approx (c : ℝ) (J : ℕ) :
    |R2 c - (∑ j ∈ Finset.range J, r2 c j + (Real.arctan (c / bj J) / 2 + r2 c J / 2))| ≤
      |c| / (3 * (bj J - 1) ^ 3) := by
  unfold R2
  refine assemble (summable_r2 c) J ?_
  have key := tail_trap (J := J) (f := fun x => c / (bx x ^ 2 + c ^ 2))
    (F := fun x => -(1 / 2) * Real.arctan (c / bx x))
    (f1 := fun x => -2 * bx x * c / (bx x ^ 2 + c ^ 2) ^ 2 * 2)
    (f2 := fun x => 2 * c * (3 * bx x ^ 2 - c ^ 2) / (bx x ^ 2 + c ^ 2) ^ 3 * 2 * 2)
    (M := fun j => 24 * |c| * (1 / bj j ^ 4))
    (fun x hx => (comp_bx (g2_d0 c (bx x) (bx_pos hx))).congr_deriv (by ring))
    (by
      have h0 : Tendsto (fun x => c / bx x) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_bx
      have h1 := ((Real.continuous_arctan.tendsto 0).comp h0).const_mul (-(1 / 2) : ℝ)
      simpa using h1)
    (fun x hx => comp_bx (g2_d1 c (bx x) (bx_pos hx)))
    (fun x hx => (comp_bx (g2_d2 c (bx x) (bx_pos hx))).mul_const 2)
    (fun j _ x hx => by
      have hb := bx_ge hx
      have hbp := bj_pos j
      have hxp : 0 < bx x := lt_of_lt_of_le hbp hb
      have h1 := bound2 c hxp
      have h2 := inv_pow_mono (k := 4) hx
      rw [show 2 * c * (3 * bx x ^ 2 - c ^ 2) / (bx x ^ 2 + c ^ 2) ^ 3 * 2 * 2 =
        4 * (2 * c * (3 * bx x ^ 2 - c ^ 2) / (bx x ^ 2 + c ^ 2) ^ 3) by ring, abs_mul,
        abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      have : 6 * |c| / bx x ^ 4 = 6 * |c| * (1 / bx x ^ 4) := by ring
      have hc := abs_nonneg c
      nlinarith [mul_le_mul_of_nonneg_left h2 hc])
    (by simpa [mul_assoc] using ((sum4 0).1.mul_left (24 * |c|)))
    (summable_r2 c)
  have hM : (∑' j : ℕ, 24 * |c| * (1 / bj (j + J) ^ 4)) / 12 ≤ |c| / (3 * (bj J - 1) ^ 3) := by
    rw [tsum_mul_left]
    have := (sum4 J).2
    have h6 : 0 < bj J - 1 := by linarith [bj_ge' J]
    have : 24 * |c| * (1 / (bj J - 1) ^ 3 / 6) / 12 = |c| / (3 * (bj J - 1) ^ 3) := by field_simp; ring
    have hc := abs_nonneg c
    nlinarith [mul_le_mul_of_nonneg_left this.le hc]
  refine le_trans (le_of_eq ?_) (key.trans hM)
  congr 2
  show Real.arctan (c / bj J) / 2 + r2 c J / 2 = -(-(1 / 2) * Real.arctan (c / bj J)) + r2 c J / 2
  ring

lemma tendsto_log_ratio (c : ℝ) :
    Tendsto (fun x => Real.log ((bx x ^ 2 + c ^ 2) / (bx x - 1 / 2) ^ 2)) atTop (𝓝 0) := by
  set φ : ℝ → ℝ := fun u => (1 + c ^ 2 * u ^ 2) / (1 - u / 2) ^ 2 with hφ
  have hφc : ContinuousAt φ 0 := by
    apply ContinuousAt.div (by fun_prop) (by fun_prop); norm_num
  have hu : Tendsto (fun x => (bx x)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp tendsto_bx
  have h1 : Tendsto (fun x => φ (bx x)⁻¹) atTop (𝓝 1) := by
    have := hφc.tendsto.comp hu
    have e : φ 0 = 1 := by simp [hφ]
    rw [e] at this; exact this
  have h2 : Tendsto (fun x => (bx x ^ 2 + c ^ 2) / (bx x - 1 / 2) ^ 2) atTop (𝓝 1) := by
    refine h1.congr' ?_
    filter_upwards [tendsto_bx.eventually_gt_atTop 1] with x hx
    simp only [hφ]
    have h3 : bx x - 1 / 2 ≠ 0 := by linarith
    have h4 : bx x ≠ 0 := by linarith
    field_simp
  have := (Real.continuousAt_log one_ne_zero).tendsto.comp h2
  rw [Real.log_one] at this; exact this

/-- **`R1` to `J` terms plus `¼ log(b_J² + c²) − ½ log(b_J − ½)`**, error `≤ 1/(6(b_J − 3/2)³) + c²/(2(b_J − 1)⁴)`. -/
theorem R1_approx (c : ℝ) (J : ℕ) :
    |R1 c - (∑ j ∈ Finset.range J, r1 c j +
        (Real.log (bj J ^ 2 + c ^ 2) / 4 - Real.log (bj J - 1 / 2) / 2 + r1 c J / 2))| ≤
      1 / (6 * (bj J - 3 / 2) ^ 3) + c ^ 2 / (2 * (bj J - 1) ^ 4) := by
  set f : ℝ → ℝ := fun x => 1 / (bx x - 1 / 2) - bx x / (bx x ^ 2 + c ^ 2) with hf
  have hfj : ∀ j : ℕ, f j = r1 c j := by
    intro j; simp only [hf, r1]; unfold bx bj
    rw [show 2 * (j : ℝ) + 5 / 2 - 1 / 2 = 2 * ((j : ℝ) + 1) by ring]
  have hs : Summable (fun j : ℕ => f j) := (summable_r1 c).congr fun j => (hfj j).symm
  unfold R1
  refine assemble (summable_r1 c) J ?_
  have key := tail_trap (J := J) (f := f)
    (F := fun x => 1 / 2 * Real.log (bx x - 1 / 2) - 1 / 4 * Real.log (bx x ^ 2 + c ^ 2))
    (f1 := fun x => (-1 / (bx x - 1 / 2) ^ 2 - (c ^ 2 - bx x ^ 2) / (bx x ^ 2 + c ^ 2) ^ 2) * 2)
    (f2 := fun x => (2 / (bx x - 1 / 2) ^ 3 - 2 * bx x * (bx x ^ 2 - 3 * c ^ 2) / (bx x ^ 2 + c ^ 2) ^ 3) * 2 * 2)
    (M := fun j => 12 * (1 / (bj j - 1 / 2) ^ 4) + 48 * c ^ 2 * (1 / bj j ^ 5))
    (fun x hx => (comp_bx (g1_d0 c (bx x) (by have := bx_pos hx; unfold bx at *; linarith [(Nat.cast_nonneg J : (0 : ℝ) ≤ J)]))).congr_deriv (by ring))
    (by
      have h := (tendsto_log_ratio c).const_mul (-(1 / 4) : ℝ)
      rw [mul_zero] at h
      refine h.congr' ?_
      filter_upwards [tendsto_bx.eventually_gt_atTop 1] with x hx
      have h3 : 0 < bx x - 1 / 2 := by linarith
      rw [Real.log_div (by positivity) (by positivity), Real.log_pow]; push_cast; ring)
    (fun x hx => comp_bx (g1_d1 c (bx x) (by unfold bx; linarith [(Nat.cast_nonneg J : (0 : ℝ) ≤ J)])))
    (fun x hx => (comp_bx (g1_d2 c (bx x) (by unfold bx; linarith [(Nat.cast_nonneg J : (0 : ℝ) ≤ J)]))).mul_const 2)
    (fun j _ x hx => by
      have hb := bx_ge hx
      have hbj := bj_ge' j
      have hx1 : 1 ≤ bx x := by linarith
      have h1 := bound1 c hx1
      have h2 := inv_pow_mono (k := 5) hx
      have h3 : 1 / (bx x - 1 / 2) ^ 4 ≤ 1 / (bj j - 1 / 2) ^ 4 :=
        one_div_le_one_div_of_le (pow_pos (by linarith) 4) (pow_le_pow_left₀ (by linarith) (by linarith) 4)
      rw [show (2 / (bx x - 1 / 2) ^ 3 - 2 * bx x * (bx x ^ 2 - 3 * c ^ 2) / (bx x ^ 2 + c ^ 2) ^ 3) * 2 * 2 =
        4 * (2 / (bx x - 1 / 2) ^ 3 - 2 * bx x * (bx x ^ 2 - 3 * c ^ 2) / (bx x ^ 2 + c ^ 2) ^ 3) by ring, abs_mul,
        abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      have e1 : 3 / (bx x - 1 / 2) ^ 4 = 3 * (1 / (bx x - 1 / 2) ^ 4) := by ring
      have e2 : 12 * c ^ 2 / bx x ^ 5 = 12 * c ^ 2 * (1 / bx x ^ 5) := by ring
      rw [e1, e2] at h1
      nlinarith [mul_le_mul_of_nonneg_left h2 (sq_nonneg c)])
    (by
      have := ((sum4h 0).1.mul_left 12).add ((sum5 0).1.mul_left (48 * c ^ 2))
      simpa using this)
    hs
  have hM : (∑' j : ℕ, (12 * (1 / (bj (j + J) - 1 / 2) ^ 4) + 48 * c ^ 2 * (1 / bj (j + J) ^ 5))) / 12 ≤
      1 / (6 * (bj J - 3 / 2) ^ 3) + c ^ 2 / (2 * (bj J - 1) ^ 4) := by
    rw [((sum4h J).1.mul_left 12).tsum_add ((sum5 J).1.mul_left (48 * c ^ 2)), tsum_mul_left, tsum_mul_left]
    have h4 := (sum4h J).2
    have h5 := (sum5 J).2
    have hJ := bj_ge' J
    have e : (12 * (1 / (bj J - 3 / 2) ^ 3 / 6) + 48 * c ^ 2 * (1 / (bj J - 1) ^ 4 / 8)) / 12 =
        1 / (6 * (bj J - 3 / 2) ^ 3) + c ^ 2 / (2 * (bj J - 1) ^ 4) := by
      have : bj J - 3 / 2 ≠ 0 := by linarith
      have : bj J - 1 ≠ 0 := by linarith
      field_simp; ring
    rw [← e]
    have := mul_le_mul_of_nonneg_left h5 (by positivity : (0 : ℝ) ≤ 48 * c ^ 2)
    linarith
  have hshift : ∑' j : ℕ, r1 c (j + J) = ∑' j : ℕ, f ((j + J : ℕ) : ℝ) := tsum_congr fun j => (hfj _).symm
  rw [hshift]
  refine le_trans (le_of_eq ?_) (key.trans hM)
  congr 2
  rw [hfj J]
  show Real.log (bj J ^ 2 + c ^ 2) / 4 - Real.log (bj J - 1 / 2) / 2 + r1 c J / 2 =
    -(1 / 2 * Real.log (bj J - 1 / 2) - 1 / 4 * Real.log (bj J ^ 2 + c ^ 2)) + r1 c J / 2
  ring

end ConnesCvS.EntryTail
