import ConnesCvS.EntryClosed

/-!
# Connes x = 3, rung X3-1: every entry of the x = 3 form as an explicit real number

At `L = log 3` the basis test function `kb L n m` (support `[−L, L]`) meets exactly one prime power strictly inside its
support, `k = 2`; `k = 3` sits on the support edge (`kb` vanishes there, `WeilEntries.conv_edge`) and `k ≥ 4` lies
outside. So, unlike `x = 2` (`WeilEntries.prime_sum_log2`), the prime sum of zeta23's `literatureRHS` is one term:

| Lean name | statement |
|---|---|
| `prime_sum_log3` | the prime sum is `(log 2/√2)(kb(log 2) + kb(−log 2))` |
| `Bent_log3` | `Bent (log 3) n m` = pole term − that prime term + archimedean integral |
| `Bent_log3_series` | the same with the archimedean integral as the time-domain series of `ArchSeries.arch_series` |
| **`Bent_log3_closed`** | `Bent (log 3) n m = Bclosed3 n m`, an explicit real number |

    Bclosed3 n m = poleR + (−γ − log π) k(0) − Ik(1/2) + Σ_j (k(0)/(j+1) − Ik(2j + 5/2))
                   − (√2 log 2) (F1 + F2)(log 2) / 2,

all at `L = log 3`; `(F1 + F2)/2` at `x = log 2` is `conv_cb_closed`. No hypotheses, no `sorry`. Next rung (X3-2): the
entry box for `Bclosed3` (the x = 2 box, `EntryBox`, with `3^{−b}` in place of `2^{−b}` and the extra prime term).
-/

open Real MeasureTheory Set Complex

namespace ConnesCvS.EntryClosedX3

open SineForm TestFn Transform WeilBilinear WeilEntries ArchSeries EntryClosed

lemma log3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)

lemma log2_le_log3 : Real.log 2 ≤ Real.log 3 := Real.log_le_log (by norm_num) (by norm_num)

lemma log2_nonneg : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)

/-- **The prime sum at `x = 3` is the single `k = 2` term.** -/
theorem prime_sum_log3 (n m : ℕ) :
    (∑' k : ℕ, ((ArithmeticFunction.vonMangoldt k / Real.sqrt k : ℝ) : ℂ) *
      (kb (Real.log 3) n m (Real.log k) + kb (Real.log 3) n m (-Real.log k))) =
      ((Real.log 2 / Real.sqrt 2 : ℝ) : ℂ) *
        (kb (Real.log 3) n m (Real.log 2) + kb (Real.log 3) n m (-Real.log 2)) := by
  set L := Real.log 3 with hLdef
  have hL : 0 < L := log3_pos
  rw [tsum_eq_single 2]
  · rw [ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_two]
    push_cast
    rfl
  intro k hk2
  rcases Nat.lt_or_ge k 3 with hk | hk
  · interval_cases k <;> simp_all
  rcases Nat.eq_or_lt_of_le hk with hk | hk
  · subst hk
    obtain ⟨e1, e2⟩ := conv_edge hL (cb L n) (cb L m)
    simp only [kb, Nat.cast_ofNat, ← hLdef, e1, e2]; simp
  · have hlog : L < Real.log k := Real.log_lt_log (by norm_num) (by exact_mod_cast hk)
    have hout : ∀ x : ℝ, L < |x| → kb L n m x = 0 := fun x hx => by
      unfold kb
      rw [conv_eq_zero _ _ (fun h => by rw [Set.mem_Icc] at h; exact absurd (abs_le.mpr h) (not_le.mpr hx))]
      simp
    have h0 : 0 ≤ Real.log k := le_of_lt (lt_trans hL hlog)
    rw [hout _ (by rwa [abs_of_nonneg h0]), hout _ (by rwa [abs_neg, abs_of_nonneg h0])]
    simp

/-- At `L = log 3`, `Bent` is the pole term minus the `k = 2` prime term plus the archimedean integral. -/
theorem Bent_log3 (n m : ℕ) :
    Bent (Real.log 3) n m =
      Zeta23.paperFT (kb (Real.log 3) n m) (I / 2) + Zeta23.paperFT (kb (Real.log 3) n m) (-I / 2)
      - ((Real.log 2 / Real.sqrt 2 : ℝ) : ℂ) *
          (kb (Real.log 3) n m (Real.log 2) + kb (Real.log 3) n m (-Real.log 2))
      + (1 / (2 * π) : ℂ) * ∫ r : ℝ, Zeta23.paperFT (kb (Real.log 3) n m) r * (Zeta23.EF.gammaBracket r : ℂ) := by
  unfold Bent Zeta23.EF.literatureRHS
  rw [prime_sum_log3]

/-- **`Bent` at `x = 3` as poles, the prime term and the time-domain series.** -/
theorem Bent_log3_series (n m : ℕ) :
    Bent (Real.log 3) n m =
      En (Real.log 3) n (I / 2) * En (Real.log 3) m (I / 2) + En (Real.log 3) n (-I / 2) * En (Real.log 3) m (-I / 2)
      - ((Real.log 2 / Real.sqrt 2 : ℝ) : ℂ) *
          (kb (Real.log 3) n m (Real.log 2) + kb (Real.log 3) n m (-Real.log 2))
      + (1 / (2 * π) : ℂ) * (((-Real.eulerMascheroniConstant - Real.log π : ℝ) : ℂ) * (2 * π * kb (Real.log 3) n m 0)
        - 2 * π * (∫ v : ℝ, kb (Real.log 3) n m v * (Real.exp (-(1 / 2 * |v|)) : ℂ))
        + ∑' j : ℕ, (2 * π * kb (Real.log 3) n m 0 / ((j : ℂ) + 1)
            - 2 * π * ∫ v : ℝ, kb (Real.log 3) n m v * (Real.exp (-((2 * j + 5 / 2) * |v|)) : ℂ))) := by
  set L := Real.log 3 with hLdef
  have hL : 0 < L := log3_pos
  have hcont : Continuous (kb L n m) :=
    Complex.continuous_ofReal.comp (continuous_conv (continuous_cb L n) (continuous_cb L m))
  have hsupp : HasCompactSupport (kb L n m) :=
    (hasCompactSupport_conv L (cb L n) (cb L m)).comp_left Complex.ofReal_zero
  have hk : Integrable (kb L n m) := hcont.integrable_of_hasCompactSupport hsupp
  obtain ⟨C, hC⟩ := paperFT_kb_decay hL n m
  have hF : Integrable (fun r : ℝ => Zeta23.paperFT (kb L n m) r) := by
    refine (integrable_inv_one_add_sq.const_mul C).mono' ?_ (Filter.Eventually.of_forall fun r => ?_)
    · simp_rw [paperFT_kb hL]
      exact ((continuous_En n).mul (continuous_En m)).aestronglyMeasurable
    · simpa [div_eq_mul_inv] using hC r
  have hser := arch_series hk hcont.continuousAt hF hC (adm_kb hL n m).int_arch
  rw [Bent_log3, ← hser, paperFT_kb hL, paperFT_kb hL]

/-- `kb (log 3) n m (±log 2)` in closed form: `(F1 + F2)(log 2)/2` (`conv_cb_closed`, `conv_neg`). -/
lemma kb_log2 (n m : ℕ) :
    kb (Real.log 3) n m (Real.log 2) =
        ((F1 (Real.log 3) n m (Real.log 2) + F2 (Real.log 3) n m (Real.log 2)) / 2 : ℝ) ∧
      kb (Real.log 3) n m (-Real.log 2) =
        ((F1 (Real.log 3) n m (Real.log 2) + F2 (Real.log 3) n m (Real.log 2)) / 2 : ℝ) := by
  have h := conv_cb_closed log3_pos n m log2_nonneg log2_le_log3
  refine ⟨by simp only [kb, h], ?_⟩
  simp only [kb]
  rw [conv_neg (cb_neg _ n) (cb_neg _ m), h]

/-- **`Bent` at `x = 3` in closed form**, as a real number. -/
noncomputable def Bclosed3 (n m : ℕ) : ℝ :=
  poleR (Real.log 3) n m
    - Real.sqrt 2 * Real.log 2 * ((F1 (Real.log 3) n m (Real.log 2) + F2 (Real.log 3) n m (Real.log 2)) / 2)
    + (-Real.eulerMascheroniConstant - Real.log π) * k0 (Real.log 3) n m
    - Ik (Real.log 3) n m (1 / 2)
    + ∑' j : ℕ, (k0 (Real.log 3) n m / ((j : ℝ) + 1) - Ik (Real.log 3) n m (2 * j + 5 / 2))

theorem Bent_log3_closed (n m : ℕ) : Bent (Real.log 3) n m = (Bclosed3 n m : ℂ) := by
  have hL : 0 < Real.log 3 := log3_pos
  rw [Bent_log3_series, pole_eq hL]
  obtain ⟨hp, hm⟩ := kb_log2 n m
  have hk : kb (Real.log 3) n m 0 = (k0 (Real.log 3) n m : ℂ) := by simp [kb, conv_zero_eq hL]
  have h12 := integral_kb_exp hL n m (b := 1 / 2) (by norm_num)
  have hj : ∀ j : ℕ, ∫ v : ℝ, kb (Real.log 3) n m v * (Real.exp (-((2 * j + 5 / 2) * |v|)) : ℂ) =
      (Ik (Real.log 3) n m (2 * j + 5 / 2) : ℂ) := fun j => integral_kb_exp hL n m (by positivity)
  rw [hk, h12, hp, hm]
  simp_rw [hj]
  have e : ∀ j : ℕ, (2 * π * (k0 (Real.log 3) n m : ℂ) / ((j : ℂ) + 1) - 2 * π * (Ik (Real.log 3) n m (2 * j + 5 / 2) : ℂ))
      = (2 * π : ℂ) * ((k0 (Real.log 3) n m / ((j : ℝ) + 1) - Ik (Real.log 3) n m (2 * j + 5 / 2) : ℝ) : ℂ) := by
    intro j; push_cast; ring
  simp_rw [e]
  rw [tsum_mul_left, ← Complex.ofReal_tsum]
  unfold Bclosed3
  have hπ : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  have hs : (Real.sqrt 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (by norm_num)).ne'
  have hs2 : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  push_cast
  field_simp
  linear_combination ((Real.log 2 : ℂ) * ((F1 (Real.log 3) n m (Real.log 2) : ℂ) + (F2 (Real.log 3) n m (Real.log 2) : ℂ))) * hs2

end ConnesCvS.EntryClosedX3
