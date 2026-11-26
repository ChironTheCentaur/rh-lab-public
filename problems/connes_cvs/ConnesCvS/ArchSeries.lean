import ConnesCvS.ArchInv
import Zeta23.GammaFacts.Series

/-!
# Chain step L3c, part 2b: the archimedean integral as a series of time-domain integrals

With `pk b r = 2b/(b² + r²)` (the transform of `e^{−b|u|}`), zeta23's `digamma_series` at `z = 1/4 + ir/2` gives

    gammaBracket r = −γ − log π − pk (1/2) r + Σ_n (1/(n+1) − pk (2n + 5/2) r),

and for a test function with `|paperFT k r| ≤ C/(1 + r²)`:

    ∫ paperFT k · gammaBracket = (−γ − log π) 2π k(0) − 2π ∫ k e^{−|v|/2}
                                 + Σ_n (2π k(0)/(n+1) − 2π ∫ k e^{−(2n+5/2)|v|}).
-/

open Real MeasureTheory Set Complex

namespace ConnesCvS.ArchSeries

open ArchInv SineForm TestFn Transform WeilBilinear WeilEntries

/-- The Poisson kernel `2b/(b² + r²)`. -/
noncomputable def pk (b r : ℝ) : ℝ := 2 * b / (b ^ 2 + r ^ 2)

lemma re_one_div_shift (r j : ℝ) (hj : 0 ≤ j) :
    (1 / ((1 / 4 + I * r / 2 : ℂ) + j)).re = pk (2 * j + 1 / 2) r := by
  rw [one_div, Complex.inv_re, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.div_re,
    Complex.div_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
  unfold pk
  have h1 : (0 : ℝ) < (2 * j + 1 / 2) ^ 2 + r ^ 2 := by positivity
  norm_num
  field_simp
  ring

lemma mem_integerComplement (r : ℝ) : (1 / 4 + I * r / 2 : ℂ) ∈ Complex.integerComplement := by
  rintro ⟨m, hm⟩
  have h := congrArg Complex.re hm
  simp at h
  have h0 : (0 : ℝ) < m := by linarith
  have h1 : (m : ℝ) < 1 := by linarith
  have : (0 : ℤ) < m := by exact_mod_cast h0
  have : (m : ℤ) < 1 := by exact_mod_cast h1
  omega

/-- **The bracket as a Poisson series.** -/
theorem gammaBracket_series (r : ℝ) :
    Zeta23.EF.gammaBracket r = -Real.eulerMascheroniConstant - Real.log π - pk (1 / 2) r +
      ∑' n : ℕ, (1 / ((n : ℝ) + 1) - pk (2 * n + 5 / 2) r) := by
  have hz := mem_integerComplement r
  unfold Zeta23.EF.gammaBracket
  rw [Zeta23.DigammaSeries.digamma_series hz]
  have hs := Zeta23.DigammaSeries.summable_digamma_series hz
  simp only [Complex.add_re, Complex.sub_re, Complex.neg_re, Complex.ofReal_re]
  rw [Complex.re_tsum hs]
  have e0 : (1 / (1 / 4 + I * r / 2 : ℂ)).re = pk (1 / 2) r := by
    have := re_one_div_shift r 0 le_rfl
    simpa using this
  have en : ∀ n : ℕ, (1 / ((n : ℂ) + 1) - 1 / ((1 / 4 + I * r / 2 : ℂ) + n + 1)).re =
      1 / ((n : ℝ) + 1) - pk (2 * n + 5 / 2) r := by
    intro n
    have := re_one_div_shift r ((n : ℝ) + 1) (by positivity)
    rw [Complex.sub_re]
    have e1 : (1 / ((n : ℂ) + 1)).re = 1 / ((n : ℝ) + 1) := by
      rw [show ((n : ℂ) + 1) = (((n : ℝ) + 1 : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_one,
        ← Complex.ofReal_div, Complex.ofReal_re]
    have e2 : (1 / ((1 / 4 + I * r / 2 : ℂ) + n + 1)).re = pk (2 * n + 5 / 2) r := by
      rw [show (1 / 4 + I * r / 2 : ℂ) + n + 1 = (1 / 4 + I * r / 2 : ℂ) + (((n : ℝ) + 1 : ℝ) : ℂ) by push_cast; ring,
        this]
      congr 1; ring
    rw [e1, e2]
  simp_rw [en, e0]
  ring

/-- `∫ (b² + r²)⁻¹ dr = π/b`. -/
lemma integral_inv_sq_add_sq {b : ℝ} (hb : 0 < b) : ∫ r : ℝ, (b ^ 2 + r ^ 2)⁻¹ = π / b := by
  have h := Measure.integral_comp_div (fun x : ℝ => (1 + x ^ 2)⁻¹) b
  rw [integral_univ_inv_one_add_sq] at h
  have e : ∀ r : ℝ, (b ^ 2 + r ^ 2)⁻¹ = b⁻¹ ^ 2 * (1 + (r / b) ^ 2)⁻¹ := by
    intro r; have hb0 := hb.ne'; field_simp
  simp_rw [e]
  rw [integral_const_mul, h, smul_eq_mul, abs_of_pos hb]
  field_simp

lemma integrable_inv_sq_add_sq {b : ℝ} (hb : 0 < b) : Integrable (fun r : ℝ => (b ^ 2 + r ^ 2)⁻¹) := by
  have h := (integrable_inv_one_add_sq.comp_div hb.ne').const_mul (b⁻¹ ^ 2)
  refine h.congr (Filter.Eventually.of_forall fun r => ?_)
  have hb0 := hb.ne'; simp only; field_simp

/-- The size of one series term. -/
lemma abs_term_le (n : ℕ) (r : ℝ) :
    |1 / ((n : ℝ) + 1) - pk (2 * n + 5 / 2) r| ≤
      1 / ((n : ℝ) + 1) * ((2 * (2 * (n : ℝ) + 5 / 2))⁻¹ + r ^ 2 / ((2 * (n : ℝ) + 5 / 2) ^ 2 + r ^ 2)) := by
  set b : ℝ := 2 * (n : ℝ) + 5 / 2 with hbdef
  have hb : 0 < b := by positivity
  have hq : 0 < b ^ 2 + r ^ 2 := by positivity
  have e : 1 / ((n : ℝ) + 1) - pk b r = 1 / ((n : ℝ) + 1) * ((b / 2 + r ^ 2) / (b ^ 2 + r ^ 2)) := by
    unfold pk
    have hn : (n : ℝ) + 1 ≠ 0 := by positivity
    field_simp; rw [hbdef]; ring
  rw [e, abs_of_nonneg (by positivity)]
  gcongr
  rw [add_div]
  gcongr
  rw [div_le_iff₀ hq]
  have : (2 * b)⁻¹ * (b ^ 2 + r ^ 2) = b / 2 + r ^ 2 / (2 * b) := by field_simp
  rw [this]
  have : 0 ≤ r ^ 2 / (2 * b) := by positivity
  linarith

lemma continuous_pk {b : ℝ} (hb : 0 < b) : Continuous (pk b) := by
  unfold pk; exact continuous_const.div (by fun_prop) fun r => by positivity

lemma pk_nonneg {b : ℝ} (hb : 0 < b) (r : ℝ) : 0 ≤ pk b r := by unfold pk; positivity

lemma pk_le {b : ℝ} (hb : 0 < b) (r : ℝ) : pk b r ≤ 2 / b := by
  unfold pk; rw [div_le_div_iff₀ (by positivity) hb]; nlinarith [sq_nonneg r]

/-- Integrability of `paperFT k` times a bounded continuous real function. -/
lemma integrable_mul_real {k : ℝ → ℂ} (hF : Integrable (fun r : ℝ => Zeta23.paperFT k r)) {g : ℝ → ℝ}
    (hg : Continuous g) {M : ℝ} (hM : ∀ r, |g r| ≤ M) :
    Integrable (fun r : ℝ => Zeta23.paperFT k r * (g r : ℂ)) :=
  hF.mul_bdd (c := M) (Complex.continuous_ofReal.comp hg).aestronglyMeasurable
    (Filter.Eventually.of_forall fun r => by rw [Complex.norm_real, Real.norm_eq_abs]; exact hM r)

/-- **The archimedean integral as a series of time-domain integrals.** -/
theorem arch_series {k : ℝ → ℂ} (hk : Integrable k) (hc : ContinuousAt k 0)
    (hF : Integrable (fun r : ℝ => Zeta23.paperFT k r)) {C : ℝ}
    (hC : ∀ r : ℝ, ‖Zeta23.paperFT k r‖ ≤ C / (1 + r ^ 2))
    (hint : Integrable (fun r : ℝ => Zeta23.paperFT k r * (Zeta23.EF.gammaBracket r : ℂ))) :
    ∫ r : ℝ, Zeta23.paperFT k r * (Zeta23.EF.gammaBracket r : ℂ) =
      ((-Real.eulerMascheroniConstant - Real.log π : ℝ) : ℂ) * (2 * π * k 0)
        - 2 * π * (∫ v : ℝ, k v * (Real.exp (-(1 / 2 * |v|)) : ℂ))
        + ∑' n : ℕ, (2 * π * k 0 / ((n : ℂ) + 1)
            - 2 * π * ∫ v : ℝ, k v * (Real.exp (-((2 * n + 5 / 2) * |v|)) : ℂ)) := by
  set H : ℝ → ℂ := fun r => Zeta23.paperFT k r with hH
  set A : ℝ := -Real.eulerMascheroniConstant - Real.log π
  have hC0 : 0 ≤ C := by
    have := hC 0; simp at this; exact le_trans (norm_nonneg _) (by simpa using hC 0)
  set t : ℕ → ℝ → ℝ := fun n r => 1 / ((n : ℝ) + 1) - pk (2 * n + 5 / 2) r with ht
  set F : ℕ → ℝ → ℂ := fun n r => H r * (t n r : ℂ) with hFdef
  have hb : ∀ n : ℕ, (0 : ℝ) < 2 * n + 5 / 2 := fun n => by positivity
  -- pointwise expansion
  have hpt : ∀ r : ℝ, H r * (Zeta23.EF.gammaBracket r : ℂ) = H r * ((A - pk (1 / 2) r : ℝ) : ℂ) + ∑' n, F n r := by
    intro r
    rw [gammaBracket_series, Complex.ofReal_add, Complex.ofReal_tsum, mul_add, ← tsum_mul_left]
  -- each term integrable, with integrable-norm bound
  have hFi : ∀ n, Integrable (F n) := by
    intro n
    refine integrable_mul_real hF (g := t n) ?_ (M := 1 + 2 / (2 * n + 5 / 2)) ?_
    · exact continuous_const.sub (continuous_pk (hb n))
    · intro r
      have h1 : 0 < 1 / ((n : ℝ) + 1) := by positivity
      have h2 : 1 / ((n : ℝ) + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
      have := pk_nonneg (hb n) r
      have := pk_le (hb n) r
      rw [abs_le]; constructor <;> simp only [ht] <;> linarith
  set G : ℕ → ℝ → ℝ := fun n r => C / ((n : ℝ) + 1) *
    ((2 * (2 * (n : ℝ) + 5 / 2))⁻¹ * (1 + r ^ 2)⁻¹ + ((2 * (n : ℝ) + 5 / 2) ^ 2 + r ^ 2)⁻¹) with hG
  have hGi : ∀ n, Integrable (G n) := fun n =>
    ((integrable_inv_one_add_sq.const_mul _).add (integrable_inv_sq_add_sq (hb n))).const_mul _
  have hGint : ∀ n, ∫ r, G n r = C / ((n : ℝ) + 1) * (3 * π / (2 * (2 * (n : ℝ) + 5 / 2))) := by
    intro n
    simp only [hG]
    rw [integral_const_mul, integral_add ((integrable_inv_one_add_sq.const_mul _)) (integrable_inv_sq_add_sq (hb n)),
      integral_const_mul, integral_univ_inv_one_add_sq, integral_inv_sq_add_sq (hb n)]
    have := (hb n).ne'; field_simp; ring
  have hFG : ∀ n r, ‖F n r‖ ≤ G n r := by
    intro n r
    simp only [hFdef, hG, ht]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hb' := hb n
    have hq : 0 < (2 * (n : ℝ) + 5 / 2) ^ 2 + r ^ 2 := by positivity
    have hr : 0 < 1 + r ^ 2 := by positivity
    calc ‖H r‖ * |1 / ((n : ℝ) + 1) - pk (2 * n + 5 / 2) r|
        ≤ C / (1 + r ^ 2) * (1 / ((n : ℝ) + 1) *
            ((2 * (2 * (n : ℝ) + 5 / 2))⁻¹ + r ^ 2 / ((2 * (n : ℝ) + 5 / 2) ^ 2 + r ^ 2))) :=
          mul_le_mul (hC r) (abs_term_le n r) (abs_nonneg _) (by positivity)
      _ ≤ _ := by
          have hx : r ^ 2 / ((2 * (n : ℝ) + 5 / 2) ^ 2 + r ^ 2) / (1 + r ^ 2) ≤
              ((2 * (n : ℝ) + 5 / 2) ^ 2 + r ^ 2)⁻¹ := by
            rw [div_div, div_le_iff₀ (by positivity), inv_mul_eq_div, le_div_iff₀ hq]
            nlinarith [sq_nonneg r]
          have e : C / (1 + r ^ 2) * (1 / ((n : ℝ) + 1) *
              ((2 * (2 * (n : ℝ) + 5 / 2))⁻¹ + r ^ 2 / ((2 * (n : ℝ) + 5 / 2) ^ 2 + r ^ 2))) =
              C / ((n : ℝ) + 1) * ((2 * (2 * (n : ℝ) + 5 / 2))⁻¹ * (1 + r ^ 2)⁻¹ +
                r ^ 2 / ((2 * (n : ℝ) + 5 / 2) ^ 2 + r ^ 2) / (1 + r ^ 2)) := by
            field_simp
          rw [e]
          have : 0 ≤ C / ((n : ℝ) + 1) := by positivity
          gcongr
  have hsum : Summable (fun n => ∫ r, ‖F n r‖) := by
    have hs2 : Summable (fun n : ℕ => (3 * π * C / 4) * (1 / ((n : ℝ) + 1) ^ 2)) := by
      refine Summable.mul_left _ ?_
      have := (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)
      exact this.congr fun n => by push_cast; ring
    refine Summable.of_nonneg_of_le (fun n => integral_nonneg fun r => norm_nonneg _) (fun n => ?_) hs2
    calc ∫ r, ‖F n r‖ ≤ ∫ r, G n r := integral_mono (hFi n).norm (hGi n) (hFG n)
      _ = C / ((n : ℝ) + 1) * (3 * π / (2 * (2 * (n : ℝ) + 5 / 2))) := hGint n
      _ ≤ (3 * π * C / 4) * (1 / ((n : ℝ) + 1) ^ 2) := by
          have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
          rw [div_mul_div_comm, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
          have : 0 ≤ C * (3 * π) := by positivity
          nlinarith [this, sq_nonneg ((n : ℝ) + 1)]
  -- the constant-plus-first-term part
  have h1i : Integrable (fun r => H r * ((A - pk (1 / 2) r : ℝ) : ℂ)) :=
    integrable_mul_real hF (continuous_const.sub (continuous_pk (by norm_num)))
      (M := |A| + 4) (fun r => by
        have := pk_nonneg (show (0 : ℝ) < 1 / 2 by norm_num) r
        have := pk_le (show (0 : ℝ) < 1 / 2 by norm_num) r
        rw [abs_le]; constructor <;> nlinarith [abs_nonneg A, le_abs_self A, neg_abs_le A])
  have h2i : Integrable (fun r => ∑' n, F n r) := by
    refine (hint.sub h1i).congr (Filter.Eventually.of_forall fun r => ?_)
    simp only [Pi.sub_apply]; rw [hpt]; ring
  have hmain : ∫ r : ℝ, H r * (Zeta23.EF.gammaBracket r : ℂ) =
      (∫ r, H r * ((A - pk (1 / 2) r : ℝ) : ℂ)) + ∑' n, ∫ r, F n r := by
    simp_rw [hpt]
    rw [integral_add h1i h2i, integral_tsum_of_summable_integral_norm hFi hsum]
  have hpoisson : ∀ b : ℝ, 0 < b → ∫ r, H r * (pk b r : ℂ) = 2 * π * ∫ v : ℝ, k v * (Real.exp (-(b * |v|)) : ℂ) :=
    fun b hb => integral_paperFT_mul_poisson hk hb
  have hconst : ∀ c : ℝ, ∫ r, H r * (c : ℂ) = c * (2 * π * k 0) := by
    intro c; rw [integral_mul_const, integral_paperFT hk hF hc]; ring
  have hpkI : ∀ b : ℝ, 0 < b → Integrable (fun r => H r * (pk b r : ℂ)) := fun b hb =>
    integrable_mul_real hF (continuous_pk hb) (M := 2 / b) (fun r => by
      rw [abs_of_nonneg (pk_nonneg hb r)]; exact pk_le hb r)
  have hcI : ∀ c : ℝ, Integrable (fun r => H r * (c : ℂ)) := fun c => hF.mul_const _
  have hFn : ∀ n : ℕ, ∫ r, F n r = 2 * π * k 0 / ((n : ℂ) + 1)
      - 2 * π * ∫ v : ℝ, k v * (Real.exp (-((2 * n + 5 / 2) * |v|)) : ℂ) := by
    intro n
    have e : F n = fun r => H r * ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) - H r * (pk (2 * n + 5 / 2) r : ℂ) := by
      funext r; simp only [hFdef, ht]; push_cast; ring
    rw [e, integral_sub (hcI _) (hpkI _ (hb n)), hconst, hpoisson _ (hb n)]
    push_cast; ring
  have h1 : ∫ r, H r * ((A - pk (1 / 2) r : ℝ) : ℂ) =
      (A : ℂ) * (2 * π * k 0) - 2 * π * ∫ v : ℝ, k v * (Real.exp (-(1 / 2 * |v|)) : ℂ) := by
    have e : (fun r => H r * ((A - pk (1 / 2) r : ℝ) : ℂ)) = fun r => H r * (A : ℂ) - H r * (pk (1 / 2) r : ℂ) := by
      funext r; push_cast; ring
    rw [e, integral_sub (hcI _) (hpkI _ (by norm_num)), hconst, hpoisson _ (by norm_num)]
  rw [hmain, h1, tsum_congr hFn]

/-- `|E_n(r) E_m(r)| ≤ C/(1 + r²)`. -/
lemma paperFT_kb_decay {L : ℝ} (hL : 0 < L) (n m : ℕ) :
    ∃ C, ∀ r : ℝ, ‖Zeta23.paperFT (kb L n m) r‖ ≤ C / (1 + r ^ 2) := by
  obtain ⟨C1, hC1, h1⟩ := norm_En_decay hL n
  obtain ⟨C2, hC2, h2⟩ := norm_En_decay hL m
  refine ⟨2 * (C1 * C2), fun r => ?_⟩
  rw [paperFT_kb hL]
  have hp : 0 < 1 + |r| := by positivity
  calc ‖En L n r * En L m r‖ = ‖En L n r‖ * ‖En L m r‖ := norm_mul _ _
    _ ≤ (C1 / (1 + |r|)) * (C2 / (1 + |r|)) := mul_le_mul (h1 r) (h2 r) (norm_nonneg _) (by positivity)
    _ = C1 * C2 / (1 + |r|) ^ 2 := by field_simp
    _ ≤ 2 * (C1 * C2) / (1 + r ^ 2) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [mul_nonneg hC1 hC2, sq_abs r, abs_nonneg r]

/-- **`Bent` at `x = 2` as poles plus the time-domain series.** -/
theorem Bent_log2_series (n m : ℕ) :
    Bent (Real.log 2) n m =
      En (Real.log 2) n (I / 2) * En (Real.log 2) m (I / 2) + En (Real.log 2) n (-I / 2) * En (Real.log 2) m (-I / 2)
      + (1 / (2 * π) : ℂ) * (((-Real.eulerMascheroniConstant - Real.log π : ℝ) : ℂ) * (2 * π * kb (Real.log 2) n m 0)
        - 2 * π * (∫ v : ℝ, kb (Real.log 2) n m v * (Real.exp (-(1 / 2 * |v|)) : ℂ))
        + ∑' j : ℕ, (2 * π * kb (Real.log 2) n m 0 / ((j : ℂ) + 1)
            - 2 * π * ∫ v : ℝ, kb (Real.log 2) n m v * (Real.exp (-((2 * j + 5 / 2) * |v|)) : ℂ))) := by
  set L := Real.log 2 with hLdef
  have hL : 0 < L := Real.log_pos (by norm_num)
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
  rw [Bent_log2, ← hser, paperFT_kb hL, paperFT_kb hL]

end ConnesCvS.ArchSeries
