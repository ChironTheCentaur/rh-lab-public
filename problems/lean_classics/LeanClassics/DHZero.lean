import LeanClassics.DHEvalPoints

/-!
# Analytic tools for the zero certificate of `dh`

* `norm_ge_on_sphere_of_deriv2`: NewmanCert's lower bound on a circle with the bound on `f''` given directly:
  `‖f (c + r) − f c‖ − 2 K r² − ‖f c‖ ≤ ‖f z‖` on `|z − c| = r` when `‖f''‖ ≤ K` on `closedBall c r`.
* `exists_zero_of_norm_lt_on_sphere`: minimum modulus (max modulus of `1/f`).
* `norm_deriv2_le_of_sup`: two Cauchy steps, `‖f''‖ ≤ 8M/R²` on `closedBall c r`, `r ≤ R/4`.
* `dh = finPart M + tailPart M` on `lemDomain`, `deriv (deriv (finPart M)) = fin2 M`, and rational bounds
  `norm_fin2_le` (term by term) and `norm_tailPart_le` (sup of the Euler–Maclaurin tail on a disc).
-/

open Complex Metric Set Filter Topology
open LeanCert.Core LeanCert.Core.IntervalRat
open LeanClassics.DavenportHeilbronn.EM

namespace LeanClassics.DavenportHeilbronn.Eval

/-! ## Circle lower bound and minimum modulus -/

/-- **Lower bound on a circle from two values and a bound on `f''`** (the argument of
`DbnConverse.Newman.norm_ge_on_sphere`, with the `f''` bound taken directly). -/
theorem norm_ge_on_sphere_of_deriv2 {f : ℂ → ℂ} {U : Set ℂ} {c : ℂ} {r K : ℝ} (hU : IsOpen U)
    (hd : DifferentiableOn ℂ f U) (hr : 0 < r) (hcr : closedBall c r ⊆ U)
    (h2 : ∀ ξ ∈ closedBall c r, ‖deriv (deriv f) ξ‖ ≤ K) :
    ∀ z ∈ sphere c r, ‖f (c + r) - f c‖ - 2 * K * r ^ 2 - ‖f c‖ ≤ ‖f z‖ := by
  have hdd : DifferentiableOn ℂ (deriv f) U := hd.deriv hU
  have hlip : ∀ ζ ∈ closedBall c r, ‖deriv f ζ - deriv f c‖ ≤ K * r := by
    intro ζ hζ
    have := (convex_closedBall c r).norm_image_sub_le_of_norm_deriv_le
      (fun x hx => hdd.differentiableAt (hU.mem_nhds (hcr hx))) h2
      (mem_closedBall_self hr.le) hζ
    rw [mem_closedBall, dist_eq_norm] at hζ
    have hB0 : 0 ≤ K := le_trans (norm_nonneg _) (h2 c (mem_closedBall_self hr.le))
    calc ‖deriv f ζ - deriv f c‖ ≤ K * ‖ζ - c‖ := this
      _ ≤ K * r := mul_le_mul_of_nonneg_left hζ hB0
  have htay : ∀ z ∈ closedBall c r, ‖f z - f c - deriv f c * (z - c)‖ ≤ K * r * r := by
    intro z hz
    set g : ℂ → ℂ := fun ζ => f ζ - deriv f c * ζ
    have hg : ∀ ζ ∈ closedBall c r, HasDerivAt g (deriv f ζ - deriv f c) ζ := fun ζ hζ => by
      have h1 := (hd.differentiableAt (hU.mem_nhds (hcr hζ))).hasDerivAt
      have h2 : HasDerivAt (fun y : ℂ => deriv f c * y) (deriv f c) ζ := by
        simpa using (hasDerivAt_id ζ).const_mul (deriv f c)
      exact h1.sub h2
    have := (convex_closedBall c r).norm_image_sub_le_of_norm_deriv_le
      (fun x hx => (hg x hx).differentiableAt)
      (fun x hx => by rw [(hg x hx).deriv]; exact hlip x hx)
      (mem_closedBall_self hr.le) hz
    rw [mem_closedBall, dist_eq_norm] at hz
    have hBr : 0 ≤ K * r := le_trans (norm_nonneg _) (hlip c (mem_closedBall_self hr.le))
    calc ‖f z - f c - deriv f c * (z - c)‖ = ‖g z - g c‖ := by simp only [g]; ring_nf
      _ ≤ K * r * ‖z - c‖ := this
      _ ≤ K * r * r := mul_le_mul_of_nonneg_left hz hBr
  intro z hz
  have hzr : ‖z - c‖ = r := by rw [mem_sphere, dist_eq_norm] at hz; exact hz
  have hcr' : c + (r : ℂ) ∈ closedBall c r := by
    rw [mem_closedBall, dist_eq_norm]; simp [abs_of_pos hr]
  have t1 := htay (c + r) hcr'
  have t2 := htay z (sphere_subset_closedBall hz)
  rw [add_sub_cancel_left] at t1
  have hn1 : ‖f (c + r) - f c‖ ≤ ‖deriv f c‖ * r + K * r * r := by
    have := norm_sub_norm_le (f (c + r) - f c) (deriv f c * r)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr] at this
    linarith
  have hn2 : ‖deriv f c‖ * r - ‖f c‖ - K * r * r ≤ ‖f z‖ := by
    have e : deriv f c * (z - c) = f z - (f z - f c - deriv f c * (z - c)) - f c := by ring
    have := norm_mul (deriv f c) (z - c)
    rw [hzr] at this
    have h3 : ‖deriv f c * (z - c)‖ ≤ ‖f z‖ + K * r * r + ‖f c‖ := by
      rw [e]
      calc ‖f z - (f z - f c - deriv f c * (z - c)) - f c‖
          ≤ ‖f z - (f z - f c - deriv f c * (z - c))‖ + ‖f c‖ := norm_sub_le _ _
        _ ≤ ‖f z‖ + ‖f z - f c - deriv f c * (z - c)‖ + ‖f c‖ := by
            gcongr; exact norm_sub_le _ _
        _ ≤ ‖f z‖ + K * r * r + ‖f c‖ := by linarith
    linarith
  nlinarith

/-- **Minimum modulus:** if `‖f c‖ < ‖f z‖` on the whole circle `|z − c| = r`, then `f` vanishes in the open disc. -/
theorem exists_zero_of_norm_lt_on_sphere {f : ℂ → ℂ} {U : Set ℂ} {c : ℂ} {r : ℝ}
    (hd : DifferentiableOn ℂ f U) (hr : 0 < r) (hcr : closedBall c r ⊆ U)
    (h : ∀ z ∈ sphere c r, ‖f c‖ < ‖f z‖) : ∃ z ∈ ball c r, f z = 0 := by
  by_contra hne
  push_neg at hne
  have hne' : ∀ z ∈ closedBall c r, f z ≠ 0 := by
    intro z hz
    rcases (mem_closedBall.1 hz).lt_or_eq with h1 | h1
    · exact hne z (mem_ball.2 h1)
    · intro h0
      have := h z (mem_sphere.2 h1)
      rw [h0, norm_zero] at this
      exact absurd this (not_lt.2 (norm_nonneg _))
  obtain ⟨z0, hz0, hmin⟩ := (isCompact_sphere c r).exists_isMinOn (NormedSpace.sphere_nonempty.2 hr.le)
    ((hd.continuousOn.mono (sphere_subset_closedBall.trans hcr)).norm)
  have hc0 : f c ≠ 0 := hne' c (mem_closedBall_self hr.le)
  have hz0' : f z0 ≠ 0 := hne' z0 (sphere_subset_closedBall hz0)
  have hlt := h z0 hz0
  have hg : DiffContOnCl ℂ (fun z => (f z)⁻¹) (ball c r) := by
    apply DifferentiableOn.diffContOnCl
    rw [closure_ball c hr.ne']
    exact (hd.mono hcr).inv hne'
  have hbound := Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hg
    (C := ‖f z0‖⁻¹) (fun z hz => by
      rw [frontier_ball c hr.ne'] at hz
      rw [norm_inv]
      exact inv_anti₀ (norm_pos_iff.2 hz0') (hmin hz))
    (subset_closure (mem_ball_self hr))
  rw [norm_inv] at hbound
  have := (inv_le_inv₀ (norm_pos_iff.2 hc0) (norm_pos_iff.2 hz0')).1 hbound
  linarith

/-- **Two Cauchy steps** (from `DbnConverse.Newman.norm_ge_on_sphere`): `‖f''‖ ≤ 8M/R²` on `closedBall c r`. -/
theorem norm_deriv2_le_of_sup {f : ℂ → ℂ} {U : Set ℂ} {c : ℂ} {R r M : ℝ} (hU : IsOpen U)
    (hd : DifferentiableOn ℂ f U) (hR : 0 < R) (hr : 0 < r) (hrR : r ≤ R / 4)
    (hsub : closedBall c R ⊆ U) (hM : ∀ z ∈ closedBall c R, ‖f z‖ ≤ M) :
    ∀ ξ ∈ closedBall c r, ‖deriv (deriv f) ξ‖ ≤ 8 * M / R ^ 2 := by
  have hdd : DifferentiableOn ℂ (deriv f) U := hd.deriv hU
  have h1 : ∀ η ∈ closedBall c (R / 2), ‖deriv f η‖ ≤ M / (R / 2) := by
    intro η hη
    have hsub' : closedBall η (R / 2) ⊆ closedBall c R := by
      intro z hz; rw [mem_closedBall] at hz hη ⊢
      linarith [dist_triangle z η c]
    apply Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by positivity)
    · apply DifferentiableOn.diffContOnCl
      rw [closure_ball η (by positivity : R / 2 ≠ 0)]
      exact hd.mono (hsub'.trans hsub)
    · exact fun z hz => hM z (hsub' (sphere_subset_closedBall hz))
  intro ξ hξ
  have hsub' : closedBall ξ (R / 4) ⊆ closedBall c (R / 2) := by
    intro z hz; rw [mem_closedBall] at hz hξ ⊢
    linarith [dist_triangle z ξ c]
  have hB : 8 * M / R ^ 2 = M / (R / 2) / (R / 4) := by field_simp; ring
  rw [hB]
  apply Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by positivity)
  · apply DifferentiableOn.diffContOnCl
    rw [closure_ball ξ (by positivity : R / 4 ≠ 0)]
    exact hdd.mono (hsub'.trans ((closedBall_subset_closedBall (by linarith)).trans hsub))
  · exact fun z hz => h1 z (hsub' (sphere_subset_closedBall hz))

/-! ## `dh = finPart + tailPart` -/

/-- `∑_{n < 5M} κ(n) n^(−s)`. -/
noncomputable def finPart (M : ℕ) (s : ℂ) : ℂ := ∑ n ∈ Finset.range (5 * M), kappa n * (n : ℂ) ^ (-s)

/-- `∑_{j=1}^{4} κ(j) shTail(s, j, M)`. -/
noncomputable def tailPart (M : ℕ) (s : ℂ) : ℂ :=
  kappa 1 * shTail s ((1 : ℕ) : ℝ) M + kappa 2 * shTail s ((2 : ℕ) : ℝ) M
    + kappa 3 * shTail s ((3 : ℕ) : ℝ) M + kappa 4 * shTail s ((4 : ℕ) : ℝ) M

lemma dh_eq_fin_add_tail {M : ℕ} (hM : 1 ≤ M) {s : ℂ} (hs : s ∈ lemDomain) :
    dh s = finPart M s + tailPart M s := by
  have hsum : ∀ f : ZMod 5 → ℂ, ∑ j, f j = f 0 + f 1 + f 2 + f 3 + f 4 := fun f => Fin.sum_univ_five f
  rw [dh_eq_LEM hM hs.1 hs.2, LEM, LEM, lemFinite, lemFinite, hsum, hsum, finPart, tailPart]
  have hk : ∑ n ∈ Finset.range (5 * M), kappa n * (n : ℂ) ^ (-s)
      = c * ∑ n ∈ Finset.range (5 * M), chi n * (n : ℂ) ^ (-s)
        + (starRingEnd ℂ) c * ∑ n ∈ Finset.range (5 * M), chi⁻¹ n * (n : ℂ) ^ (-s) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro n _; simp only [kappa]; ring
  rw [hk]
  have z0 : chi (0 : ZMod 5) = 0 := rfl
  have z0' : chi⁻¹ (0 : ZMod 5) = 0 := by rw [MulChar.inv_apply_eq_inv', z0, inv_zero]
  have v1 : (1 : ZMod 5).val = 1 := rfl
  have v2 : (2 : ZMod 5).val = 2 := rfl
  have v3 : (3 : ZMod 5).val = 3 := rfl
  have v4 : (4 : ZMod 5).val = 4 := rfl
  rw [z0, z0', v1, v2, v3, v4]
  simp only [kappa, Nat.cast_one, Nat.cast_ofNat]
  ring

lemma hasDerivAt_kterm (a : ℂ) (n : ℕ) (ha : n = 0 → a = 0) (s : ℂ) :
    HasDerivAt (fun s : ℂ => a * (n : ℂ) ^ (-s)) (a * (-Complex.log n) * (n : ℂ) ^ (-s)) s := by
  rcases eq_or_ne n 0 with rfl | hn
  · rw [ha rfl]; simpa using hasDerivAt_const s (0 : ℂ)
  · have h := ((hasDerivAt_id s).neg.const_cpow (c := (n : ℂ)) (Or.inl (Nat.cast_ne_zero.2 hn))).const_mul a
    convert h using 1
    · funext y; simp
    · simp only [Pi.neg_apply, id_eq]; ring

/-- `∑ κ(n) (−log n) n^(−s)`. -/
noncomputable def fin1 (M : ℕ) (s : ℂ) : ℂ :=
  ∑ n ∈ Finset.range (5 * M), kappa n * (-Complex.log n) * (n : ℂ) ^ (-s)

/-- `∑ κ(n) (log n)² n^(−s)`. -/
noncomputable def fin2 (M : ℕ) (s : ℂ) : ℂ :=
  ∑ n ∈ Finset.range (5 * M), kappa n * (-Complex.log n) * (-Complex.log n) * (n : ℂ) ^ (-s)

lemma kappa_zero : kappa 0 = 0 := kappa_of_mod_eq_zero (by norm_num)

lemma hasDerivAt_finPart (M : ℕ) (s : ℂ) : HasDerivAt (finPart M) (fin1 M s) s := by
  have := HasDerivAt.sum (u := Finset.range (5 * M)) (A := fun n (s : ℂ) => kappa n * (n : ℂ) ^ (-s))
    (fun n _ => hasDerivAt_kterm (kappa n) n (fun h => by rw [h, kappa_zero]) s)
  convert this using 1
  · funext s; simp [finPart]
  · simp [fin1]

lemma hasDerivAt_fin1 (M : ℕ) (s : ℂ) : HasDerivAt (fin1 M) (fin2 M s) s := by
  have := HasDerivAt.sum (u := Finset.range (5 * M))
    (A := fun n (s : ℂ) => kappa n * (-Complex.log n) * (n : ℂ) ^ (-s))
    (fun n _ => hasDerivAt_kterm (kappa n * (-Complex.log n)) n (fun h => by rw [h, kappa_zero, zero_mul]) s)
  convert this using 1
  · funext s; simp [fin1]
  · simp [fin2]

/-! ## Rational bounds -/

/-- Upper bound for `|κ(n)| (log n)² n^(−σ)`, `σ ≥ σlo`. -/
def ubK (σlo : ℚ) (n : ℕ) : ℚ :=
  if n = 0 then 0 else normUp (kBox chiTab n) * ((logN n).hi * (logN n).hi) * (expL (logN n) (-σlo)).hi

lemma norm_kterm2_le {σlo : ℚ} {s : ℂ} (hσ : (σlo : ℝ) ≤ s.re) (n : ℕ) :
    ‖kappa n * (-Complex.log n) * (-Complex.log n) * (n : ℂ) ^ (-s)‖ ≤ (ubK σlo n : ℝ) := by
  unfold ubK
  split_ifs with hn
  · subst hn; simp [kappa_zero]
  · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.2 hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
    have hL := mem_logN hn1
    have hlog0 : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn1)
    have hloghi : Real.log n ≤ ((logN n).hi : ℝ) := ((mem_def _ _).1 hL).2
    have hk := norm_le_normUp (mem_kBox n)
    have hpow : (n : ℝ) ^ (-s.re) ≤ ((expL (logN n) (-σlo)).hi : ℝ) := by
      have h1 : (n : ℝ) ^ (-s.re) ≤ (n : ℝ) ^ (-(σlo : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn1) (by linarith)
      have h2 := rpow_le_expL_hi hn0 hL (-σlo)
      push_cast at h2
      exact h1.trans h2
    have hlogC : Complex.log (n : ℂ) = ((Real.log n : ℝ) : ℂ) := by
      rw [← Complex.ofReal_natCast, Complex.ofReal_log hn0.le]
    rw [norm_mul, norm_mul, norm_mul, norm_neg, hlogC, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hlog0, Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn), Complex.neg_re]
    push_cast
    have hk0 : 0 ≤ ‖kappa n‖ := norm_nonneg _
    have hp0 : 0 ≤ (n : ℝ) ^ (-s.re) := Real.rpow_nonneg hn0.le _
    have hku0 : (0 : ℝ) ≤ (normUp (kBox chiTab n) : ℝ) := hk0.trans hk
    have hhi0 : (0 : ℝ) ≤ ((logN n).hi : ℝ) := hlog0.trans hloghi
    calc ‖kappa n‖ * Real.log n * Real.log n * (n : ℝ) ^ (-s.re)
        ≤ (normUp (kBox chiTab n) : ℝ) * ((logN n).hi : ℝ) * ((logN n).hi : ℝ)
            * ((expL (logN n) (-σlo)).hi : ℝ) := by gcongr
      _ = _ := by ring

lemma norm_fin2_le {σlo : ℚ} {s : ℂ} (hσ : (σlo : ℝ) ≤ s.re) (M : ℕ) :
    ‖fin2 M s‖ ≤ ∑ n ∈ Finset.range (5 * M), (ubK σlo n : ℝ) :=
  (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => norm_kterm2_le hσ n)

/-- Upper bound for `‖shTail s j M‖` on `Re s ≥ σT`, `|Im s| ≥ dT > 0`, `‖s‖ ≤ S`, from `L ∋ log(5M + j)`. -/
def tailSupJ (σT dT S : ℚ) (L : IntervalRat) : ℚ :=
  (expL L (1 - σT)).hi / (5 * dT) + (expL L (-σT)).hi / 2 + 5 * S * (expL L (-σT - 1)).hi / 12
    + 125 * (S * (S + 1) * (S + 2)) * (expL L (-σT - 3)).hi / 720
    + 1 / 120 * (7 / 96 * (3125 * (S * (S + 1) * (S + 2) * (S + 3) * (S + 4)))
      * ((expL L (-(σT + 4))).hi / (5 * (σT + 4))))

lemma norm_shTail_le {σT dT S : ℚ} {s : ℂ} (hre : (σT : ℝ) ≤ s.re) (hσT : -4 < σT) (hdT : 0 < dT)
    (him : (dT : ℝ) ≤ |s.im|) (hS : ‖s‖ ≤ S) {M j : ℕ} (hM : 1 ≤ M) :
    ‖shTail s (j : ℝ) M‖ ≤ (tailSupJ σT dT S (logN (5 * M + j)) : ℝ) := by
  have hb1 : (1 : ℝ) ≤ ((5 * M + j : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ 5 * M + j by omega)
  have hb : (0 : ℝ) < ((5 * M + j : ℕ) : ℝ) := by linarith
  have hL := mem_logN (n := 5 * M + j) (by omega)
  have hbase : (5 * (M : ℝ) + (j : ℝ)) = ((5 * M + j : ℕ) : ℝ) := by push_cast; ring
  have hpos : 0 < 5 * (M : ℝ) + (j : ℝ) := by rw [hbase]; exact hb
  have hE : ∀ (u : ℚ) (x : ℝ), x ≤ (u : ℝ) → (5 * (M : ℝ) + (j : ℝ)) ^ x ≤ ((expL (logN (5 * M + j)) u).hi : ℝ) := by
    intro u x hx
    rw [hbase]
    exact (Real.rpow_le_rpow_of_exponent_le hb1 hx).trans (rpow_le_expL_hi hb hL u)
  have hS0 : 0 ≤ (S : ℝ) := (norm_nonneg _).trans hS
  have hsk : ∀ k : ℕ, ‖s + k‖ ≤ (S : ℝ) + k := fun k => (norm_add_le _ _).trans (by simp; linarith)
  have hdt : (dT : ℝ) ≤ ‖s - 1‖ := him.trans (by
    have := Complex.abs_im_le_norm (s - 1); simpa using this)
  have hre4 : -4 < s.re := by have : (-4 : ℝ) < σT := by exact_mod_cast hσT
                              linarith
  -- the five pieces
  have p1 : ‖((5 * M + j : ℝ) : ℂ) ^ (1 - s) / (5 * (s - 1))‖
      ≤ ((expL (logN (5 * M + j)) (1 - σT)).hi : ℝ) / (5 * dT) := by
    rw [norm_div, Complex.norm_cpow_eq_rpow_re_of_pos hpos, norm_mul, show ‖(5 : ℂ)‖ = 5 by norm_num]
    have h1 := hE (1 - σT) (1 - s).re (by simp; push_cast; linarith)
    have hd5 : (0 : ℝ) < 5 * dT := by have : (0 : ℝ) < dT := by exact_mod_cast hdT
                                      linarith
    calc (5 * (M : ℝ) + j) ^ (1 - s).re / (5 * ‖s - 1‖)
        ≤ ((expL (logN (5 * M + j)) (1 - σT)).hi : ℝ) / (5 * ‖s - 1‖) := by
          gcongr
      _ ≤ ((expL (logN (5 * M + j)) (1 - σT)).hi : ℝ) / (5 * dT) := by
          apply div_le_div_of_nonneg_left _ hd5 (by linarith)
          exact le_trans (Real.rpow_nonneg hpos.le _) h1
  have p2 : ‖shF s (j : ℝ) 0 M / 2‖ ≤ ((expL (logN (5 * M + j)) (-σT)).hi : ℝ) / 2 := by
    rw [norm_div, norm_shF 0 hpos, show ‖(2 : ℂ)‖ = 2 by norm_num]
    simp only [shCoeff, norm_one, one_mul, Nat.cast_zero, sub_zero]
    gcongr
    exact hE (-σT) (-s.re) (by push_cast; linarith)
  have p3 : ‖shF s (j : ℝ) 1 M / 12‖ ≤ 5 * S * ((expL (logN (5 * M + j)) (-σT - 1)).hi : ℝ) / 12 := by
    rw [norm_div, norm_shF 1 hpos, shCoeff_one, show ‖(12 : ℂ)‖ = 12 by norm_num, norm_mul,
      show ‖(-5 : ℂ)‖ = 5 by norm_num]
    gcongr
    exact hE (-σT - 1) (-s.re - ((1 : ℕ) : ℝ)) (by push_cast; linarith)
  have p4 : ‖shF s (j : ℝ) 3 M / 720‖
      ≤ 125 * ((S : ℝ) * (S + 1) * (S + 2)) * ((expL (logN (5 * M + j)) (-σT - 3)).hi : ℝ) / 720 := by
    rw [norm_div, norm_shF 3 hpos, shCoeff_three, show ‖(720 : ℂ)‖ = 720 by norm_num, norm_mul,
      show ‖(-125 : ℂ)‖ = 125 by norm_num, norm_mul, norm_mul]
    have h1 := hsk 1; have h2 := hsk 2
    simp only [Nat.cast_one, Nat.cast_ofNat] at h1 h2
    have h3 := hE (-σT - 3) (-s.re - ((3 : ℕ) : ℝ)) (by push_cast; linarith)
    gcongr
    all_goals first | exact hS | exact h1 | exact h2 | exact h3
  have p5 : ‖shRem s (j : ℝ) M / 120‖ ≤ 1 / 120 * (7 / 96 * (3125 * ((S : ℝ) * (S + 1) * (S + 2) * (S + 3) * (S + 4)))
      * (((expL (logN (5 * M + j)) (-(σT + 4))).hi : ℝ) / (5 * ((σT : ℝ) + 4)))) := by
    have hrem := norm_shRem_le hre4 (a := (j : ℝ)) (Nat.cast_nonneg j) hM
    have h0 := hsk 0; have h1 := hsk 1; have h2 := hsk 2; have h3 := hsk 3; have h4 := hsk 4
    simp only [Nat.cast_zero, add_zero, Nat.cast_one, Nat.cast_ofNat] at h0 h1 h2 h3 h4
    have hpw := hE (-(σT + 4)) (-(s.re + 4)) (by push_cast; linarith)
    have hden : (0 : ℝ) < 5 * ((σT : ℝ) + 4) := by have : (-4 : ℝ) < σT := by exact_mod_cast hσT
                                                   linarith
    have hhi0 : (0 : ℝ) ≤ ((expL (logN (5 * M + j)) (-(σT + 4))).hi : ℝ) :=
      le_trans (Real.rpow_nonneg hpos.le _) hpw
    have hden' : (0 : ℝ) < 5 * (s.re + 4) := by linarith
    have hfrac : (5 * (M : ℝ) + j) ^ (-(s.re + 4)) / (5 * (s.re + 4))
        ≤ ((expL (logN (5 * M + j)) (-(σT + 4))).hi : ℝ) / (5 * ((σT : ℝ) + 4)) := by
      calc (5 * (M : ℝ) + j) ^ (-(s.re + 4)) / (5 * (s.re + 4))
          ≤ ((expL (logN (5 * M + j)) (-(σT + 4))).hi : ℝ) / (5 * (s.re + 4)) := by gcongr
        _ ≤ ((expL (logN (5 * M + j)) (-(σT + 4))).hi : ℝ) / (5 * ((σT : ℝ) + 4)) :=
          div_le_div_of_nonneg_left hhi0 hden (by linarith)
    have hprod : ‖s‖ * ‖s + 1‖ * ‖s + 2‖ * ‖s + 3‖ * ‖s + 4‖
        ≤ (S : ℝ) * (S + 1) * (S + 2) * (S + 3) * (S + 4) := by
      gcongr
      all_goals first | exact h0 | exact h1 | exact h2 | exact h3 | exact h4 | exact hS
    rw [norm_div, show ‖(120 : ℂ)‖ = 120 by norm_num]
    calc ‖shRem s (j : ℝ) M‖ / 120
        ≤ (7 / 96 * (3125 * (‖s‖ * ‖s + 1‖ * ‖s + 2‖ * ‖s + 3‖ * ‖s + 4‖))
            * ((5 * M + j) ^ (-(s.re + 4)) / (5 * (s.re + 4)))) / 120 := by gcongr
      _ = 1 / 120 * (7 / 96 * (3125 * (‖s‖ * ‖s + 1‖ * ‖s + 2‖ * ‖s + 3‖ * ‖s + 4‖))
            * ((5 * M + j) ^ (-(s.re + 4)) / (5 * (s.re + 4)))) := by ring
      _ ≤ 1 / 120 * (7 / 96 * (3125 * ((S : ℝ) * (S + 1) * (S + 2) * (S + 3) * (S + 4)))
          * (((expL (logN (5 * M + j)) (-(σT + 4))).hi : ℝ) / (5 * ((σT : ℝ) + 4)))) := by
        gcongr 1 / 120 * (7 / 96 * (3125 * ?_) * ?_)
  have hT : shTail s (j : ℝ) M
      = ((5 * M + j : ℝ) : ℂ) ^ (1 - s) / (5 * (s - 1)) + shF s (j : ℝ) 0 M / 2
        - shF s (j : ℝ) 1 M / 12 + shF s (j : ℝ) 3 M / 720 + shRem s (j : ℝ) M / 120 := rfl
  have hsum : ‖shTail s (j : ℝ) M‖ ≤ ‖((5 * M + j : ℝ) : ℂ) ^ (1 - s) / (5 * (s - 1))‖ + ‖shF s (j : ℝ) 0 M / 2‖
        + ‖shF s (j : ℝ) 1 M / 12‖ + ‖shF s (j : ℝ) 3 M / 720‖ + ‖shRem s (j : ℝ) M / 120‖ := by
    rw [hT]
    have a1 := norm_add_le (((5 * M + j : ℝ) : ℂ) ^ (1 - s) / (5 * (s - 1))) (shF s (j : ℝ) 0 M / 2)
    have a2 := norm_sub_le (((5 * M + j : ℝ) : ℂ) ^ (1 - s) / (5 * (s - 1)) + shF s (j : ℝ) 0 M / 2)
      (shF s (j : ℝ) 1 M / 12)
    have a3 := norm_add_le (((5 * M + j : ℝ) : ℂ) ^ (1 - s) / (5 * (s - 1)) + shF s (j : ℝ) 0 M / 2
      - shF s (j : ℝ) 1 M / 12) (shF s (j : ℝ) 3 M / 720)
    have a4 := norm_add_le (((5 * M + j : ℝ) : ℂ) ^ (1 - s) / (5 * (s - 1)) + shF s (j : ℝ) 0 M / 2
      - shF s (j : ℝ) 1 M / 12 + shF s (j : ℝ) 3 M / 720) (shRem s (j : ℝ) M / 120)
    linarith
  unfold tailSupJ
  push_cast
  linarith [hsum, p1, p2, p3, p4, p5]

/-- Upper bound for `‖tailPart M s‖`. -/
def tailSup (σT dT S : ℚ) (M : ℕ) : ℚ :=
  normUp (kBox chiTab 1) * tailSupJ σT dT S (logN (5 * M + 1)) + normUp (kBox chiTab 2) * tailSupJ σT dT S (logN (5 * M + 2))
    + normUp (kBox chiTab 3) * tailSupJ σT dT S (logN (5 * M + 3)) + normUp (kBox chiTab 4) * tailSupJ σT dT S (logN (5 * M + 4))

lemma norm_tailPart_le {σT dT S : ℚ} {s : ℂ} (hre : (σT : ℝ) ≤ s.re) (hσT : -4 < σT) (hdT : 0 < dT)
    (him : (dT : ℝ) ≤ |s.im|) (hS : ‖s‖ ≤ S) {M : ℕ} (hM : 1 ≤ M) :
    ‖tailPart M s‖ ≤ (tailSup σT dT S M : ℝ) := by
  have m : ∀ j : ℕ, ‖kappa j * shTail s ((j : ℕ) : ℝ) M‖
      ≤ (normUp (kBox chiTab j) : ℝ) * (tailSupJ σT dT S (logN (5 * M + j)) : ℝ) := by
    intro j
    rw [norm_mul]
    exact mul_le_mul (norm_le_normUp (mem_kBox j)) (norm_shTail_le hre hσT hdT him hS hM) (norm_nonneg _)
      ((norm_nonneg _).trans (norm_le_normUp (mem_kBox j)))
  have hsum : ‖tailPart M s‖ ≤ ‖kappa 1 * shTail s ((1 : ℕ) : ℝ) M‖ + ‖kappa 2 * shTail s ((2 : ℕ) : ℝ) M‖
      + ‖kappa 3 * shTail s ((3 : ℕ) : ℝ) M‖ + ‖kappa 4 * shTail s ((4 : ℕ) : ℝ) M‖ := by
    unfold tailPart
    exact norm_add₄_le
  have e : (tailSup σT dT S M : ℝ) = (normUp (kBox chiTab 1) : ℝ) * (tailSupJ σT dT S (logN (5 * M + 1)) : ℝ)
      + (normUp (kBox chiTab 2) : ℝ) * (tailSupJ σT dT S (logN (5 * M + 2)) : ℝ)
      + (normUp (kBox chiTab 3) : ℝ) * (tailSupJ σT dT S (logN (5 * M + 3)) : ℝ)
      + (normUp (kBox chiTab 4) : ℝ) * (tailSupJ σT dT S (logN (5 * M + 4)) : ℝ) := by
    unfold tailSup; push_cast; ring
  rw [e]
  linarith [hsum, m 1, m 2, m 3, m 4]

/-! ## The certificate parameters and the assembly -/

/-- Radius of the circle around `s₁`. -/
def rZ : ℚ := 1 / 1000
/-- Radius of the disc on which the tail's sup is taken (Cauchy twice needs `rZ ≤ RT/4`). -/
def RT : ℚ := 2 / 5
/-- Cut `M′` for the `dh''` bound (the evaluation points use `Mc`). -/
def Mz : ℕ := 40
def σlo : ℚ := σ1 - rZ
def σT : ℚ := σ1 - RT
def dT : ℚ := t1 - RT
def SS : ℚ := σ1 + t1 + RT

/-- The term bounds `ubK σlo (a + k) ≤ kc (a + k)`, `k < len`. -/
def chunkK (kc : ℕ → ℚ) (a : ℕ) : ℕ → Bool
  | 0 => true
  | k + 1 => chunkK kc a k && decide (ubK σlo (a + k) ≤ kc (a + k))

lemma chunkK_spec {kc : ℕ → ℚ} {a : ℕ} :
    ∀ len, chunkK kc a len = true → ∀ k < len, ubK σlo (a + k) ≤ kc (a + k)
  | 0, _, k, hk => absurd hk (Nat.not_lt_zero k)
  | len + 1, h, k, hk => by
    simp only [chunkK, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | rfl
    · exact chunkK_spec len h.1 k hk
    · exact h.2

lemma ubK_le_of_chunks {kc : ℕ → ℚ} (h : ∀ i < Mz, chunkK kc (5 * i) 5 = true) :
    ∀ n < 5 * Mz, ubK σlo n ≤ kc n := by
  intro n hn
  have := chunkK_spec 5 (h (n / 5) (by omega)) (n % 5) (Nat.mod_lt _ (by norm_num))
  rwa [Nat.div_add_mod] at this

def sumK (kc : ℕ → ℚ) : ℕ → ℚ
  | 0 => 0
  | k + 1 => sumK kc k + kc k

lemma sum_eq_sumK (kc : ℕ → ℚ) (k : ℕ) : ∑ n ∈ Finset.range k, (kc n : ℝ) = (sumK kc k : ℝ) := by
  induction k with
  | zero => simp [sumK]
  | succ k ih => rw [Finset.sum_range_succ, ih, sumK]; push_cast; ring

/-- `K = ∑ claims + 8·MT/RT²`, the bound on `‖dh''‖` over `closedBall s₁ rZ`. -/
def Kq (kc : ℕ → ℚ) : ℚ := sumK kc (5 * Mz) + 8 * tailSup σT dT SS Mz / (RT * RT)

/-- The circle bound beats the centre: `3·up + 2K r² < lo`. -/
def zeroIneq (up lo K : ℚ) : Bool := decide (3 * up + 2 * K * (rZ * rZ) < lo)

/-- Everything checked at once, apart from the term bounds (`chunkK`). -/
def zeroOK (kc : ℕ → ℚ) : Bool :=
  zeroIneq eps1 delta2 (Kq kc) && decide (0 < dT) && decide (-4 < σT) && decide (1 / 2 < σlo)
    && decide (4 * rZ ≤ RT) && decide (0 < rZ) && decide (0 < t1)

lemma closedBall_sub_lemDomain {c : ℂ} {R : ℝ} (h1 : -4 < c.re - R) (h2 : 0 < c.im - R) :
    closedBall c R ⊆ lemDomain := by
  intro z hz
  rw [mem_closedBall, dist_eq_norm] at hz
  have hre := Complex.abs_re_le_norm (z - c)
  have him := Complex.abs_im_le_norm (z - c)
  simp only [Complex.sub_re, Complex.sub_im] at hre him
  refine ⟨?_, ?_⟩
  · show -4 < z.re
    linarith [abs_le.1 (hre.trans hz)]
  · intro h1'
    have : z.im = 0 := by rw [Set.mem_singleton_iff.1 h1']; simp
    linarith [abs_le.1 (him.trans hz)]

lemma differentiableAt_tailPart {M : ℕ} (hM : 1 ≤ M) {s : ℂ} (hs : s ∈ lemDomain) :
    DifferentiableAt ℂ (tailPart M) s := by
  have h := fun j : ℕ => (differentiableAt_const (kappa j)).mul
    (differentiableAt_shTail hs (a := ((j : ℕ) : ℝ)) (Nat.cast_nonneg j) hM)
  have e : tailPart M = fun s => kappa 1 * shTail s ((1 : ℕ) : ℝ) M + kappa 2 * shTail s ((2 : ℕ) : ℝ) M
      + kappa 3 * shTail s ((3 : ℕ) : ℝ) M + kappa 4 * shTail s ((4 : ℕ) : ℝ) M := rfl
  rw [e]
  exact (((h 1).add (h 2)).add (h 3)).add (h 4)

lemma differentiableOn_tailPart {M : ℕ} (hM : 1 ≤ M) : DifferentiableOn ℂ (tailPart M) lemDomain :=
  fun _ hs => (differentiableAt_tailPart hM hs).differentiableWithinAt

lemma deriv2_dh_eq {M : ℕ} (hM : 1 ≤ M) {ξ : ℂ} (hξ : ξ ∈ lemDomain) :
    deriv (deriv dh) ξ = fin2 M ξ + deriv (deriv (tailPart M)) ξ := by
  have hU := isOpen_lemDomain
  have hev : dh =ᶠ[𝓝 ξ] fun s => finPart M s + tailPart M s := by
    filter_upwards [hU.mem_nhds hξ] with s hs using dh_eq_fin_add_tail hM hs
  have hev1 : deriv dh =ᶠ[𝓝 ξ] fun s => fin1 M s + deriv (tailPart M) s := by
    filter_upwards [hev.deriv, hU.mem_nhds hξ] with s h1 hs
    rw [h1]; exact ((hasDerivAt_finPart M s).add (differentiableAt_tailPart hM hs).hasDerivAt).deriv
  have hTd : DifferentiableAt ℂ (deriv (tailPart M)) ξ :=
    (((differentiableOn_tailPart hM).deriv hU) ξ hξ).differentiableAt (hU.mem_nhds hξ)
  rw [hev1.deriv_eq]; exact ((hasDerivAt_fin1 M ξ).add hTd.hasDerivAt).deriv

/-- **The zero certificate, assembled.** Given the term bounds, `zeroOK`, and the two certified values
`‖dh s₁‖ ≤ eps1`, `delta2 ≤ ‖dh(s₁ + 1/1000)‖`, `dh` has a zero within `rZ` of `s₁`, and its real part exceeds `1/2`. -/
theorem exists_zero_of_cert {kc : ℕ → ℚ} (hk : ∀ i < Mz, chunkK kc (5 * i) 5 = true) (hok : zeroOK kc = true)
    (h1 : ‖dh ((σ1 : ℂ) + (t1 : ℂ) * I)‖ ≤ (eps1 : ℝ))
    (h2 : (delta2 : ℝ) ≤ ‖dh ((σ2 : ℂ) + (t1 : ℂ) * I)‖) :
    ∃ z, ‖z - ((σ1 : ℂ) + (t1 : ℂ) * I)‖ < (rZ : ℝ) ∧ 1 / 2 < z.re ∧ dh z = 0 := by
  simp only [zeroOK, zeroIneq, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨hineq, hdT⟩, hσT⟩, hσlo⟩, h4r⟩, hr0⟩, ht1⟩ := hok
  set c : ℂ := (σ1 : ℂ) + (t1 : ℂ) * I with hc
  have hcre : c.re = σ1 := by simp [hc]
  have hcim : c.im = t1 := by simp [hc]
  have hr : (0 : ℝ) < rZ := by exact_mod_cast hr0
  have hσlo' : (1 / 2 : ℝ) < σlo := by
    have := (Rat.cast_lt (K := ℝ)).2 hσlo; push_cast at this; linarith
  have hdT' : (0 : ℝ) < dT := by exact_mod_cast hdT
  have hσT' : (-4 : ℝ) < σT := by exact_mod_cast hσT
  have h4r' : 4 * (rZ : ℝ) ≤ RT := by exact_mod_cast h4r
  have eσlo : (σlo : ℝ) = σ1 - rZ := by simp [σlo]
  have eσT : (σT : ℝ) = σ1 - RT := by simp [σT]
  have edT : (dT : ℝ) = t1 - RT := by simp [dT]
  have eSS : (SS : ℝ) = σ1 + t1 + RT := by simp [SS]
  have hRT : (0 : ℝ) < RT := by linarith
  have hball : closedBall c (rZ : ℝ) ⊆ lemDomain :=
    closedBall_sub_lemDomain (by rw [hcre]; linarith) (by rw [hcim]; linarith)
  have hballT : closedBall c (RT : ℝ) ⊆ lemDomain :=
    closedBall_sub_lemDomain (by rw [hcre]; linarith) (by rw [hcim]; linarith)
  have hMz : 1 ≤ Mz := by norm_num [Mz]
  -- sup of the tail on closedBall c RT
  have hMT : ∀ z ∈ closedBall c (RT : ℝ), ‖tailPart Mz z‖ ≤ (tailSup σT dT SS Mz : ℝ) := by
    intro z hz
    rw [mem_closedBall, dist_eq_norm] at hz
    have hre := Complex.abs_re_le_norm (z - c)
    have him := Complex.abs_im_le_norm (z - c)
    simp only [Complex.sub_re, Complex.sub_im, hcre, hcim] at hre him
    have hσ1 : (0 : ℝ) < σ1 := by linarith
    have ht1' : (0 : ℝ) < t1 := by exact_mod_cast ht1
    refine norm_tailPart_le ?_ hσT hdT ?_ ?_ hMz
    · rw [eσT]; linarith [abs_le.1 (hre.trans hz)]
    · rw [edT]; have := abs_le.1 (him.trans hz)
      rw [abs_of_pos (by linarith : (0 : ℝ) < z.im)]; linarith
    · rw [eSS]
      have hc' : ‖c‖ ≤ σ1 + t1 := by
        have := Complex.norm_le_abs_re_add_abs_im c
        rw [hcre, hcim, abs_of_pos hσ1, abs_of_pos ht1'] at this; exact this
      calc ‖z‖ = ‖(z - c) + c‖ := by ring_nf
        _ ≤ ‖z - c‖ + ‖c‖ := norm_add_le _ _
        _ ≤ RT + (σ1 + t1) := add_le_add hz hc'
        _ = _ := by ring
  have hT2 := norm_deriv2_le_of_sup isOpen_lemDomain (differentiableOn_tailPart hMz) hRT hr
    (by linarith) hballT hMT
  -- the bound on dh'' over closedBall c rZ
  have hK : ∀ ξ ∈ closedBall c (rZ : ℝ), ‖deriv (deriv dh) ξ‖ ≤ (Kq kc : ℝ) := by
    intro ξ hξ
    have hξd := hball hξ
    rw [deriv2_dh_eq hMz hξd]
    have hreξ : (σlo : ℝ) ≤ ξ.re := by
      rw [mem_closedBall, dist_eq_norm] at hξ
      have hre := Complex.abs_re_le_norm (ξ - c)
      simp only [Complex.sub_re, hcre] at hre
      rw [eσlo]; linarith [abs_le.1 (hre.trans hξ)]
    have hf := (norm_fin2_le hreξ Mz).trans
      (Finset.sum_le_sum fun n hn => (by exact_mod_cast ubK_le_of_chunks hk n (Finset.mem_range.1 hn) :
        (ubK σlo n : ℝ) ≤ kc n))
    rw [sum_eq_sumK] at hf
    have ht := hT2 ξ hξ
    have eK : (Kq kc : ℝ) = (sumK kc (5 * Mz) : ℝ) + 8 * (tailSup σT dT SS Mz : ℝ) / (RT : ℝ) ^ 2 := by
      simp only [Kq]; push_cast; ring
    rw [eK]
    exact (norm_add_le _ _).trans (add_le_add hf ht)
  -- the circle
  have hcirc := norm_ge_on_sphere_of_deriv2 isOpen_univ differentiable_dh.differentiableOn hr
    (subset_univ _) hK
  have hcr : c + ((rZ : ℝ) : ℂ) = (σ2 : ℂ) + (t1 : ℂ) * I := by
    simp only [hc, σ2, rZ]; push_cast; ring
  have hineq' : 3 * (eps1 : ℝ) + 2 * (Kq kc : ℝ) * ((rZ : ℝ) * (rZ : ℝ)) < delta2 := by exact_mod_cast hineq
  have hlt : ∀ z ∈ sphere c (rZ : ℝ), ‖dh c‖ < ‖dh z‖ := by
    intro z hz
    have hz' := hcirc z hz
    rw [hcr] at hz'
    have hs := norm_sub_norm_le (dh ((σ2 : ℂ) + (t1 : ℂ) * I)) (dh c)
    nlinarith [h1, h2, norm_nonneg (dh c)]
  obtain ⟨z, hz, hz0⟩ := exists_zero_of_norm_lt_on_sphere differentiable_dh.differentiableOn hr
    (subset_univ _) hlt
  rw [mem_ball, dist_eq_norm] at hz
  refine ⟨z, hz, ?_, hz0⟩
  have hre := Complex.abs_re_le_norm (z - c)
  simp only [Complex.sub_re, hcre] at hre
  linarith [abs_le.1 (hre.trans hz.le)]

end LeanClassics.DavenportHeilbronn.Eval
