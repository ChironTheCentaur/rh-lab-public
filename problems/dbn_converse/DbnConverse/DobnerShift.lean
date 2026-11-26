import Mathlib
import Hurwitz

/-!
# Dobner's route to `Λ ≥ 0`: almost periodicity and the shift argument

A. Dobner, "A proof of Newman's conjecture for the extended Selberg class", arXiv:2005.05142,
Section 2 ("Deducing Theorem `newmansconj` from Theorem `mainthm`"). That deduction needs, besides the
main approximation theorem (not proved here), two general facts, proved in this file:

* **Bohr's almost periodicity** (H. Bohr 1922, Thm. 1, in the form Dobner uses it), for a Dirichlet
  series absolutely convergent at `α`: for every `ε > 0` and `T` there is a shift `τ ≥ T` with
  `|G(s + iτ) − G(s)| < ε` on the whole half-plane `Re s ≥ α` (`LSeries_almostPeriodic`). The proof
  needs no Kronecker independence: the finitely many unit vectors `n^{−iτ}` (`n ≤ N`) recur near
  `1` by compactness of the polydisc (`exists_shift`).
* **The shift argument** (Rouché in the paper; here Hurwitz, `Hurwitz.eventually_exists_zero`): if an
  entire, not identically zero, almost periodic `G` has a zero `s₀`, and `h` is holomorphic in the
  upper half-plane with `h − G → 0` uniformly on the strip `|Re s − Re s₀| ≤ r` as `Im s → ∞`, then
  `h` has zeros in that strip at arbitrarily large heights (`exists_zero_high`).
-/

open Complex Filter Topology Metric Set

namespace DbnConverse.Dobner

/-- **Simultaneous recurrence**: for every `N`, `δ > 0` and `T` there is `τ ≥ T` with
`‖n^{−iτ} − 1‖ < δ` for every `1 ≤ n ≤ N`. -/
theorem exists_shift (N : ℕ) {δ : ℝ} (hδ : 0 < δ) (T : ℝ) :
    ∃ τ : ℝ, T ≤ τ ∧ ∀ n : ℕ, 1 ≤ n → n ≤ N → ‖(n : ℂ) ^ (-(τ * I)) - 1‖ < δ := by
  set M : ℝ := max T 1
  have hM : 0 < M := lt_of_lt_of_le one_pos (le_max_right _ _)
  set u : ℕ → (Fin N → ℂ) := fun k i => (((i : ℕ) + 1 : ℕ) : ℂ) ^ (-(((k : ℝ) * M : ℝ) * I))
  have hnorm : ∀ (n : ℕ) (x : ℝ), 0 < n → ‖(n : ℂ) ^ (-(x * I))‖ = 1 := by
    intro n x hn
    rw [norm_natCast_cpow_of_pos hn]; simp
  have hK : IsCompact (Set.pi univ fun _ : Fin N => closedBall (0 : ℂ) 1) :=
    isCompact_univ_pi fun _ => isCompact_closedBall 0 1
  have hu : ∀ k, u k ∈ Set.pi univ fun _ : Fin N => closedBall (0 : ℂ) 1 := by
    intro k i _
    rw [mem_closedBall, dist_zero_right, hnorm _ _ (Nat.succ_pos _)]
  obtain ⟨a, -, φ, hφ, hlim⟩ := hK.tendsto_subseq hu
  obtain ⟨N₀, hN₀⟩ := Metric.cauchySeq_iff'.mp hlim.cauchySeq δ hδ
  have hd := hN₀ (N₀ + 1) (Nat.le_succ _)
  have hlt : φ N₀ < φ (N₀ + 1) := hφ (Nat.lt_succ_self _)
  refine ⟨((φ (N₀ + 1) - φ N₀ : ℕ) : ℝ) * M, ?_, ?_⟩
  · have h1 : (1 : ℝ) ≤ ((φ (N₀ + 1) - φ N₀ : ℕ) : ℝ) := by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr (by omega)
    calc T ≤ M := le_max_left _ _
      _ = 1 * M := (one_mul M).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right h1 hM.le
  · intro n hn1 hnN
    have hdi := (dist_pi_lt_iff hδ).mp hd ⟨n - 1, by omega⟩
    simp only [Function.comp, u] at hdi
    have hn' : ((n - 1 : ℕ) + 1 : ℕ) = n := by omega
    rw [hn', dist_eq] at hdi
    have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    have hsplit : (n : ℂ) ^ (-((((φ (N₀ + 1) - φ N₀ : ℕ) : ℝ) * M : ℝ) * I)) =
        (n : ℂ) ^ (-(((φ (N₀ + 1) : ℝ) * M : ℝ) * I)) /
          (n : ℂ) ^ (-(((φ N₀ : ℝ) * M : ℝ) * I)) := by
      rw [← cpow_sub _ _ hn0]
      congr 1
      rw [Nat.cast_sub hlt.le]; push_cast; ring
    rw [hsplit]
    have hB := hnorm n ((φ N₀ : ℝ) * M) (by omega)
    have hB0 : (n : ℂ) ^ (-(((φ N₀ : ℝ) * M : ℝ) * I)) ≠ 0 := by
      intro h; rw [h, norm_zero] at hB; exact zero_ne_one hB
    rw [div_sub_one hB0, norm_div, hB, div_one]
    exact hdi

/-- **Bohr's almost periodicity** for an absolutely convergent Dirichlet series: if `∑ f n n^{−α}`
converges absolutely, then for every `ε > 0` and `T` there is `τ ≥ T` with
`‖G(s + iτ) − G(s)‖ < ε` for all `s` with `Re s ≥ α`, `G = LSeries f`. -/
theorem LSeries_almostPeriodic {f : ℕ → ℂ} {α : ℝ} (hf : LSeriesSummable f α) {ε : ℝ}
    (hε : 0 < ε) (T : ℝ) :
    ∃ τ : ℝ, T ≤ τ ∧ ∀ s : ℂ, α ≤ s.re → ‖LSeries f (s + τ * I) - LSeries f s‖ < ε := by
  set A : ℕ → ℝ := fun n => ‖LSeries.term f α n‖
  have hA : Summable A := summable_norm_iff.mpr hf
  have hA0 : ∀ n, 0 ≤ A n := fun n => norm_nonneg _
  have htail := tendsto_sum_nat_add A
  obtain ⟨N, hN⟩ := (htail.eventually (gt_mem_nhds (show (0 : ℝ) < ε / 4 by positivity))).exists
  set S := ∑' n, A n
  have hS : 0 ≤ S := tsum_nonneg hA0
  set δ := ε / (4 * (S + 1))
  have hδ : 0 < δ := by positivity
  obtain ⟨τ, hτT, hτ⟩ := exists_shift N hδ T
  refine ⟨τ, hτT, fun s hs => ?_⟩
  have hsα : (α : ℂ).re ≤ s.re := by simpa using hs
  have hs1 : LSeriesSummable f s := hf.of_re_le_re hsα
  have hs2 : LSeriesSummable f (s + τ * I) := hf.of_re_le_re (by simpa using hs)
  set c : ℕ → ℝ := fun n => if n < N then δ else 2
  have hterm : ∀ n, ‖LSeries.term f (s + τ * I) n - LSeries.term f s n‖ ≤ A n * c n := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [A, c]
    have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
    have hdiff : LSeries.term f (s + τ * I) n - LSeries.term f s n =
        LSeries.term f s n * ((n : ℂ) ^ (-(τ * I)) - 1) := by
      rw [LSeries.term_of_ne_zero hn.ne', LSeries.term_of_ne_zero hn.ne', cpow_add _ _ hn0,
        cpow_neg]
      have h1 : (n : ℂ) ^ s ≠ 0 := by
        rw [Ne, cpow_eq_zero_iff]; tauto
      have h2 : (n : ℂ) ^ (τ * I) ≠ 0 := by
        rw [Ne, cpow_eq_zero_iff]; tauto
      field_simp
    rw [hdiff, norm_mul]
    have hle : ‖LSeries.term f s n‖ ≤ A n := LSeries.norm_term_le_of_re_le_re f hsα n
    have hu1 : ‖(n : ℂ) ^ (-(τ * I))‖ = 1 := by rw [norm_natCast_cpow_of_pos hn]; simp
    have hc : ‖(n : ℂ) ^ (-(τ * I)) - 1‖ ≤ c n := by
      simp only [c]
      split_ifs with hnN
      · exact (hτ n hn hnN.le).le
      · calc _ ≤ ‖(n : ℂ) ^ (-(τ * I))‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
          _ = 2 := by rw [hu1, norm_one]; norm_num
    exact mul_le_mul hle hc (norm_nonneg _) (hA0 n)
  have hc0 : ∀ n, 0 ≤ c n := fun n => by simp only [c]; split_ifs <;> positivity
  have hcle : ∀ n, c n ≤ δ + 2 := fun n => by simp only [c]; split_ifs <;> linarith
  have hAc : Summable fun n => A n * c n :=
    (hA.mul_left (δ + 2)).of_nonneg_of_le (fun n => mul_nonneg (hA0 n) (hc0 n))
      fun n => by rw [mul_comm (δ + 2)]; exact mul_le_mul_of_nonneg_left (hcle n) (hA0 n)
  have hsub : LSeries f (s + τ * I) - LSeries f s =
      ∑' n, (LSeries.term f (s + τ * I) n - LSeries.term f s n) := by
    rw [LSeries, LSeries, ← hs2.tsum_sub hs1]
  have hnorm_sum : Summable fun n => ‖LSeries.term f (s + τ * I) n - LSeries.term f s n‖ :=
    hAc.of_nonneg_of_le (fun _ => norm_nonneg _) hterm
  have hbound : ‖LSeries f (s + τ * I) - LSeries f s‖ ≤ ∑' n, A n * c n := by
    rw [hsub]
    exact (norm_tsum_le_tsum_norm hnorm_sum).trans (hnorm_sum.tsum_le_tsum hterm hAc)
  have hsplit := hAc.sum_add_tsum_nat_add N
  have hhead : ∑ i ∈ Finset.range N, A i * c i = δ * ∑ i ∈ Finset.range N, A i := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    simp only [c, Finset.mem_range.mp hi, ite_true]; ring
  have htl : ∑' i, A (i + N) * c (i + N) = 2 * ∑' i, A (i + N) := by
    rw [← tsum_mul_left]
    congr 1 with i
    simp only [c, show ¬ (i + N < N) by omega, ite_false]; ring
  have hhead_le : ∑ i ∈ Finset.range N, A i ≤ S := hA.sum_le_tsum _ fun i _ => hA0 i
  have hδS : δ * S < ε / 4 := by
    have : δ * S = ε / 4 * (S / (S + 1)) := by simp only [δ]; field_simp
    rw [this]
    have : S / (S + 1) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    nlinarith
  have hN' : ∑' i, A (i + N) < ε / 4 := hN
  calc ‖LSeries f (s + τ * I) - LSeries f s‖ ≤ ∑' n, A n * c n := hbound
    _ = δ * ∑ i ∈ Finset.range N, A i + 2 * ∑' i, A (i + N) := by rw [← hsplit, hhead, htl]
    _ ≤ δ * S + 2 * ∑' i, A (i + N) := by gcongr
    _ < ε := by linarith

/-- **The shift argument** (Dobner §2, with Hurwitz in place of Rouché). Let `G` be entire, not
identically zero, with a zero `s₀`, and almost periodic on the strip `|Re s − Re s₀| ≤ r`. Let `h` be
holomorphic on `Im s > 0` with `h − G → 0` uniformly on that strip as `Im s → ∞`. Then `h` has zeros
in the open strip `|Re s − Re s₀| < r` above every height. -/
theorem exists_zero_high {G h : ℂ → ℂ} (hG : Differentiable ℂ G) {s₀ : ℂ} (hG0 : G s₀ = 0)
    (hGnz : ∃ z, G z ≠ 0) {r : ℝ} (hr : 0 < r)
    (hap : ∀ ε > 0, ∀ T : ℝ, ∃ τ : ℝ, T ≤ τ ∧
      ∀ s : ℂ, |s.re - s₀.re| ≤ r → ‖G (s + τ * I) - G s‖ < ε)
    (hh : DifferentiableOn ℂ h {s | 0 < s.im})
    (happrox : ∀ ε > 0, ∃ Y : ℝ, ∀ s : ℂ, |s.re - s₀.re| ≤ r → Y ≤ s.im → ‖h s - G s‖ < ε)
    (Y : ℝ) : ∃ s : ℂ, |s.re - s₀.re| < r ∧ Y < s.im ∧ h s = 0 := by
  -- shifts τ m with both errors below 1/(m+1) on `ball s₀ r`
  have hpick : ∀ m : ℕ, ∃ τ : ℝ, (max Y 0 + |s₀.im| + r + 1 ≤ τ) ∧
      ∀ s ∈ ball s₀ r, ‖h (s + τ * I) - G s‖ < 1 / ((m : ℝ) + 1) := by
    intro m
    have hεm : (0 : ℝ) < 1 / ((m : ℝ) + 1) / 2 := by positivity
    obtain ⟨Y₁, hY₁⟩ := happrox _ hεm
    obtain ⟨τ, hτ, hτap⟩ := hap _ hεm (max (max Y 0 + |s₀.im| + r + 1) (|Y₁| + |s₀.im| + r))
    refine ⟨τ, le_trans (le_max_left _ _) hτ, fun s hs => ?_⟩
    rw [mem_ball, dist_eq] at hs
    have hre : |s.re - s₀.re| ≤ r := by
      have := abs_re_le_norm (s - s₀); rw [sub_re] at this; linarith
    have him : |s.im - s₀.im| ≤ r := by
      have := abs_im_le_norm (s - s₀); rw [sub_im] at this; linarith
    have hre' : |(s + τ * I).re - s₀.re| ≤ r := by simpa using hre
    have him' : Y₁ ≤ (s + τ * I).im := by
      simp only [add_im, mul_im, ofReal_re, I_im, mul_one, ofReal_im, I_re, mul_zero, add_zero]
      have h1 := le_trans (le_max_right _ _) hτ
      have := neg_abs_le Y₁ ; have := le_abs_self Y₁
      have := abs_sub_abs_le_abs_sub s.im s₀.im
      have := neg_abs_le s.im
      have : |s₀.im| - |s.im| ≤ r := by
        have := abs_sub_abs_le_abs_sub s₀.im s.im; rw [abs_sub_comm] at this; linarith
      linarith
    calc ‖h (s + τ * I) - G s‖
        ≤ ‖h (s + τ * I) - G (s + τ * I)‖ + ‖G (s + τ * I) - G s‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ < 1 / ((m : ℝ) + 1) / 2 + 1 / ((m : ℝ) + 1) / 2 :=
          add_lt_add (hY₁ _ hre' him') (hτap s hre)
      _ = 1 / ((m : ℝ) + 1) := by ring
  choose τ hτY hτ using hpick
  set F : ℕ → ℂ → ℂ := fun m s => h (s + τ m * I)
  have hconv : TendstoUniformlyOn F G atTop (ball s₀ r) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨m₀, hm₀⟩ := exists_nat_one_div_lt hε
    filter_upwards [eventually_ge_atTop m₀] with m hm s hs
    rw [dist_comm, dist_eq]
    calc ‖F m s - G s‖ < 1 / ((m : ℝ) + 1) := hτ m s hs
      _ ≤ 1 / ((m₀ : ℝ) + 1) := by gcongr
      _ < ε := hm₀
  have hFd : ∀ᶠ m in atTop, DifferentiableOn ℂ (F m) (ball s₀ r) := by
    refine Eventually.of_forall fun m => ?_
    have hshift : DifferentiableOn ℂ (fun s : ℂ => s + τ m * I) (ball s₀ r) :=
      (differentiable_id.add_const _).differentiableOn
    refine hh.comp hshift fun s hs => ?_
    rw [mem_ball, dist_eq] at hs
    have him : |s.im - s₀.im| ≤ r := by
      have := abs_im_le_norm (s - s₀); rw [sub_im] at this; linarith
    show 0 < (s + τ m * I).im
    simp only [add_im, mul_im, ofReal_re, I_im, mul_one, ofReal_im, I_re, mul_zero, add_zero]
    have := hτY m
    have := le_max_right Y 0
    have : |s₀.im| - |s.im| ≤ r := by
      have := abs_sub_abs_le_abs_sub s₀.im s.im; rw [abs_sub_comm] at this; linarith
    have := (abs_le.mp him).1
    have := neg_abs_le s₀.im
    linarith
  have hnc : ¬ ∀ z ∈ ball s₀ r, G z = 0 := by
    intro hz
    obtain ⟨z, hz'⟩ := hGnz
    have hA : AnalyticOnNhd ℂ G univ := hG.differentiableOn.analyticOnNhd isOpen_univ
    have hev : G =ᶠ[𝓝 s₀] 0 := by
      filter_upwards [ball_mem_nhds s₀ hr] with w hw using hz w hw
    exact hz' (hA.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
      (mem_univ s₀) hev (mem_univ z))
  have key := Hurwitz.eventually_exists_zero isOpen_ball (convex_ball s₀ r).isPreconnected hFd
    hconv.tendstoLocallyUniformlyOn hnc (mem_ball_self hr) hG0 hr
  obtain ⟨m, z, hz, hFz⟩ := key.exists
  refine ⟨z + τ m * I, ?_, ?_, hFz⟩
  · have hz' := hz.2
    rw [mem_ball, dist_eq] at hz'
    have := abs_re_le_norm (z - s₀); rw [sub_re] at this
    simpa using lt_of_le_of_lt this hz'
  · have hz' := hz.2
    rw [mem_ball, dist_eq] at hz'
    have him : |z.im - s₀.im| < r := by
      have := abs_im_le_norm (z - s₀); rw [sub_im] at this; linarith
    simp only [add_im, mul_im, ofReal_re, I_im, mul_one, ofReal_im, I_re, mul_zero, add_zero]
    have := hτY m
    have := le_max_left Y 0
    have : |s₀.im| - |z.im| ≤ r := by
      have := abs_sub_abs_le_abs_sub s₀.im z.im; rw [abs_sub_comm] at this; linarith
    have := (abs_lt.mp him).1
    have := neg_abs_le s₀.im
    linarith

end DbnConverse.Dobner
