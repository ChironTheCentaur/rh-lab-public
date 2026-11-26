import Littlewood.Assembly

/-!
# Littlewood's lemma (log form): the main theorem
-/

open Complex Set MeasureTheory intervalIntegral Metric Topology Filter

namespace Littlewood

lemma abs_sub_clamp_lt {a b e x : ℝ} (hab : a ≤ b) (he : 0 < e) (hx : x ∈ Ioo (a - e) (b + e)) :
    |x - max a (min x b)| < e := by
  obtain ⟨h1, h2⟩ := hx
  rcases le_total x b with h | h <;> rcases le_total a x with h' | h'
  · rw [min_eq_left h, max_eq_right h']; simpa using he
  · rw [min_eq_left h, max_eq_left h', abs_sub_lt_iff]; constructor <;> linarith
  · rw [min_eq_right h, max_eq_right hab, abs_sub_lt_iff]; constructor <;> linarith
  · rw [min_eq_right h, max_eq_right hab, show x - b = 0 by linarith]; simpa using he

lemma frequently_mem_rect {a b c d : ℝ} (hab : a < b) (hcd : c < d) {z : ℂ}
    (hz : z ∈ Icc a b ×ℂ Icc c d) : ∃ᶠ w in 𝓝[≠] z, w ∈ Icc a b ×ℂ Icc c d := by
  set O := Ioo a b ×ℂ Ioo c d
  have hOR : O ⊆ Icc a b ×ℂ Icc c d := fun z hz => ⟨Ioo_subset_Icc_self hz.1, Ioo_subset_Icc_self hz.2⟩
  have hcl : closure O = Icc a b ×ℂ Icc c d := by
    rw [closure_reProdIm, closure_Ioo hab.ne, closure_Ioo hcd.ne]
  by_cases hzO : z ∈ O
  · have : O ∈ 𝓝 z := (isOpen_Ioo.reProdIm isOpen_Ioo).mem_nhds hzO
    exact (eventually_nhdsWithin_of_eventually_nhds (Filter.mem_of_superset this hOR)).frequently
  · rw [← hcl, mem_closure_iff_frequently] at hz
    rw [frequently_nhdsWithin_iff]
    refine hz.mono fun w hw => ⟨hOR hw, fun h => hzO ?_⟩
    rw [Set.mem_singleton_iff.1 h] at hw; exact hw

/-- **Littlewood's lemma, log form.** Let `f` be analytic on a neighbourhood of the rectangle
`R = [a, b] × [c, d]` (`a < b`, `c < d`) with no zero on its boundary. Then

  ∫_c^d log‖f(a+it)‖ dt − ∫_c^d log‖f(b+it)‖ dt + (b − a) ∫_c^d Re (f'/f)(b+it) dt
    − ∫_a^b (x − a) Im (f'/f)(x+id) dx + ∫_a^b (x − a) Im (f'/f)(x+ic) dx
  = 2π ∑_ρ (Re ρ − a),

the sum over the zeros `ρ` of `f` in `R` with multiplicity (`MeromorphicOn.divisor f R ρ`). -/
theorem littlewood {f : ℂ → ℂ} {a b c d : ℝ} (hab : a < b) (hcd : c < d)
    (hf : AnalyticOnNhd ℂ f (Icc a b ×ℂ Icc c d))
    (hbd : ∀ z, OnEdge a b c d z → f z ≠ 0) :
    lhs f a b c d =
      2 * Real.pi * ∑ᶠ ρ, (MeromorphicOn.divisor f (Icc a b ×ℂ Icc c d) ρ : ℝ) * (ρ.re - a) := by
  set R := Icc a b ×ℂ Icc c d with hR
  set D := MeromorphicOn.divisor f R with hD
  have hRc : IsCompact R := isCompact_Icc.reProdIm isCompact_Icc
  have hRconv : Convex ℝ R := by
    have : R = ({z : ℂ | a ≤ z.re} ∩ {z | z.re ≤ b}) ∩ ({z | c ≤ z.im} ∩ {z | z.im ≤ d}) := by
      ext z; simp [hR, mem_reProdIm, and_assoc]
    rw [this]
    exact ((convex_halfSpace_re_ge a).inter (convex_halfSpace_re_le b)).inter
      ((convex_halfSpace_im_ge c).inter (convex_halfSpace_im_le d))
  have z0mem : (a : ℂ) + c * I ∈ R := by simp [hR, mem_reProdIm, hab.le, hcd.le]
  have z0edge : OnEdge a b c d ((a : ℂ) + c * I) := ⟨z0mem, Or.inl (by simp)⟩
  have hmero := hf.meromorphicOn
  have h₂ : ∀ u : R, meromorphicOrderAt f u ≠ ⊤ := by
    rw [← hmero.exists_meromorphicOrderAt_ne_top_iff_forall ⟨⟨_, z0mem⟩, hRconv.isPreconnected⟩]
    refine ⟨⟨_, z0mem⟩, ?_⟩
    rw [(hf _ z0mem).meromorphicOrderAt_eq]
    have := (analyticOrderAt_eq_zero (f := f) (z₀ := (a : ℂ) + c * I)).2 (Or.inr (hbd _ z0edge))
    simp [this]
  have h₃ : D.support.Finite := D.finiteSupport hRc
  obtain ⟨g, hg_an, hg0, hfg⟩ := hmero.extract_zeros_poles h₂ h₃
  set S := h₃.toFinset with hS
  have hDnn : ∀ u, 0 ≤ D u := fun u => MeromorphicOn.AnalyticOnNhd.divisor_nonneg hf u
  -- zeros lie in the open rectangle
  have hSR : ∀ u ∈ S, a < u.re ∧ u.re < b ∧ c < u.im ∧ u.im < d := by
    intro u hu
    have hu' : D u ≠ 0 := by simpa [hS] using hu
    have huR : u ∈ R := D.supportWithinDomain hu'
    have hfu : f u = 0 := by
      by_contra h
      apply hu'
      rw [hD, MeromorphicOn.AnalyticOnNhd.divisor_apply hf huR, analyticOrderAt_eq_zero.2 (Or.inr h)]
      simp
    have hne : ¬ OnEdge a b c d u := fun h => hbd u h hfu
    simp only [OnEdge, not_and, not_or] at hne
    obtain ⟨h1, h2, h3, h4⟩ := hne huR
    obtain ⟨⟨r1, r2⟩, ⟨i1, i2⟩⟩ := huR
    exact ⟨lt_of_le_of_ne r1 (Ne.symm h1), lt_of_le_of_ne r2 h2, lt_of_le_of_ne i1 (Ne.symm h3),
      lt_of_le_of_ne i2 h4⟩
  -- the polynomial factor
  set P : ℂ → ℂ := fun z => ∏ u ∈ S, (z - u) ^ (D u).toNat with hP
  have hPeq : (∏ᶠ u, (· - u) ^ D u) = P := by
    rw [finprod_eq_prod_of_mulSupport_subset (s := S)]
    · ext z
      simp only [hP, Finset.prod_apply]
      refine Finset.prod_congr rfl fun u _ => ?_
      show (z - u) ^ D u = _
      rw [← zpow_natCast, Int.toNat_of_nonneg (hDnn u)]
    · intro u hu
      rw [hS, Finset.mem_coe, Set.Finite.mem_toFinset, Function.mem_support]
      intro h0
      apply hu
      simp [h0]
  have hPd : Differentiable ℂ P := by
    rw [hP]; fun_prop
  -- `f = P * g` near every point of `R`
  have hloc : ∀ z ∈ R, f =ᶠ[𝓝 z] fun w => P w * g w := by
    intro z hz
    have han : AnalyticAt ℂ (fun w => f w - P w * g w) z :=
      (hf z hz).sub ((hPd.analyticAt z).mul (hg_an z hz))
    have hT : ∀ᶠ w in 𝓝[≠] z, w ∈ R → f w = P w * g w := by
      have hdisj := (mem_codiscreteWithin.1 hfg) z hz
      rw [Filter.disjoint_principal_right] at hdisj
      filter_upwards [hdisj] with w hw hwR
      by_contra hne
      apply hw
      refine ⟨hwR, ?_⟩
      simp only [Set.mem_ofPred_eq]
      rw [hPeq]
      simpa using hne
    have hfreq : ∃ᶠ w in 𝓝[≠] z, f w - P w * g w = 0 :=
      (frequently_mem_rect hab hcd hz).mp (hT.mono fun w h hw => sub_eq_zero.2 (h hw))
    filter_upwards [han.frequently_zero_iff_eventually_zero.1 hfreq] with w hw
    exact sub_eq_zero.1 hw
  -- boundary identities
  have hzu : ∀ z, OnEdge a b c d z → ∀ u ∈ S, z - u ≠ 0 := by
    intro z hz u hu h0
    obtain ⟨r1, r2, i1, i2⟩ := hSR u hu
    rw [sub_eq_zero.1 h0] at hz
    rcases hz.2 with h | h | h | h <;> linarith
  have hEg : EdgeGood g a b c d := fun z hz => ⟨hg_an z hz.1, hg0 ⟨z, hz.1⟩⟩
  have hEF : ∀ u ∈ S, EdgeGood (fun z => z - u) a b c d := fun u hu z hz =>
    ⟨analyticAt_id.sub analyticAt_const, hzu z hz u hu⟩
  have hP0 : ∀ z, OnEdge a b c d z → P z ≠ 0 := fun z hz =>
    Finset.prod_ne_zero_iff.2 fun u hu => pow_ne_zero _ (hzu z hz u hu)
  have hlog : ∀ z, OnEdge a b c d z → Real.log ‖f z‖ =
      ∑ u ∈ S, ((D u).toNat : ℝ) * Real.log ‖z - u‖ + Real.log ‖g z‖ := by
    intro z hz
    rw [(hloc z hz.1).eq_of_nhds, norm_mul,
      Real.log_mul (norm_ne_zero_iff.2 (hP0 z hz)) (norm_ne_zero_iff.2 (hg0 ⟨z, hz.1⟩)), hP]
    simp only
    rw [norm_prod, Real.log_prod (fun u hu => norm_ne_zero_iff.2 (pow_ne_zero _ (hzu z hz u hu)))]
    simp [norm_pow, Real.log_pow]
  have hld : ∀ z, OnEdge a b c d z → logDeriv f z =
      ∑ u ∈ S, (((D u).toNat : ℝ) : ℂ) * logDeriv (fun z => z - u) z + logDeriv g z := by
    intro z hz
    rw [(logDeriv_congr_nhds (hloc z hz.1)).eq_of_nhds]
    change logDeriv (P * g) z = _
    rw [logDeriv_mul z (hP0 z hz) (hg0 ⟨z, hz.1⟩) (hPd z) (hg_an z hz.1).differentiableAt]
    congr 1
    have hPfun : P = ∏ u ∈ S, fun z => (z - u) ^ (D u).toNat := by
      ext w; simp [hP, Finset.prod_apply]
    rw [hPfun, logDeriv_prod (f := fun u z => (z - u) ^ (D u).toNat) (x := z)
      (fun u hu => pow_ne_zero _ (hzu z hz u hu))
      (fun u _ => (differentiableAt_id.sub_const u).pow _)]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [logDeriv_fun_pow (by fun_prop : DifferentiableAt ℂ (fun z => z - u) z)]
    push_cast; rfl
  have hlin := lhs_lin S (fun u => ((D u).toNat : ℝ)) (fun u => fun z => z - u) g f hab.le hcd.le
    hEF hEg hlog hld
  -- the zero-free factor
  have hg_lhs : lhs g a b c d = 0 := by
    set W := {z : ℂ | AnalyticAt ℂ g z ∧ g z ≠ 0}
    have hWo : IsOpen W := by
      rw [isOpen_iff_mem_nhds]
      intro z hz
      exact (hz.1.eventually_analyticAt.and (hz.1.continuousAt.eventually_ne hz.2))
    have hRW : R ⊆ W := fun z hz => ⟨hg_an z hz, hg0 ⟨z, hz⟩⟩
    obtain ⟨δ, hδ, hthick⟩ := hRc.exists_thickening_subset_open hWo hRW
    have hbox : box (a - δ / 2) (b + δ / 2) (c - δ / 2) (d + δ / 2) ⊆ W := by
      intro z hz
      apply hthick
      rw [Metric.mem_thickening_iff]
      refine ⟨((max a (min z.re b) : ℝ) : ℂ) + ((max c (min z.im d) : ℝ) : ℂ) * I, ?_, ?_⟩
      · simp only [hR, mem_reProdIm, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im,
          mul_one, sub_self, add_zero, add_im, mul_im, zero_add]
        exact ⟨⟨le_max_left _ _, max_le hab.le (min_le_right _ _)⟩,
          ⟨le_max_left _ _, max_le hcd.le (min_le_right _ _)⟩⟩
      · rw [dist_eq]
        refine lt_of_le_of_lt (norm_le_abs_re_add_abs_im _) ?_
        have e1 := abs_sub_clamp_lt hab.le (half_pos hδ) hz.1
        have e2 := abs_sub_clamp_lt hcd.le (half_pos hδ) hz.2
        simp only [sub_re, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
          sub_self, add_zero, sub_im, add_im, mul_im, zero_add]
        linarith
    refine lhs_eq_zero_of_ne_zero (p := a - δ / 2) (q := b + δ / 2) (r := c - δ / 2)
      (s := d + δ / 2) hab.le hcd.le ?_ ?_ ?_
    · intro z hz
      obtain ⟨⟨r1, r2⟩, ⟨i1, i2⟩⟩ := hz
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    · exact fun z hz => (hbox hz).1.differentiableAt.differentiableWithinAt
    · exact fun z hz => (hbox hz).2
  rw [hlin, hg_lhs, add_zero, finsum_eq_sum_of_support_subset (s := S), Finset.mul_sum]
  · refine Finset.sum_congr rfl fun u hu => ?_
    obtain ⟨r1, r2, i1, i2⟩ := hSR u hu
    rw [lhs_sub_const u r1 r2 i1 i2]
    have : ((D u).toNat : ℝ) = (D u : ℝ) := by exact_mod_cast Int.toNat_of_nonneg (hDnn u)
    rw [this]; ring
  · intro u hu
    simp only [hS, Finset.mem_coe, Set.Finite.mem_toFinset, Function.mem_support]
    intro h0
    apply hu
    simp [h0]

end Littlewood
