/-
**idoneal route C, Part B, step 4: the square identity for Λ_sym.**

The χ-analogue of `Zeta23.XiPrime.ZeroFree.square_identity`: for χ primitive mod q > 1, Λ_sym = `completedLSym χ`,
Λ_sym(s) ≠ 0, Re s ≠ 1/2, R ≥ |s| + 2, and L(·, χ) ≠ 0 on the segments Im p = ±R, 1/2 ≤ Re p ≤ 2,

    (1/2πi)∮_{∂([1−R,R]×[−R,R])} wt s · Λ_sym′/Λ_sym
        = Σ_{|Im ρ| < R} m_ρ wt s ρ − Λ_sym′/Λ_sym(s) + Λ_sym′/Λ_sym(1 − s̄),

the sum over the nontrivial zeros ρ of L(s, χ) with m_ρ = `zeroMultL χ ρ`. The weight `wt`, the corners `zc`, `wc` and
the residue theorem with a meromorphic weight (`rectangleIntegral'_mul_logDeriv_weightPoles`) are ZeroFree's own,
generic in the function. What is χ-specific: the zeros of Λ_sym are exactly the nontrivial zeros of L
(`completedLSym_eq_zero_iff`), their orders are `zeroMultL` (`analyticOrderNatAt_completedLSym`), and the zero set is
invariant under ρ ↦ 1 − ρ̄ (`L_reflect_zero`), which keeps zeros off the lines Im = ±R. Oddness is not used.
-/
import LeanClassics.IdonealL1PartBBorder

open Complex Set Filter Topology Asymptotics
open scoped ComplexConjugate

set_option linter.unusedVariables false

noncomputable section

namespace LeanClassics.IdonealL1

open Zeta23 Zeta23.ThmE Zeta23.XiPrime.ZeroFree

/-- No zero of Λ_sym lies on Im p = ±R when L ≠ 0 on Im = ±R, 1/2 ≤ Re ≤ 2 (reflect the zeros with Re < 1/2). -/
theorem completedLSym_ne_zero_on_horizontals {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (hq : 1 < q)
    (hprim : χ.IsPrimitive) {R : ℝ}
    (hL : ∀ p : ℂ, (p.im = R ∨ p.im = -R) → 1 / 2 ≤ p.re → p.re ≤ 2 → DirichletCharacter.LFunction χ p ≠ 0) :
    ∀ p : ℂ, (p.im = R ∨ p.im = -R) → completedLSym χ p ≠ 0 := by
  intro p hp h0
  have nz := (completedLSym_eq_zero_iff hq hprim).mp h0
  rcases le_or_gt (1 / 2 : ℝ) p.re with hre | hre
  · exact hL p hp hre (by linarith [nz.2.2]) nz.1
  · have nz' := L_reflect_zero hq hprim p nz
    have e1 : (reflect p).re = 1 - p.re := by simp [reflect]
    have e2 : (reflect p).im = p.im := by simp [reflect]
    exact hL (reflect p) (by rw [e2]; exact hp) (by rw [e1]; linarith) (by rw [e1]; linarith [nz.2.1]) nz'.1

/-- **Square identity for Λ_sym.** -/
theorem square_identity_chi {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (hq : 1 < q)
    (hprim : χ.IsPrimitive) {s : ℂ} (hΛs : completedLSym χ s ≠ 0) (hs : s.re ≠ 1 / 2) {R : ℝ}
    (hR : ‖s‖ + 2 ≤ R)
    (hL : ∀ p : ℂ, (p.im = R ∨ p.im = -R) → 1 / 2 ≤ p.re → p.re ≤ 2 → DirichletCharacter.LFunction χ p ≠ 0) :
    ∃ Z : Finset ℂ, ((Z : Set ℂ) = {ρ : ℂ | IsNontrivialZeroL χ ρ ∧ -R < ρ.im ∧ ρ.im < R}) ∧
      RectangleIntegral' (fun p => wt s p * logDeriv (completedLSym χ) p) (zc R) (wc R)
        = (∑ ρ ∈ Z, (zeroMultL χ ρ : ℂ) * wt s ρ) - logDeriv (completedLSym χ) s
          + logDeriv (completedLSym χ) (reflect s) := by
  classical
  have hχ1 : χ ≠ 1 := ne_one_of_primitive hq hprim
  have hiff : ∀ p, completedLSym χ p = 0 ↔ IsNontrivialZeroL χ p := fun p =>
    completedLSym_eq_zero_iff hq hprim
  have hσ := abs_le.mp (Complex.abs_re_le_norm s)
  have ht := abs_le.mp (Complex.abs_im_le_norm s)
  have hR1 : 2 ≤ R := by linarith [norm_nonneg s]
  have hre : (zc R).re ≤ (wc R).re := by simp; linarith
  have him : (zc R).im ≤ (wc R).im := by simp; linarith
  have hmem : ∀ p : ℂ, p ∈ Rectangle (zc R) (wc R) ↔
      (1 - R ≤ p.re ∧ p.re ≤ R) ∧ (-R ≤ p.im ∧ p.im ≤ R) := by
    intro p
    simp only [Rectangle, Complex.mem_reProdIm, zc_re, zc_im, wc_re, wc_im,
      Set.uIcc_of_le (show (1 - R : ℝ) ≤ R by linarith),
      Set.uIcc_of_le (show (-R : ℝ) ≤ R by linarith), Set.mem_Icc]
  have hint : ∀ p : ℂ, Rectangle (zc R) (wc R) ∈ 𝓝 p ↔
      (1 - R < p.re ∧ p.re < R) ∧ (-R < p.im ∧ p.im < R) := by
    intro p
    rw [rectangle_mem_nhds_iff, Complex.mem_reProdIm, Set.uIoo_of_le hre, Set.uIoo_of_le him,
      zc_re, zc_im, wc_re, wc_im, Set.mem_Ioo, Set.mem_Ioo]
  have hnoZ := completedLSym_ne_zero_on_horizontals hq hprim hL
  -- the zero finset
  have hfin : {ρ : ℂ | IsNontrivialZeroL χ ρ ∧ -R < ρ.im ∧ ρ.im < R}.Finite :=
    ((LSeam_of hq hprim).finite_window (-R) R).subset (fun ρ ⟨h1, h2, h3⟩ => ⟨h1, h2, h3.le⟩)
  set Z : Finset ℂ := hfin.toFinset with hZdef
  have hZmem : ∀ ρ, ρ ∈ Z ↔ IsNontrivialZeroL χ ρ ∧ -R < ρ.im ∧ ρ.im < R := by
    intro ρ; rw [hZdef, Set.Finite.mem_toFinset]; rfl
  refine ⟨Z, hfin.coe_toFinset, ?_⟩
  -- the two poles of the weight
  have hsr : s ≠ reflect s := by
    intro h; apply hs
    have := congrArg Complex.re h
    simp [reflect] at this; linarith
  have hΛ' : completedLSym χ (reflect s) ≠ 0 := by
    intro h
    have h2 := L_reflect_zero hq hprim _ ((hiff _).mp h)
    have e : reflect (reflect s) = s := by simp [reflect]
    rw [e] at h2
    exact hΛs ((hiff s).mpr h2)
  set Q : Finset ℂ := {s, reflect s} with hQdef
  have hZQ : Disjoint Z Q := by
    rw [Finset.disjoint_right]
    intro w hw hwZ
    have hz := (hiff w).mpr ((hZmem w).mp hwZ).1
    simp only [hQdef, Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl
    exacts [hΛs hz, hΛ' hz]
  have hsint : Rectangle (zc R) (wc R) ∈ 𝓝 s := by
    rw [hint]
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  have hs'int : Rectangle (zc R) (wc R) ∈ 𝓝 (reflect s) := by
    rw [hint]
    have e1 : (reflect s).re = 1 - s.re := by simp [reflect]
    have e2 : (reflect s).im = s.im := by simp [reflect]
    rw [e1, e2]
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  have hQint : ∀ w ∈ Q, Rectangle (zc R) (wc R) ∈ 𝓝 w := by
    intro w hw
    simp only [hQdef, Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl
    exacts [hsint, hs'int]
  have hf : AnalyticOnNhd ℂ (completedLSym χ) (Rectangle (zc R) (wc R)) := fun p _ =>
    (differentiable_completedLSym hχ1).analyticAt p
  have hg : ∀ p ∈ Rectangle (zc R) (wc R) \ (Q : Set ℂ), AnalyticAt ℂ (wt s) p := by
    rintro p ⟨_, hpQ⟩
    simp only [hQdef, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff, not_or] at hpQ
    have hopen : IsOpen (({s, reflect s} : Set ℂ)ᶜ) := (Set.toFinite _).isClosed.isOpen_compl
    apply DifferentiableOn.analyticAt (s := (({s, reflect s} : Set ℂ)ᶜ))
    · intro w hw
      simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hw
      have h1 : s - w ≠ 0 := sub_ne_zero.mpr (Ne.symm hw.1)
      have h2 : reflect s - w ≠ 0 := sub_ne_zero.mpr (Ne.symm hw.2)
      apply DifferentiableAt.differentiableWithinAt
      show DifferentiableAt ℂ (fun w => 1 / (s - w) - 1 / (reflect s - w)) w
      fun_prop (disch := assumption)
    · exact hopen.mem_nhds (by simp [hpQ.1, hpQ.2])
  have hborder : ∀ p ∈ RectangleBorder (zc R) (wc R), completedLSym χ p ≠ 0 := by
    intro p hp h0
    have hnz := (hiff p).mp h0
    simp only [RectangleBorder, Set.mem_union, Complex.mem_reProdIm, Set.mem_singleton_iff,
      zc_re, zc_im, wc_re, wc_im] at hp
    rcases hp with ((⟨_, h'⟩ | ⟨h', _⟩) | ⟨_, h'⟩) | ⟨h', _⟩
    · exact hnoZ p (Or.inr h') h0
    · linarith [hnz.2.1]
    · exact hnoZ p (Or.inl h') h0
    · linarith [hnz.2.2]
  have hZchar : ∀ p ∈ Rectangle (zc R) (wc R), completedLSym χ p = 0 ↔ p ∈ Z := by
    intro p hp
    rw [hZmem, hiff]
    obtain ⟨⟨hr1, hr2⟩, ⟨hi1, hi2⟩⟩ := (hmem p).mp hp
    constructor
    · intro hnz
      refine ⟨hnz, lt_of_le_of_ne hi1 (fun h => ?_), lt_of_le_of_ne hi2 (fun h => ?_)⟩
      · exact hnoZ p (Or.inr h.symm) ((hiff p).mpr hnz)
      · exact hnoZ p (Or.inl h) ((hiff p).mpr hnz)
    · exact fun h => h.1
  have hZsub : (Z : Set ℂ) ⊆ Rectangle (zc R) (wc R) := by
    intro ρ hρ
    rw [Finset.mem_coe, hZmem] at hρ
    obtain ⟨h1, h2, h3⟩ := hρ
    exact (hmem ρ).mpr ⟨⟨by linarith [h1.2.1], by linarith [h1.2.2]⟩, h2.le, h3.le⟩
  -- principal parts of the weight: −1/(w − s) at s, +1/(w − s′) at s′
  set r : ℂ → ℂ := fun w => if w = s then -1 else 1 with hrdef
  have hr1 : r s = -1 := by simp [hrdef]
  have hr2 : r (reflect s) = 1 := by simp [hrdef, hsr.symm]
  have hnear : ∀ w ∈ Q, (wt s - fun z => r w / (z - w)) =O[𝓝[≠] w] (1 : ℂ → ℂ) := by
    intro w hw
    simp only [hQdef, Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with h | h
    · subst h
      have hne : reflect w - w ≠ 0 := sub_ne_zero.mpr (Ne.symm hsr)
      have hc : ContinuousAt (fun z => -(1 / (reflect w - z))) w := by
        have h1 : ContinuousAt (fun z : ℂ => reflect w - z) w := by fun_prop
        exact (continuousAt_const.div h1 hne).neg
      have hO : (fun z => -(1 / (reflect w - z))) =O[𝓝[≠] w] (1 : ℂ → ℂ) :=
        (hc.tendsto.mono_left nhdsWithin_le_nhds).isBigO_one ℂ
      refine hO.congr' ?_ EventuallyEq.rfl
      have hev : ∀ᶠ z in 𝓝 w, reflect w - z ≠ 0 :=
        (continuous_const.sub continuous_id).continuousAt.eventually_ne hne
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hev] with z hz hz2
      have hwq : z - w ≠ 0 := sub_ne_zero.mpr hz
      have hqw : w - z ≠ 0 := sub_ne_zero.mpr (Ne.symm hz)
      simp only [Pi.sub_apply, wt, hr1]
      field_simp
      ring
    · subst h
      have hne : s - reflect s ≠ 0 := sub_ne_zero.mpr hsr
      have hc : ContinuousAt (fun z => 1 / (s - z)) (reflect s) := by
        have h1 : ContinuousAt (fun z : ℂ => s - z) (reflect s) := by fun_prop
        exact continuousAt_const.div h1 hne
      have hO : (fun z => 1 / (s - z)) =O[𝓝[≠] (reflect s)] (1 : ℂ → ℂ) :=
        (hc.tendsto.mono_left nhdsWithin_le_nhds).isBigO_one ℂ
      refine hO.congr' ?_ EventuallyEq.rfl
      have hev : ∀ᶠ z in 𝓝 (reflect s), s - z ≠ 0 :=
        (continuous_const.sub continuous_id).continuousAt.eventually_ne hne
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hev] with z hz hz2
      have hwq : z - reflect s ≠ 0 := sub_ne_zero.mpr hz
      have hqw : reflect s - z ≠ 0 := sub_ne_zero.mpr (Ne.symm hz)
      simp only [Pi.sub_apply, wt, hr2]
      field_simp
      ring
  have key := rectangleIntegral'_mul_logDeriv_weightPoles hre him Z Q hZQ hQint hf hg hborder
    hZchar hZsub r hnear
  rw [key]
  have hZsum : ∑ ρ ∈ Z, (analyticOrderNatAt (completedLSym χ) ρ : ℂ) * wt s ρ
      = ∑ ρ ∈ Z, (zeroMultL χ ρ : ℂ) * wt s ρ :=
    Finset.sum_congr rfl (fun ρ hρ => by
      rw [analyticOrderNatAt_completedLSym hq hχ1 ((hZmem ρ).mp hρ).1.2.1])
  have hQsum : ∑ w ∈ Q, r w * logDeriv (completedLSym χ) w
      = -logDeriv (completedLSym χ) s + logDeriv (completedLSym χ) (reflect s) := by
    rw [hQdef, Finset.sum_insert (by simpa using hsr), Finset.sum_singleton, hr1, hr2]
    ring
  rw [hZsum, hQsum]
  ring

end LeanClassics.IdonealL1
