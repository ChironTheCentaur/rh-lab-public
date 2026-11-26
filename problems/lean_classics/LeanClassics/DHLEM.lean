import LeanClassics.DHEMShift
import LeanClassics.DavenportHeilbronn

/-!
# `L(s, ψ)` for a nontrivial character mod 5 by Euler–Maclaurin, on `−4 < Re s`

`LEM ψ M s = ∑_{n < 5M} ψ(n) n^(−s) + ∑_{j mod 5} ψ(j) · shTail s j M`, where `shTail s a M` is the order-5
Euler–Maclaurin closed form of `∑_{m ≥ M} (5m + a)^(−s)` (`LeanClassics/DHEMShift.lean`).

* `LFunction_eq_LEM_of_one_lt` : `LFunction ψ s = LEM ψ M s` for `1 < Re s` (residue-class split of the Dirichlet series).
* `LFunction_eq_LEM` : the same on `−4 < Re s`, `s ≠ 1`, by the identity theorem.
* `dh_eq_LEM` : the Davenport–Heilbronn function `dh = c L(·, χ) + c̄ L(·, χ⁻¹)` in the same closed form.
* `sum_char_eq_zero`, `pole_numerator_at_one` : `∑_j ψ(j) = 0`, so the `1/(s−1)` terms of `LEM` have numerator
  `∑_j ψ(j) (5M+j)^(1−s)`, which vanishes at `s = 1` (the singularity of `LEM` there is removable).
-/

open Complex Set Filter Topology
open LeanClassics.DavenportHeilbronn.EM

namespace LeanClassics.DavenportHeilbronn

/-- `∑_{j mod 5} ψ(j) = 0` for a nontrivial `ψ`: this is what cancels the pole of the tails at `s = 1`. -/
theorem sum_char_eq_zero {ψ : DirichletCharacter ℂ 5} (hψ : ψ ≠ 1) : ∑ j : ZMod 5, ψ j = 0 :=
  ψ.sum_eq_zero_of_ne_one hψ

/-- The numerator of the `1/(s−1)` part of `LEM` vanishes at `s = 1`. -/
theorem pole_numerator_at_one {ψ : DirichletCharacter ℂ 5} (hψ : ψ ≠ 1) (M : ℕ) :
    ∑ j : ZMod 5, ψ j * ((5 * M + (j.val : ℝ) : ℝ) : ℂ) ^ (1 - (1 : ℂ)) = 0 := by
  simp [sum_char_eq_zero hψ]

/-- The finite part `∑_{n < 5M} ψ(n) n^(−s)`. -/
noncomputable def lemFinite (ψ : DirichletCharacter ℂ 5) (M : ℕ) (s : ℂ) : ℂ :=
  ∑ n ∈ Finset.range (5 * M), ψ n * (n : ℂ) ^ (-s)

/-- The Euler–Maclaurin closed form of `L(s, ψ)`. -/
noncomputable def LEM (ψ : DirichletCharacter ℂ 5) (M : ℕ) (s : ℂ) : ℂ :=
  lemFinite ψ M s + ∑ j : ZMod 5, ψ j * shTail s (j.val : ℝ) M

lemma sum_range_five_mul (f : ℕ → ℂ) (M : ℕ) :
    ∑ n ∈ Finset.range (5 * M), f n = ∑ j : ZMod 5, ∑ m ∈ Finset.range M, f (j.val + 5 * m) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [show 5 * (M + 1) = 5 * M + 1 + 1 + 1 + 1 + 1 by ring]
    simp only [Finset.sum_range_succ, ih, Finset.sum_add_distrib]
    rw [show (∑ j : ZMod 5, f (j.val + 5 * M)) =
        f (0 + 5 * M) + f (1 + 5 * M) + f (2 + 5 * M) + f (3 + 5 * M) + f (4 + 5 * M) from
      Fin.sum_univ_five (fun j : Fin 5 => f (j.val + 5 * M))]
    simp only [add_comm _ (5 * M), add_zero]
    ring

private lemma natCast_residue (j : ZMod 5) (m : ℕ) : ((j.val + 5 * m : ℕ) : ZMod 5) = j := by
  have h5 : (5 : ZMod 5) = 0 := rfl
  push_cast
  simp [h5]

/-- **`L(s, ψ) = LEM ψ M s` on `1 < Re s`.** -/
theorem LFunction_eq_LEM_of_one_lt (ψ : DirichletCharacter ℂ 5) {M : ℕ} (hM : 1 ≤ M) {s : ℂ}
    (hs : 1 < s.re) : DirichletCharacter.LFunction ψ s = LEM ψ M s := by
  have hs0 : s ≠ 0 := by intro h; rw [h] at hs; simp at hs; linarith
  have hterm : ∀ n : ℕ, LSeries.term (fun n => ψ n) s n = ψ n * (n : ℂ) ^ (-s) := by
    intro n
    rw [LSeries.term_of_ne_zero' hs0, cpow_neg, div_eq_mul_inv]
  have hsum : Summable (fun n : ℕ => ψ n * (n : ℂ) ^ (-s)) :=
    (ZMod.LSeriesSummable_of_one_lt_re ψ hs).congr hterm
  rw [DirichletCharacter.LFunction_eq_LSeries ψ hs, LSeries]
  simp_rw [hterm]
  rw [Nat.sumByResidueClasses hsum 5]
  have hj : ∀ j : ZMod 5, ∑' m, ψ ((j.val + 5 * m : ℕ) : ZMod 5) * ((j.val + 5 * m : ℕ) : ℂ) ^ (-s)
      = (∑ m ∈ Finset.range M, ψ ((j.val + 5 * m : ℕ) : ZMod 5) * ((j.val + 5 * m : ℕ) : ℂ) ^ (-s))
        + ψ j * shTail s (j.val : ℝ) M := by
    intro j
    have hinj : Function.Injective (fun m : ℕ => j.val + 5 * m) := by
      intro m m' h; simp only at h; omega
    have hsj := hsum.comp_injective hinj
    have hsplit := hsj.sum_add_tsum_nat_add M
    simp only [Function.comp_apply] at hsplit
    rw [← hsplit]
    congr 1
    rw [← em_shift_tail hs (Nat.cast_nonneg j.val) hM, ← tsum_mul_left]
    congr 1; funext m
    rw [natCast_residue]
    congr 1
    simp only [shF, shCoeff, one_mul, Nat.cast_zero, sub_zero]
    congr 1
    push_cast; ring
  rw [Finset.sum_congr rfl (fun j _ => hj j), Finset.sum_add_distrib, LEM, lemFinite,
    sum_range_five_mul (fun n => ψ n * (n : ℂ) ^ (-s)) M]

/-! ## Analytic continuation -/

/-- The slit half-plane `{−4 < Re s} \ {1}`. -/
def lemDomain : Set ℂ := {s : ℂ | -4 < s.re} \ {1}

lemma isOpen_lemDomain : IsOpen lemDomain :=
  (isOpen_lt continuous_const Complex.continuous_re).sdiff isClosed_singleton

lemma isPreconnected_lemDomain : IsPreconnected lemDomain := by
  set H : Set ℂ := {s : ℂ | -4 < s.re} with hH
  have hHconv : Convex ℝ H := convex_halfSpace_re_gt (-4)
  set U₁ : Set ℂ := H ∩ {s : ℂ | 0 < s.im}
  set U₂ : Set ℂ := H ∩ {s : ℂ | s.im < 0}
  set U₃ : Set ℂ := H ∩ {s : ℂ | s.re < 1}
  set U₄ : Set ℂ := H ∩ {s : ℂ | 1 < s.re}
  have pc₁ : IsPathConnected U₁ :=
    (hHconv.inter (convex_halfSpace_im_gt 0)).isPathConnected ⟨1 + I, by constructor <;> simp [hH] <;> norm_num⟩
  have pc₂ : IsPathConnected U₂ :=
    (hHconv.inter (convex_halfSpace_im_lt 0)).isPathConnected ⟨1 - I, by constructor <;> simp [hH] <;> norm_num⟩
  have pc₃ : IsPathConnected U₃ :=
    (hHconv.inter (convex_halfSpace_re_lt 1)).isPathConnected ⟨0, by constructor <;> simp [hH] <;> norm_num⟩
  have pc₄ : IsPathConnected U₄ :=
    (hHconv.inter (convex_halfSpace_re_gt 1)).isPathConnected ⟨2, by constructor <;> simp [hH] <;> norm_num⟩
  have g31 : IsPathConnected (U₃ ∪ U₁) :=
    pc₃.union pc₁ ⟨I, by refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> simp [hH]⟩
  have g312 : IsPathConnected ((U₃ ∪ U₁) ∪ U₂) :=
    g31.union pc₂ ⟨-I, by refine ⟨Or.inl ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> simp [hH]⟩
  have g3124 : IsPathConnected (((U₃ ∪ U₁) ∪ U₂) ∪ U₄) :=
    g312.union pc₄ ⟨2 - I, by refine ⟨Or.inr ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> simp [hH] <;> norm_num⟩
  have hcover : ((U₃ ∪ U₁) ∪ U₂) ∪ U₄ = lemDomain := by
    ext z
    simp only [U₁, U₂, U₃, U₄, hH, lemDomain, Set.mem_union, Set.mem_inter_iff, Set.mem_diff,
      Set.mem_singleton_iff, Set.mem_setOf_eq]
    constructor
    · rintro (((⟨hz, h⟩ | ⟨hz, h⟩) | ⟨hz, h⟩) | ⟨hz, h⟩) <;> refine ⟨hz, ?_⟩ <;> rintro rfl <;> simp at h
    · rintro ⟨hz, hz1⟩
      by_cases him : z.im = 0
      · have hre1 : z.re ≠ 1 := by
          intro h; exact hz1 (Complex.ext (by simp [h]) (by simp [him]))
        rcases lt_or_gt_of_ne hre1 with h | h
        · exact Or.inl (Or.inl (Or.inl ⟨hz, h⟩))
        · exact Or.inr ⟨hz, h⟩
      · rcases lt_or_gt_of_ne him with h | h
        · exact Or.inl (Or.inr ⟨hz, h⟩)
        · exact Or.inl (Or.inl (Or.inr ⟨hz, h⟩))
  rw [← hcover]
  exact g3124.isConnected.isPreconnected

private lemma base_ne_zero {a : ℝ} (ha : 0 ≤ a) {M : ℕ} (hM : 1 ≤ M) : ((5 * M + a : ℝ) : ℂ) ≠ 0 := by
  have : (1 : ℝ) ≤ M := by exact_mod_cast hM
  exact_mod_cast (show (5 * M + a : ℝ) ≠ 0 by linarith)

lemma differentiableAt_shF_param {a : ℝ} (ha : 0 ≤ a) {M : ℕ} (hM : 1 ≤ M) (k : ℕ) (s : ℂ) :
    DifferentiableAt ℂ (fun s => shF s a k M) s :=
  (differentiable_shCoeff k s).mul
    ((differentiableAt_id.neg.sub_const _).const_cpow (Or.inl (base_ne_zero ha hM)))

lemma differentiableAt_shTail {s : ℂ} (hs : s ∈ lemDomain) {a : ℝ} (ha : 0 ≤ a) {M : ℕ} (hM : 1 ≤ M) :
    DifferentiableAt ℂ (fun s => shTail s a M) s := by
  have hs1 : s - 1 ≠ 0 := sub_ne_zero.2 hs.2
  have e1 : DifferentiableAt ℂ (fun s : ℂ => ((5 * M + a : ℝ) : ℂ) ^ (1 - s) / (5 * (s - 1))) s :=
    (((differentiableAt_const _).sub differentiableAt_id).const_cpow
      (Or.inl (base_ne_zero ha hM))).div ((differentiableAt_id.sub_const 1).const_mul 5)
      (mul_ne_zero (by norm_num) hs1)
  have e2 : DifferentiableAt ℂ (fun s : ℂ => shF s a 0 M / 2) s :=
    (differentiableAt_shF_param ha hM 0 s).div_const 2
  have e3 : DifferentiableAt ℂ (fun s : ℂ => shF s a 1 M / 12) s :=
    (differentiableAt_shF_param ha hM 1 s).div_const 12
  have e4 : DifferentiableAt ℂ (fun s : ℂ => shF s a 3 M / 720) s :=
    (differentiableAt_shF_param ha hM 3 s).div_const 720
  have e5 : DifferentiableAt ℂ (fun s : ℂ => shRem s a M / 120) s :=
    (differentiableAt_shRem hs.1 ha hM).div_const 120
  exact (((e1.add e2).sub e3).add e4).add e5

lemma differentiableAt_LEM (ψ : DirichletCharacter ℂ 5) {M : ℕ} (hM : 1 ≤ M) {s : ℂ}
    (hs : s ∈ lemDomain) : DifferentiableAt ℂ (LEM ψ M) s := by
  unfold LEM lemFinite
  refine DifferentiableAt.add ?_ ?_
  · refine DifferentiableAt.fun_sum (fun n _ => ?_)
    rcases eq_or_ne n 0 with rfl | hn
    · haveI : Fact (1 < 5) := ⟨by norm_num⟩
      have h0 : ψ ((0 : ℕ) : ZMod 5) = 0 := by
        rw [Nat.cast_zero]; exact MulChar.map_nonunit ψ not_isUnit_zero
      have hfun : (fun s : ℂ => ψ ((0 : ℕ) : ZMod 5) * ((0 : ℕ) : ℂ) ^ (-s)) = fun _ => 0 := by
        funext z; rw [h0, zero_mul]
      rw [hfun]
      exact differentiableAt_const _
    · exact (differentiableAt_const _).mul
        (differentiableAt_id.neg.const_cpow (Or.inl (Nat.cast_ne_zero.2 hn)))
  · exact DifferentiableAt.fun_sum (fun j _ =>
      (differentiableAt_const _).mul (differentiableAt_shTail hs (Nat.cast_nonneg _) hM))

/-- **`L(s, ψ) = LEM ψ M s` on `−4 < Re s`, `s ≠ 1`**, for every nontrivial `ψ` mod 5 and `M ≥ 1`. -/
theorem LFunction_eq_LEM {ψ : DirichletCharacter ℂ 5} (hψ : ψ ≠ 1) {M : ℕ} (hM : 1 ≤ M) {s : ℂ}
    (hs : -4 < s.re) (hs1 : s ≠ 1) : DirichletCharacter.LFunction ψ s = LEM ψ M s := by
  have hL : AnalyticOnNhd ℂ (DirichletCharacter.LFunction ψ) lemDomain :=
    (DirichletCharacter.differentiable_LFunction hψ).differentiableOn.analyticOnNhd isOpen_lemDomain
  have hdo : DifferentiableOn ℂ (LEM ψ M) lemDomain :=
    fun z hz => (differentiableAt_LEM ψ hM hz).differentiableWithinAt
  have hE : AnalyticOnNhd ℂ (LEM ψ M) lemDomain := hdo.analyticOnNhd isOpen_lemDomain
  have h2 : (2 : ℂ) ∈ lemDomain := ⟨by norm_num, by norm_num⟩
  have hev : DirichletCharacter.LFunction ψ =ᶠ[𝓝 2] LEM ψ M := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (show (1 : ℝ) < (2 : ℂ).re by norm_num)] with z hz
    exact LFunction_eq_LEM_of_one_lt ψ hM hz
  exact hL.eqOn_of_preconnected_of_eventuallyEq hE isPreconnected_lemDomain h2 hev ⟨hs, hs1⟩

/-- **The Davenport–Heilbronn function in Euler–Maclaurin closed form**, `−4 < Re s`, `s ≠ 1`. -/
theorem dh_eq_LEM {M : ℕ} (hM : 1 ≤ M) {s : ℂ} (hs : -4 < s.re) (hs1 : s ≠ 1) :
    dh s = c * LEM chi M s + (starRingEnd ℂ) c * LEM chi⁻¹ M s := by
  rw [dh, LFunction_eq_LEM chi_ne_one hM hs hs1, LFunction_eq_LEM (inv_ne_one.2 chi_ne_one) hM hs hs1]

end LeanClassics.DavenportHeilbronn
