/-
**Two new rows for the master theorem: the ε-free (sharp) ψ and θ bounds.** For every real b,
Θ ≤ b ⇔ ψ(x) − x = O(x^b log² x) ⇔ θ(x) − x = O(x^b log² x) (classically Ingham, *The Distribution of Prime
Numbers*, Thm 30, as usually quoted; the theorem number is recalled, not re-read). UNIFY.md §7.1 listed the sharp ψ
form as "not in Lean"; ⇒ is `PsiSharpB.psi_sub_isBigO_of_zeroFreeRight` / `PrimeGapsB.theta_sub_isBigO_of_zeroFreeRight`,
⇐ is the b + ε row (`UnifyPsi`) because log² x = O(x^ε).

`master_tfae_sharp b` is the 32-way statement: the thirty rows of `UnifyMaster.master_tfae_full b`
(`UnifyLiu.masterRows b`) followed by the two sharp rows. Nothing here is new mathematics.
-/
import LeanClassics.UnifyLiu

open Real Filter Asymptotics
open LeanClassics.SBMGen

noncomputable section

namespace LeanClassics.UnifySharp

/-- x^b log² x = O(x^{b+ε}) for ε > 0. -/
lemma rpow_mul_log_sq_isBigO (b : ℝ) {ε : ℝ} (hε : 0 < ε) :
    (fun x : ℝ => x ^ b * Real.log x ^ 2) =O[atTop] fun x : ℝ => x ^ (b + ε) := by
  have hlog : (fun x : ℝ => Real.log x ^ 2) =O[atTop] fun x : ℝ => x ^ ε := by
    refine (isLittleO_log_rpow_rpow_atTop (2 : ℝ) hε).isBigO.congr' ?_ EventuallyEq.rfl
    filter_upwards with x
    exact_mod_cast Real.rpow_natCast (Real.log x) 2
  refine ((isBigO_refl (fun x : ℝ => x ^ b) atTop).mul hlog).congr' EventuallyEq.rfl ?_
  filter_upwards [eventually_gt_atTop 0] with x hx
  rw [Real.rpow_add hx]

/-- **Θ ≤ b ⇔ ψ(x) − x = O(x^b log² x).** -/
theorem zeroFreeRight_iff_psi_sharp (b : ℝ) :
    ZeroFreeRight b ↔ (fun x : ℝ => Chebyshev.psi x - x) =O[atTop] fun x : ℝ => x ^ b * Real.log x ^ 2 :=
  ⟨PsiSharpB.psi_sub_isBigO_of_zeroFreeRight, fun h =>
    (UnifyPsi.zeroFreeRight_iff_psi_bound b).2 fun _ hε => h.trans (rpow_mul_log_sq_isBigO b hε)⟩

/-- **Θ ≤ b ⇔ θ(x) − x = O(x^b log² x).** -/
theorem zeroFreeRight_iff_theta_sharp (b : ℝ) :
    ZeroFreeRight b ↔ (fun x : ℝ => Chebyshev.theta x - x) =O[atTop] fun x : ℝ => x ^ b * Real.log x ^ 2 :=
  ⟨PrimeGapsB.theta_sub_isBigO_of_zeroFreeRight, fun h =>
    (UnifyPsi.zeroFreeRight_iff_theta_bound b).2 fun _ hε => h.trans (rpow_mul_log_sq_isBigO b hε)⟩

/-- **The 32-way master statement**: the thirty rows of `master_tfae_full b`, then the sharp ψ and θ rows. -/
theorem master_tfae_sharp (b : ℝ) : List.TFAE (UnifyLiu.masterRows b ++
    [(fun x : ℝ => Chebyshev.psi x - x) =O[atTop] fun x : ℝ => x ^ b * Real.log x ^ 2,
     (fun x : ℝ => Chebyshev.theta x - x) =O[atTop] fun x : ℝ => x ^ b * Real.log x ^ 2]) := by
  -- `List.TFAE` unfolded (the same definition on both Mathlibs this file is built against;
  -- `List.tfae_of_forall`'s argument order differs between them).
  suffices key : ∀ p ∈ UnifyLiu.masterRows b ++
      [(fun x : ℝ => Chebyshev.psi x - x) =O[atTop] fun x : ℝ => x ^ b * Real.log x ^ 2,
       (fun x : ℝ => Chebyshev.theta x - x) =O[atTop] fun x : ℝ => x ^ b * Real.log x ^ 2], p ↔ ZeroFreeRight b from
    fun p hp q hq => (key p hp).trans (key q hq).symm
  intro p hp
  rcases List.mem_append.1 hp with h | h
  · exact UnifyLiu.master_tfae_rows b p h (ZeroFreeRight b) List.mem_cons_self
  · rcases List.mem_cons.1 h with h | h
    all_goals try rw [List.mem_singleton] at h
    all_goals subst h
    · exact (zeroFreeRight_iff_psi_sharp b).symm
    · exact (zeroFreeRight_iff_theta_sharp b).symm

/-- The new list has 32 rows. -/
theorem master_sharp_length (b : ℝ) : (UnifyLiu.masterRows b ++
    [(fun x : ℝ => Chebyshev.psi x - x) =O[atTop] fun x : ℝ => x ^ b * Real.log x ^ 2,
     (fun x : ℝ => Chebyshev.theta x - x) =O[atTop] fun x : ℝ => x ^ b * Real.log x ^ 2]).length = 32 := rfl

end LeanClassics.UnifySharp
