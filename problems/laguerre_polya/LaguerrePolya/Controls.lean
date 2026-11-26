import LaguerrePolya.Flow

/-!
# Proved sanity controls

The definitions bite: `1 − z²` is in the Laguerre–Pólya class and `1 + z²` is not; `X² + 1` is not
real-rooted; `‖1 + z²‖` is not monotone in `|Im z|`. So `IsLaguerrePolya`, `RealRooted` and
`NormMonoIm` are neither empty nor everything.
-/

open Polynomial Complex Filter Set

namespace LaguerrePolya.Controls

/-- A real-rooted polynomial is in the class (constant approximating family). -/
theorem isLaguerrePolya_aeval {p : ℝ[X]} (hp : RealRooted p) : IsLaguerrePolya fun z => aeval z p :=
  ⟨Unit, ⊤, fun _ => p, inferInstance, fun _ => hp, fun _u hu _x _ =>
    ⟨univ, univ_mem, Eventually.of_forall fun _ _ _ => refl_mem_uniformity hu⟩⟩

theorem isLaguerrePolya_one_sub_sq : IsLaguerrePolya fun z : ℂ => 1 - z ^ 2 := by
  have h := isLaguerrePolya_aeval (realRooted_one_sub_C_mul_X_sq (b := 1) one_pos)
  simpa using h

theorem not_isLaguerrePolya_one_add_sq : ¬ IsLaguerrePolya fun z : ℂ => 1 + z ^ 2 := by
  intro h
  have := h.im_eq_zero ⟨0, by norm_num⟩ (w₀ := I) (by simp)
  simp at this

theorem not_realRooted_X_sq_add_one : ¬ RealRooted (X ^ 2 + 1 : ℝ[X]) := by
  rintro (h | h)
  · have := congrArg (Polynomial.eval 0) h
    simp at this
  · have := h I (by simp)
    simp at this

theorem not_normMonoIm_one_add_sq : ¬ NormMonoIm fun z : ℂ => 1 + z ^ 2 := by
  intro h
  have := h 0 0 1 (by norm_num)
  norm_num at this

end LaguerrePolya.Controls
