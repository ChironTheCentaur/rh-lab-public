/-
Bounded gaps between zeta zeros (a classical consequence of Riemann–von Mangoldt): there is H such
that for all large T the window T < Im ρ ≤ T + H contains a zero of ζ in the critical strip.

From N(T) = F(T) + O(log T): N(T+H) − N(T) ≥ (H/2π)(log(T/2π) − 1) − C(log(T+H) + log T) > 0 once
H = 2π(3C + 1) and T is large.
-/
import LeanClassics.Corollaries

open Filter
open Zeta23

noncomputable section

namespace LeanClassics.RvM

lemma F_add_sub_ge {T H : ℝ} (hT : 0 < T) (hH : 0 ≤ H) :
    H / (2 * Real.pi) * (Real.log (T / (2 * Real.pi)) - 1) ≤ F (T + H) - F T := by
  have hπ : 0 < 2 * Real.pi := by positivity
  have hlog : Real.log (T / (2 * Real.pi)) ≤ Real.log ((T + H) / (2 * Real.pi)) :=
    Real.log_le_log (by positivity) (by gcongr; linarith)
  have hTH : 0 ≤ (T + H) / (2 * Real.pi) := by positivity
  have := mul_le_mul_of_nonneg_left (sub_le_sub_right hlog 1) hTH
  unfold F
  have e : H / (2 * Real.pi) * (Real.log (T / (2 * Real.pi)) - 1)
      = (T + H) / (2 * Real.pi) * (Real.log (T / (2 * Real.pi)) - 1)
        - T / (2 * Real.pi) * (Real.log (T / (2 * Real.pi)) - 1) := by ring
  rw [e]; linarith

/-- **Bounded gaps.** For some H and all large T there is a zero ρ of ζ with 0 < Re ρ < 1 and
T < Im ρ ≤ T + H. -/
theorem riemannZeta_zero_in_window : ∃ H T₀ : ℝ, 0 < H ∧ ∀ T ≥ T₀, ∃ ρ : ℂ,
    riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ T < ρ.im ∧ ρ.im ≤ T + H := by
  obtain ⟨C₀, T₁, hC⟩ := Ncount_zero_sub_F
  set C : ℝ := |C₀| with hCdef
  have hC0 : 0 ≤ C := abs_nonneg _
  set c₀ : ℝ := Real.log (2 * Real.pi) + 1 with hc₀
  set H : ℝ := 2 * Real.pi * (3 * C + 1) with hHdef
  have hH : 0 < H := by positivity
  set L : ℝ := ((3 * C + 1) * |c₀| + C * Real.log 2) / (C + 1) + 1 with hL
  refine ⟨H, max (max T₁ (H + 1)) (Real.exp L), hH, fun T hT => ?_⟩
  have hT1 : T₁ ≤ T := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hT
  have hTH : H + 1 ≤ T := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hT
  have hTL : Real.exp L ≤ T := le_trans (le_max_right _ _) hT
  have hTpos : 0 < T := by linarith
  have hlogT : L ≤ Real.log T := by
    rw [← Real.log_exp L]; exact Real.log_le_log (Real.exp_pos _) hTL
  have hlog0 : 0 ≤ Real.log T := Real.log_nonneg (by linarith)
  -- |N − F| ≤ C log at T and T + H
  have hb : ∀ X ≥ T₁, 1 ≤ X → |(Ncount 0 X : ℝ) - F X| ≤ C * Real.log X := by
    intro X hX hX1
    exact (hC X hX).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.log_nonneg hX1))
  have h1 := hb T hT1 (by linarith)
  have h2 := hb (T + H) (by linarith) (by linarith)
  have hlogTH : Real.log (T + H) ≤ Real.log 2 + Real.log T := by
    rw [← Real.log_mul (by norm_num) hTpos.ne']
    exact Real.log_le_log (by linarith) (by linarith)
  have hF := F_add_sub_ge hTpos hH.le
  have hlogdiv : Real.log (T / (2 * Real.pi)) = Real.log T - Real.log (2 * Real.pi) :=
    Real.log_div hTpos.ne' (by positivity)
  rw [hlogdiv] at hF
  have hHF : H / (2 * Real.pi) = 3 * C + 1 := by
    rw [hHdef]; field_simp
  rw [hHF] at hF
  -- key inequality: (3C+1)(log T − c₀) > C(log(T+H) + log T)
  have hc₀abs : c₀ ≤ |c₀| := le_abs_self _
  have hkey : C * Real.log (T + H) + C * Real.log T < (3 * C + 1) * (Real.log T - c₀) := by
    have hC1 : 0 < C + 1 := by linarith
    have hLmul : ((3 * C + 1) * |c₀| + C * Real.log 2) < (C + 1) * Real.log T := by
      have : (C + 1) * L ≤ (C + 1) * Real.log T := mul_le_mul_of_nonneg_left hlogT hC1.le
      have hL' : (C + 1) * L = ((3 * C + 1) * |c₀| + C * Real.log 2) + (C + 1) := by
        rw [hL]; field_simp
      linarith
    have e1 : C * Real.log (T + H) ≤ C * (Real.log 2 + Real.log T) :=
      mul_le_mul_of_nonneg_left hlogTH hC0
    have e2 : (3 * C + 1) * c₀ ≤ (3 * C + 1) * |c₀| :=
      mul_le_mul_of_nonneg_left hc₀abs (by linarith)
    nlinarith
  have hpos : (0 : ℝ) < (Ncount T (T + H) : ℝ) := by
    have hadd : (Ncount 0 (T + H) : ℝ) = (Ncount 0 T : ℝ) + (Ncount T (T + H) : ℝ) := by
      rw [Ncount_add (a := 0) (b := T) (c := T + H) (by linarith) (by linarith)]; push_cast; ring
    have a1 := (abs_le.mp h1).1
    have a2 := (abs_le.mp h2).1
    have a1' := (abs_le.mp h1).2
    rw [hc₀] at hkey
    linarith
  have hne : (zerosIn T (T + H)).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have : Ncount T (T + H) = 0 := by unfold Ncount; rw [hemp]; simp
    rw [this] at hpos; simp at hpos
  obtain ⟨ρ, ⟨hz, h0, h1'⟩, hlo, hhi⟩ := hne
  exact ⟨ρ, hz, h0, h1', hlo, hhi⟩

end LeanClassics.RvM
