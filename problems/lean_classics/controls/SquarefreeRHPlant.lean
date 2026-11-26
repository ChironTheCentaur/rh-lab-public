import LeanClassics.SquarefreeRH
-- Run: lake env lean controls/SquarefreeRHPlant.lean ; it MUST fail.
-- control: the exponent 2/5 + ε of `card_squarefree_sub_le_of_RH` replaced by 1/3 + ε everywhere,
-- with the proof copied verbatim (the y ≈ N^{2/5} balance cannot give 1/3).
open Real Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius
noncomputable section
namespace LeanClassics.SquarefreeRH
open LeanClassics.SquarefreeCount
/-- **Under RH, the squarefree numbers up to `N` number `6N/π² + O(N^{2/5+ε})`** for every `ε > 0`:
there is `C` with `|#{1 ≤ n ≤ N : n squarefree} − 6N/π²| ≤ C N^{2/5+ε}` for all `N ≥ 1`. -/
theorem plant_card_squarefree_sub_le_of_RH_third (hRH : RiemannHypothesis) :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ N : ℕ, 1 ≤ N →
      |((((Ioc 0 N).filter Squarefree).card : ℕ) : ℝ) - 6 * N / π ^ 2| ≤
        C * (N : ℝ) ^ ((1 : ℝ) / 3 + ε) := by
  intro ε hε
  set ε' : ℝ := min ε (1 / 2) with hε'def
  have hε' : 0 < ε' := lt_min hε (by norm_num)
  have hε'1 : ε' ≤ 1 / 2 := min_le_right _ _
  have hε'ε : ε' ≤ ε := min_le_left _ _
  obtain ⟨C, hC, hM⟩ := exists_mert_le hRH hε'
  set a : ℝ := 1 / 2 + ε' with hadef
  have ha0 : 0 < a := by positivity
  have ha1 : a ≤ 1 := by linarith
  refine ⟨1 + 24 * C, fun N hN => ?_⟩
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := by linarith
  set x : ℝ := (N : ℝ) ^ ((2 : ℝ) / 5) with hxdef
  set y : ℕ := ⌊x⌋₊ with hydef
  have hx1 : 1 ≤ x := Real.one_le_rpow hN1 (by norm_num)
  have hy1 : 1 ≤ y := Nat.le_floor (by simpa using hx1)
  have hyr : (1 : ℝ) ≤ y := by exact_mod_cast hy1
  have hyx : (y : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hxy : x ≤ 2 * y := by have := Nat.lt_floor_add_one x; linarith
  have hyR : y ≤ Nat.sqrt N := by
    rw [Nat.le_sqrt]
    have hxx : x * x = (N : ℝ) ^ ((4 : ℝ) / 5) := by
      rw [hxdef, ← Real.rpow_add hN0]; norm_num
    have h45 : (N : ℝ) ^ ((4 : ℝ) / 5) ≤ N := by
      have := Real.rpow_le_rpow_of_exponent_le hN1 (show (4 : ℝ) / 5 ≤ 1 by norm_num)
      simpa using this
    have : (y : ℝ) * y ≤ N := by nlinarith
    exact_mod_cast this
  -- the count as `∑_{d ≤ √N} μ(d) ⌊N/d²⌋`, split at `y`
  have hcZ : ((((Ioc 0 N).filter Squarefree).card : ℕ) : ℤ) =
      ∑ d ∈ Ioc 0 (Nat.sqrt N), (μ d : ℤ) * ((N / (d * d) : ℕ) : ℤ) := by
    rw [← sum_moebius_sq_eq, sum_congr rfl (fun n _ => moebius_sq), sum_boole]
  have hc : ((((Ioc 0 N).filter Squarefree).card : ℕ) : ℝ) =
      ∑ d ∈ Ioc 0 (Nat.sqrt N), (μ d : ℝ) * ((N / (d * d) : ℕ) : ℝ) := by
    have := congrArg (fun z : ℤ => (z : ℝ)) hcZ
    push_cast at this
    exact this
  have hsplit := sum_Ioc_consecutive (fun d => (μ d : ℝ) * ((N / (d * d) : ℕ) : ℝ))
    (Nat.zero_le y) hyR
  set A := ∑ d ∈ Ioc 0 y, (μ d : ℝ) * ((N / (d * d) : ℕ) : ℝ)
  set B := ∑ d ∈ Ioc y (Nat.sqrt N), (μ d : ℝ) * ((N / (d * d) : ℕ) : ℝ)
  set S := ∑ d ∈ Ioc 0 y, (μ d : ℝ) / (d : ℝ) ^ 2
  set Y := (y : ℝ) ^ (a - 2)
  have E1 : |(N : ℝ) * S - A| ≤ y := by
    have := abs_floor_sum_le N (Ioc 0 y) fun d hd => (mem_Ioc.1 hd).1
    simpa using this
  have E2 : |6 / π ^ 2 - S| ≤ 3 * C * Y := abs_tail_le hC ha0 ha1 hM hy1
  have E3 : |B| ≤ 3 * C * N * Y := abs_sum_Ioc_le hC ha0 ha1 hM N hy1
  have hmain : |((((Ioc 0 N).filter Squarefree).card : ℕ) : ℝ) - 6 * N / π ^ 2| ≤ y + 6 * C * N * Y := by
    rw [hc, ← hsplit]
    have e : A + B - 6 * N / π ^ 2 = -((N : ℝ) * S - A) - N * (6 / π ^ 2 - S) + B := by ring
    rw [e]
    have h2 : |(N : ℝ) * (6 / π ^ 2 - S)| ≤ N * (3 * C * Y) := by
      rw [abs_mul, abs_of_nonneg hN0.le]; exact mul_le_mul_of_nonneg_left E2 hN0.le
    calc |-((N : ℝ) * S - A) - N * (6 / π ^ 2 - S) + B|
        ≤ |(N : ℝ) * S - A| + |(N : ℝ) * (6 / π ^ 2 - S)| + |B| := by
          refine (abs_add_le _ _).trans ?_
          gcongr
          refine (abs_sub _ _).trans ?_
          rw [abs_neg]
      _ ≤ y + N * (3 * C * Y) + 3 * C * N * Y := by gcongr
      _ = y + 6 * C * N * Y := by ring
  -- `y ≤ N^{2/5+ε}` and `N y^{a−2} ≤ 4 N^{2/5+ε}`
  have hexp : (N : ℝ) ^ ((2 : ℝ) / 5) ≤ (N : ℝ) ^ ((1 : ℝ) / 3 + ε) :=
    Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
  have hYle : Y ≤ 4 * x ^ (a - 2) := by
    have hx2 : 0 < x / 2 := by linarith
    have h1 : Y ≤ (x / 2) ^ (a - 2) :=
      Real.rpow_le_rpow_of_nonpos hx2 (by linarith) (by linarith)
    have h2 : (x / 2) ^ (a - 2) = x ^ (a - 2) * (2 : ℝ) ^ (2 - a) := by
      rw [Real.div_rpow (by linarith) (by norm_num), div_eq_mul_inv, ← Real.rpow_neg (by norm_num),
        neg_sub]
    have h3 : (2 : ℝ) ^ (2 - a) ≤ 4 := by
      have := Real.rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ 2 by norm_num)
        (show 2 - a ≤ 2 by linarith)
      norm_num at this ⊢; exact this
    have hxa : 0 ≤ x ^ (a - 2) := by positivity
    rw [h2] at h1
    nlinarith
  have hNx : (N : ℝ) * x ^ (a - 2) ≤ (N : ℝ) ^ ((1 : ℝ) / 3 + ε) := by
    have e : (N : ℝ) * x ^ (a - 2) = (N : ℝ) ^ ((2 : ℝ) / 5 + 2 / 5 * ε') := by
      rw [hxdef, ← Real.rpow_mul hN0.le, ← Real.rpow_one_add' hN0.le (by
        rw [hadef]; nlinarith)]
      congr 1; rw [hadef]; ring
    rw [e]
    exact Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
  have hNpos : 0 ≤ (N : ℝ) ^ ((1 : ℝ) / 3 + ε) := by positivity
  calc |((((Ioc 0 N).filter Squarefree).card : ℕ) : ℝ) - 6 * N / π ^ 2|
      ≤ y + 6 * C * N * Y := hmain
    _ ≤ (N : ℝ) ^ ((1 : ℝ) / 3 + ε) + 6 * C * (4 * (N : ℝ) ^ ((1 : ℝ) / 3 + ε)) := by
        have h1 : (y : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 3 + ε) := hyx.trans hexp
        have h2 : (N : ℝ) * Y ≤ 4 * (N : ℝ) ^ ((1 : ℝ) / 3 + ε) := by
          calc (N : ℝ) * Y ≤ N * (4 * x ^ (a - 2)) := mul_le_mul_of_nonneg_left hYle hN0.le
            _ = 4 * (N * x ^ (a - 2)) := by ring
            _ ≤ 4 * (N : ℝ) ^ ((1 : ℝ) / 3 + ε) := by linarith
        have : 6 * C * N * Y = 6 * C * (N * Y) := by ring
        rw [this]
        gcongr
    _ = (1 + 24 * C) * (N : ℝ) ^ ((1 : ℝ) / 3 + ε) := by ring

end LeanClassics.SquarefreeRH
