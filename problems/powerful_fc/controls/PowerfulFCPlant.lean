import PowerfulFC
/-! PLANTED CONTROL: lines 8, 12, 23, 30, 47, 57, 63, 87, 98, 104, 119, 126, 134, 148, 153, 166, 173, 196, 204, 224 and 231 must fail to compile; the rest (the true restatement) must pass. -/
open Filter Asymptotics Real
open PowerfulNumbersDensity

-- error exponent 1/4 in place of 1/3 (false: the second term B x^{1/3} has B ≠ 0)
theorem plant1 : (fun x : ℝ => (Q x : ℝ) - A * x ^ ((1 : ℝ) / 2)) =O[atTop] fun x => x ^ ((1 : ℝ) / 4) :=
  asymptotic_erdos_szekeres

-- B in place of A
theorem plant2 : (fun x : ℝ => (Q x : ℝ) - B * x ^ ((1 : ℝ) / 2)) =O[atTop] fun x => x ^ ((1 : ℝ) / 3) :=
  asymptotic_erdos_szekeres

theorem true_restated : (fun x : ℝ => (Q x : ℝ) - A * x ^ ((1 : ℝ) / 2)) =O[atTop] fun x => x ^ ((1 : ℝ) / 3) :=
  asymptotic_erdos_szekeres

-- BG0 (lines 23 and 30 must fail): coefficient 2 in place of 3 on z^{1/3}
theorem plant3 {z : ℝ} (hz : 1 ≤ z) :
    |(∑ n ∈ Finset.Icc 1 ⌊z⌋₊, (n : ℝ) ^ (-(2 / 3 : ℝ)))
        - (2 * z ^ ((1 : ℝ) / 3) + (riemannZeta (2 / 3)).re
            - (Int.fract z - 1 / 2) * z ^ (-(2 / 3 : ℝ)))|
      ≤ 4 / 9 * z ^ (-(5 / 3 : ℝ)) :=
  PowerfulFC.ZetaPartial.sum_two_thirds hz

-- BG0: psi term dropped, so only O(z^{-2/3}) holds, not O(z^{-5/3})
theorem plant4 {z : ℝ} (hz : 1 ≤ z) :
    |(∑ n ∈ Finset.Icc 1 ⌊z⌋₊, (n : ℝ) ^ (-(2 / 3 : ℝ)))
        - (3 * z ^ ((1 : ℝ) / 3) + (riemannZeta (2 / 3)).re)|
      ≤ 4 / 9 * z ^ (-(5 / 3 : ℝ)) :=
  PowerfulFC.ZetaPartial.sum_two_thirds hz

theorem true_restated_bg0 {z : ℝ} (hz : 1 ≤ z) :
    |(∑ n ∈ Finset.Icc 1 ⌊z⌋₊, (n : ℝ) ^ (-(2 / 3 : ℝ)))
        - (3 * z ^ ((1 : ℝ) / 3) + (riemannZeta (2 / 3)).re
            - (Int.fract z - 1 / 2) * z ^ (-(2 / 3 : ℝ)))|
      ≤ 4 / 9 * z ^ (-(5 / 3 : ℝ)) :=
  PowerfulFC.ZetaPartial.sum_two_thirds hz

-- BG1 (the three `theorem plantN` lines below that cite BG1 must fail): wrong sign on the a-sum of ψ
open PowerfulFC.BG1 in
theorem plant5 {y : ℝ} (hy : 1 ≤ y) :
    |(S ⌊y⌋₊ : ℝ)
        - ((riemannZeta (3 / 2)).re * √y + (riemannZeta (2 / 3)).re * y ^ ((1 : ℝ) / 3)
          - ∑ b ∈ Finset.Icc 1 ⌊y ^ ((1 : ℝ) / 5)⌋₊, ψ (√(y / (b : ℝ) ^ 3))
          + ∑ a ∈ Finset.Icc 1 ⌊y ^ ((1 : ℝ) / 5)⌋₊, ψ ((y / (a : ℝ) ^ 2) ^ ((1 : ℝ) / 3)))|
      ≤ 2 :=
  abs_S_sub_main_le_two hy

-- BG1: z = w = y^{1/4}, so z³w² ≠ y
open PowerfulFC.BG1 in
theorem plant6 {y : ℝ} (hy : 1 ≤ y) :
    |(S ⌊y⌋₊ : ℝ)
        - ((riemannZeta (3 / 2)).re * √y + (riemannZeta (2 / 3)).re * y ^ ((1 : ℝ) / 3)
          - ∑ b ∈ Finset.Icc 1 ⌊y ^ ((1 : ℝ) / 4)⌋₊, ψ (√(y / (b : ℝ) ^ 3))
          - ∑ a ∈ Finset.Icc 1 ⌊y ^ ((1 : ℝ) / 4)⌋₊, ψ ((y / (a : ℝ) ^ 2) ^ ((1 : ℝ) / 3)))|
      ≤ 2 :=
  abs_S_sub_main_le_two hy

-- BG1: Möbius over fourth powers in place of sixth
open PowerfulFC.BG1 in
theorem plant7 (N : ℕ) :
    (Finset.card {n ∈ Finset.Icc 1 N | n.Powerful} : ℤ) = ∑ d ∈ Finset.Icc 1 N, ArithmeticFunction.moebius d * S (N / d ^ 4) :=
  card_powerful_eq_sum_moebius N

open PowerfulFC.BG1 in
theorem true_restated_bg1 {y : ℝ} (hy : 1 ≤ y) :
    |(S ⌊y⌋₊ : ℝ)
        - ((riemannZeta (3 / 2)).re * √y + (riemannZeta (2 / 3)).re * y ^ ((1 : ℝ) / 3)
          - ∑ b ∈ Finset.Icc 1 ⌊y ^ ((1 : ℝ) / 5)⌋₊, ψ (√(y / (b : ℝ) ^ 3))
          - ∑ a ∈ Finset.Icc 1 ⌊y ^ ((1 : ℝ) / 5)⌋₊, ψ ((y / (a : ℝ) ^ 2) ^ ((1 : ℝ) / 3)))|
      ≤ 2 :=
  abs_S_sub_main_le_two hy

open PowerfulFC.BG1 in
theorem true_restated_moebius (N : ℕ) :
    (Finset.card {n ∈ Finset.Icc 1 N | n.Powerful} : ℤ) = ∑ d ∈ Finset.Icc 1 N, ArithmeticFunction.moebius d * S (N / d ^ 6) :=
  card_powerful_eq_sum_moebius N

-- BG2: λ^{1/2} in place of λ^{1/3} (false: stronger than the truth)
open PowerfulFC.BG2 in
theorem plant8 (f f' f'' : ℝ → ℝ) (m : ℤ) (N : ℕ) (lam alpha : ℝ) (hlam : 0 < lam)
    (hf : ∀ t ∈ Set.Icc (m : ℝ) (m + N - 1), HasDerivAt f (f' t) t)
    (hf' : ∀ t ∈ Set.Icc (m : ℝ) (m + N - 1), HasDerivAt f' (f'' t) t)
    (hlo : ∀ t ∈ Set.Icc (m : ℝ) (m + N - 1), lam ≤ f'' t)
    (hhi : ∀ t ∈ Set.Icc (m : ℝ) (m + N - 1), f'' t ≤ alpha * lam) :
    |∑ n ∈ Finset.range N, PowerfulFC.BG1.ψ (f (m + n))| ≤ (1 / 2 + 4 * alpha) * N * lam ^ (1 / 2 : ℝ) + 7 / √lam :=
  abs_sum_psi_le f f' f'' m N lam alpha hlam hf hf' hlo hhi

-- BG2: √(λΔ) in place of √(λ/Δ)
open PowerfulFC.BG2 in
theorem plant9 (f f' f'' : ℝ → ℝ) (m : ℤ) (N : ℕ) (lam alpha : ℝ) (hlam : 0 < lam)
    (hf : ∀ t ∈ Set.Icc (m : ℝ) (m + N - 1), HasDerivAt f (f' t) t)
    (hf' : ∀ t ∈ Set.Icc (m : ℝ) (m + N - 1), HasDerivAt f' (f'' t) t)
    (hlo : ∀ t ∈ Set.Icc (m : ℝ) (m + N - 1), lam ≤ f'' t)
    (hhi : ∀ t ∈ Set.Icc (m : ℝ) (m + N - 1), f'' t ≤ alpha * lam)
    (Δ : ℝ) (h0 : 0 < Δ) (h1 : Δ ≤ 1 / 2) :
    |∑ n ∈ Finset.range N, PowerfulFC.BG1.ψ (f (m + n))| ≤ N * Δ / 2 + 4 * alpha * N * √(lam * Δ) + 7 / √lam :=
  abs_sum_psi_le_delta f f' f'' m N lam alpha hlam hf hf' hlo hhi Δ h0 h1

-- BG2: π in place of π² in the B₂ Fourier series
open PowerfulFC.BG2 in
theorem plant10 (x : ℝ) :
    HasSum (fun h : ℕ => 1 / (h : ℝ) ^ 2 * Real.cos (2 * π * h * x)) (π * P x) :=
  hasSum_cos_P x

open PowerfulFC.BG2 in
theorem true_restated_bg2 (f f' f'' : ℝ → ℝ) (m : ℤ) (N : ℕ) (lam alpha : ℝ) (hlam : 0 < lam)
    (hf : ∀ t ∈ Set.Icc (m : ℝ) (m + N - 1), HasDerivAt f (f' t) t)
    (hf' : ∀ t ∈ Set.Icc (m : ℝ) (m + N - 1), HasDerivAt f' (f'' t) t)
    (hlo : ∀ t ∈ Set.Icc (m : ℝ) (m + N - 1), lam ≤ f'' t)
    (hhi : ∀ t ∈ Set.Icc (m : ℝ) (m + N - 1), f'' t ≤ alpha * lam) :
    |∑ n ∈ Finset.range N, PowerfulFC.BG1.ψ (f (m + n))| ≤ (1 / 2 + 4 * alpha) * N * lam ^ (1 / 3 : ℝ) + 7 / √lam :=
  abs_sum_psi_le f f' f'' m N lam alpha hlam hf hf' hlo hhi

-- BG3: Ψ₁ exponent 1/8 in place of 1/7
open PowerfulFC.BG3 in
theorem plant11 : ∃ C : ℝ, ∀ y : ℝ, 1 ≤ y →
    |∑ b ∈ Finset.Icc 1 ⌊y ^ ((1 : ℝ) / 5)⌋₊, PowerfulFC.BG1.ψ (√(y / (b : ℝ) ^ 3))| ≤ C * y ^ ((1 : ℝ) / 8) :=
  abs_Psi1_le

-- BG3: Ψ₂ exponent 1/8 in place of 2/15
open PowerfulFC.BG3 in
theorem plant12 : ∃ C : ℝ, ∀ y : ℝ, 1 ≤ y →
    |∑ a ∈ Finset.Icc 1 ⌊y ^ ((1 : ℝ) / 5)⌋₊, PowerfulFC.BG1.ψ ((y / (a : ℝ) ^ 2) ^ ((1 : ℝ) / 3))|
      ≤ C * y ^ ((1 : ℝ) / 8) :=
  abs_Psi2_le

-- BG3: block lemma with M^{(1-γ)/2} in place of M^{(1-γ)/3}
open PowerfulFC.BG3 in
theorem plant13 (γ : ℝ) (hγ : 0 < γ) :
    ∃ C1 C2 : ℝ, 0 ≤ C1 ∧ 0 ≤ C2 ∧ ∀ A : ℝ, 0 < A → ∀ M N : ℕ, 1 ≤ M → N ≤ M →
      |∑ i ∈ Finset.range N, PowerfulFC.BG1.ψ (A * ((M : ℝ) + i) ^ (-γ))|
        ≤ C1 * A ^ (1 / 3 : ℝ) * (M : ℝ) ^ ((1 - γ) / 2) + C2 * A ^ (-1 / 2 : ℝ) * (M : ℝ) ^ ((γ + 2) / 2) :=
  block_bound γ hγ

open PowerfulFC.BG3 in
theorem true_restated_bg3 :
    (∃ C : ℝ, ∀ y : ℝ, 1 ≤ y →
      |∑ b ∈ Finset.Icc 1 ⌊y ^ ((1 : ℝ) / 5)⌋₊, PowerfulFC.BG1.ψ (√(y / (b : ℝ) ^ 3))| ≤ C * y ^ ((1 : ℝ) / 7)) ∧
    (∃ C : ℝ, ∀ y : ℝ, 1 ≤ y →
      |∑ a ∈ Finset.Icc 1 ⌊y ^ ((1 : ℝ) / 5)⌋₊, PowerfulFC.BG1.ψ ((y / (a : ℝ) ^ 2) ^ ((1 : ℝ) / 3))|
        ≤ C * y ^ ((2 : ℝ) / 15)) :=
  ⟨abs_Psi1_le, abs_Psi2_le⟩

-- BG4: error exponent 1/7 in place of 1/6
theorem plant14 :
    (fun x : ℝ => (Q x : ℝ) - A * x ^ ((1 : ℝ) / 2) - B * x ^ ((1 : ℝ) / 3)) =O[atTop] fun x => x ^ ((1 : ℝ) / 7) :=
  asymptotic_bateman_grosswald

-- BG4: A and B swapped
theorem plant15 :
    (fun x : ℝ => (Q x : ℝ) - B * x ^ ((1 : ℝ) / 2) - A * x ^ ((1 : ℝ) / 3)) =O[atTop] fun x => x ^ ((1 : ℝ) / 6) :=
  asymptotic_bateman_grosswald

theorem true_restated_bg4 :
    (fun x : ℝ => (Q x : ℝ) - A * x ^ ((1 : ℝ) / 2) - B * x ^ ((1 : ℝ) / 3)) =O[atTop] fun x => x ^ ((1 : ℝ) / 6) :=
  asymptotic_bateman_grosswald

-- ETI R1: exponent a - 4 in place of a - 3 on (E + 1)
open PowerfulFC.ETI in
theorem plant16 {C a : ℝ} (hC : 0 ≤ C) (ha0 : 0 ≤ a) (ha : a < 3)
    (hM : ∀ n : ℕ, |LeanClassics.SquarefreeRH.mert n| ≤ C * (n : ℝ) ^ a) (N E : ℕ) (hE : E ≤ N) :
    |(∑ d ∈ Finset.Icc 1 N, (ArithmeticFunction.moebius d : ℝ) * PowerfulFC.BG1.S (N / d ^ 6)) -
        ∑ d ∈ Finset.Icc 1 E, (ArithmeticFunction.moebius d : ℝ) * PowerfulFC.BG1.S (N / d ^ 6)| ≤
      6 * C / (1 - a / 3) * (N : ℝ) ^ ((1 : ℝ) / 2) * ((E : ℝ) + 1) ^ (a - 4) :=
  abs_sum_sub_small_le hC ha0 ha hM N E hE

-- ETI R1: the split without the large-d pairs
open PowerfulFC.ETI in
theorem plant17 (N E : ℕ) (hE : E ≤ N) :
    ∑ d ∈ Finset.Icc 1 N, ArithmeticFunction.moebius d * (PowerfulFC.BG1.S (N / d ^ 6) : ℤ) =
      ∑ d ∈ Finset.Icc 1 E, ArithmeticFunction.moebius d * (PowerfulFC.BG1.S (N / d ^ 6) : ℤ) :=
  (sum_split N E hE).trans (by simp)

open PowerfulFC.ETI in
theorem true_restated_eti1 {C a : ℝ} (hC : 0 ≤ C) (ha0 : 0 ≤ a) (ha : a < 3)
    (hM : ∀ n : ℕ, |LeanClassics.SquarefreeRH.mert n| ≤ C * (n : ℝ) ^ a) (N E : ℕ) (hE : E ≤ N) :
    |(∑ d ∈ Finset.Icc 1 N, (ArithmeticFunction.moebius d : ℝ) * PowerfulFC.BG1.S (N / d ^ 6)) -
        ∑ d ∈ Finset.Icc 1 E, (ArithmeticFunction.moebius d : ℝ) * PowerfulFC.BG1.S (N / d ^ 6)| ≤
      6 * C / (1 - a / 3) * (N : ℝ) ^ ((1 : ℝ) / 2) * ((E : ℝ) + 1) ^ (a - 3) :=
  abs_sum_sub_small_le hC ha0 ha hM N E hE

open PowerfulFC.ETI in
theorem true_restated_eti1_split (N E : ℕ) (hE : E ≤ N) :
    ∑ d ∈ Finset.Icc 1 N, ArithmeticFunction.moebius d * (PowerfulFC.BG1.S (N / d ^ 6) : ℤ) =
      ∑ d ∈ Finset.Icc 1 E, ArithmeticFunction.moebius d * (PowerfulFC.BG1.S (N / d ^ 6) : ℤ) +
        ∑ p ∈ box N, ∑ d ∈ Finset.Ioc E (r N (wt p)), ArithmeticFunction.moebius d :=
  sum_split N E hE

-- ETI R2: exponent a - k - 1 in place of a - k
open PowerfulFC.ETI in
theorem plant18 {C a : ℝ} {k : ℕ} (hk : 2 ≤ k) (hC : 0 ≤ C) (hak : a ≤ k - 1)
    (hM : ∀ n : ℕ, |LeanClassics.SquarefreeRH.mert n| ≤ C * (n : ℝ) ^ a) {D : ℕ} (hD : 1 ≤ D) :
    |∑' n, PowerfulFC.BG4.f k n - ∑ n ∈ Finset.range (D + 1), PowerfulFC.BG4.f k n| ≤
      C * (k / (k - a) + 2) * (D : ℝ) ^ (a - k - 1) :=
  abs_tail_le hk hC hak hM hD

-- ETI R2: 1/ζ(3) tail with ζ(2) in place of ζ(3)
open PowerfulFC.ETI in
theorem plant19 {C a : ℝ} (hC : 0 ≤ C) (ha2 : a ≤ 2)
    (hM : ∀ n : ℕ, |LeanClassics.SquarefreeRH.mert n| ≤ C * (n : ℝ) ^ a) {D : ℕ} (hD : 1 ≤ D) :
    |((riemannZeta 2).re)⁻¹ - ∑ n ∈ Finset.range (D + 1), PowerfulFC.BG4.f 3 n| ≤
      C * (3 / (3 - a) + 2) * (D : ℝ) ^ (a - 3) :=
  abs_tail_three_le hC ha2 hM hD

open PowerfulFC.ETI in
theorem true_restated_eti2 {C a : ℝ} {k : ℕ} (hk : 2 ≤ k) (hC : 0 ≤ C) (hak : a ≤ k - 1)
    (hM : ∀ n : ℕ, |LeanClassics.SquarefreeRH.mert n| ≤ C * (n : ℝ) ^ a) {D : ℕ} (hD : 1 ≤ D) :
    |((riemannZeta k).re)⁻¹ - ∑ n ∈ Finset.range (D + 1), PowerfulFC.BG4.f k n| ≤
      C * (k / (k - a) + 2) * (D : ℝ) ^ (a - k) :=
  abs_inv_zeta_sub_le hk hC hak hM hD

open PowerfulFC.ETI in
theorem true_restated_eti2_two {C a : ℝ} (hC : 0 ≤ C) (ha1 : a ≤ 1)
    (hM : ∀ n : ℕ, |LeanClassics.SquarefreeRH.mert n| ≤ C * (n : ℝ) ^ a) {D : ℕ} (hD : 1 ≤ D) :
    |((riemannZeta 2).re)⁻¹ - ∑ n ∈ Finset.range (D + 1), PowerfulFC.BG4.f 2 n| ≤
      C * (2 / (2 - a) + 2) * (D : ℝ) ^ (a - 2) :=
  abs_tail_two_le hC ha1 hM hD

-- ETI R3: delta := 1/6 (exponent 0; false, the error is not O(1))
theorem plant20 (hRH : RiemannHypothesis) :
    (fun x : ℝ => (Q x : ℝ) - A * x ^ ((1 : ℝ) / 2) - B * x ^ ((1 : ℝ) / 3)) =O[atTop]
      fun x => x ^ ((1 : ℝ) / 6 - 1 / 6) :=
  (error_term_improvement_of_RH hRH).choose_spec.2

-- ETI R3: the assembly with x^{1/7} in place of x^{8/49}
open PowerfulFC.ETI in
theorem plant21 {C a : ℝ} (hC : 0 ≤ C) (ha0 : 0 ≤ a) (ha : a ≤ 9 / 14)
    (hM : ∀ n : ℕ, |LeanClassics.SquarefreeRH.mert n| ≤ C * (n : ℝ) ^ a) : ∃ K : ℝ, ∀ x : ℝ, 1 ≤ x →
    |(Q x : ℝ) - A * x ^ ((1 : ℝ) / 2) - B * x ^ ((1 : ℝ) / 3)| ≤ K * x ^ ((1 : ℝ) / 7) :=
  abs_Q_sub_le_of_mert hC ha0 ha hM

theorem true_restated_eti3 (hRH : RiemannHypothesis) :
    ∃ δ > (0 : ℝ),
      (fun x : ℝ => (Q x : ℝ) - A * x ^ ((1 : ℝ) / 2) - B * x ^ ((1 : ℝ) / 3)) =O[atTop]
        fun x => x ^ ((1 : ℝ) / 6 - δ) :=
  error_term_improvement_of_RH hRH

open PowerfulFC.ETI in
theorem true_restated_eti3_mert {C a : ℝ} (hC : 0 ≤ C) (ha0 : 0 ≤ a) (ha : a ≤ 9 / 14)
    (hM : ∀ n : ℕ, |LeanClassics.SquarefreeRH.mert n| ≤ C * (n : ℝ) ^ a) : ∃ K : ℝ, ∀ x : ℝ, 1 ≤ x →
    |(Q x : ℝ) - A * x ^ ((1 : ℝ) / 2) - B * x ^ ((1 : ℝ) / 3)| ≤ K * x ^ ((8 : ℝ) / 49) :=
  abs_Q_sub_le_of_mert hC ha0 ha hM
