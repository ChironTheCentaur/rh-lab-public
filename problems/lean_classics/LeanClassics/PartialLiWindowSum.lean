import LeanClassics.PartialLiWindow

/-!
# Partial Li, critic path P3 rung R3: summing the window positivity term over the zeros

Rung R2 (`PartialLiWindow.lean`) bounds each zero's pair term below by `posW N n ρ − (n/N)²·lossK`. This file sums
`posW` over the zeros by cells of |γ| (design: problems/partial_li/window/README.md, W1–W6; the exact-rational
model is problems/partial_li/window/model_w.py):

* W1 `one_sub_cos_ge_t8`, `one_sub_cos_ge_B`, `one_sub_cos_ge_C`, `one_sub_cos_ge_D`: rational lower bounds of
  1 − cos x on [0, 2π] by range reduction about π, from `cos_le_taylor8`, `cos_ge_taylor6` and bounds p0 ≤ π ≤ p1.
* W2 `arctan_ge_cube`: y − y³/3 ≤ arctan y for y ≥ 0.
* W3 `Mf_sub_ge`: (b − a)(log a − log 2π)/(2π) ≤ Mf b − Mf a for 0 < a ≤ b.
* W4 `posW_ge_cell`: every zero with a < |γ| ≤ b has posW N N ρ ≥ 2m, given rational L ≤ N·(1/b − (1/b)³/3),
  N·a/(a² − 1/4) ≤ U ≤ 2π and m ≤ 1 − cos at both L and U.
* W5/W6 `liCoeff_pos_of_RH_upTo_genW`: the criterion of `liCoeff_pos_of_RH_upTo_genKc` with the positivity side
  Σ_{i<K} 2 m_i c_i, where c_i ≤ zcount s_{i+1} − zcount s_i. It is N²-free: posW N n = (n/N)²·posW N N, so the
  factor (n/N)² comes out of both sides.
-/

open Real MeasureTheory Set Filter Topology

noncomputable section

namespace LeanClassics.PartialLi

open LeanClassics.Li LeanClassics.ZeroSum

/-! ### W1: lower bounds of 1 − cos on [0, 2π] -/

/-- Region A (small x): 1 − t₈(x) ≤ 1 − cos x for x ≥ 0. -/
theorem one_sub_cos_ge_t8 {x : ℝ} (hx : 0 ≤ x) :
    1 - (1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320) ≤ 1 - Real.cos x := by
  linarith [cos_le_taylor8 hx]

/-- Region B (x up to π): with π ≤ p1, cos x = −cos (π − x) ≤ −cos (p1 − x) ≤ −t₆(p1 − x). -/
theorem one_sub_cos_ge_B {x p1 : ℝ} (hp1 : π ≤ p1) (hxπ : x ≤ π) (hx0 : p1 - π ≤ x) :
    1 + (1 - (p1 - x) ^ 2 / 2 + (p1 - x) ^ 4 / 24 - (p1 - x) ^ 6 / 720) ≤ 1 - Real.cos x := by
  have h1 : Real.cos (p1 - x) ≤ Real.cos (π - x) :=
    Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith)
  have h2 := cos_ge_taylor6 (x := p1 - x) (by linarith)
  have h3 := Real.cos_pi_sub x
  linarith

/-- Region C (x from π): with p0 ≤ π, cos x = −cos (x − π) ≤ −cos (x − p0) ≤ −t₆(x − p0). -/
theorem one_sub_cos_ge_C {x p0 : ℝ} (hp0 : p0 ≤ π) (hπx : π ≤ x) (hx : x - p0 ≤ π) :
    1 + (1 - (x - p0) ^ 2 / 2 + (x - p0) ^ 4 / 24 - (x - p0) ^ 6 / 720) ≤ 1 - Real.cos x := by
  have h1 : Real.cos (x - p0) ≤ Real.cos (x - π) :=
    Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) hx (by linarith)
  have h2 := cos_ge_taylor6 (x := x - p0) (by linarith)
  have h3 := Real.cos_sub_pi x
  linarith

/-- Region D (x near 2π): with p0 ≤ π, cos x = cos (2π − x) ≤ cos (2p0 − x) ≤ t₈(2p0 − x). -/
theorem one_sub_cos_ge_D {x p0 : ℝ} (hp0 : p0 ≤ π) (hπx : π ≤ x) (hx : x ≤ 2 * p0) :
    1 - (1 - (2 * p0 - x) ^ 2 / 2 + (2 * p0 - x) ^ 4 / 24 - (2 * p0 - x) ^ 6 / 720 + (2 * p0 - x) ^ 8 / 40320) ≤
      1 - Real.cos x := by
  have h1 : Real.cos (2 * π - x) ≤ Real.cos (2 * p0 - x) :=
    Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith)
  have h2 := cos_le_taylor8 (x := 2 * p0 - x) (by linarith)
  have h3 := Real.cos_two_pi_sub x
  linarith

/-! ### W2: arctan from below -/

/-- y − y³/3 ≤ arctan y for y ≥ 0. -/
theorem arctan_ge_cube {y : ℝ} (hy : 0 ≤ y) : y - y ^ 3 / 3 ≤ Real.arctan y := by
  have h := nonneg_of_hasDerivAt (f := fun x => Real.arctan x - x + x ^ 3 / 3)
    (f' := fun x => 1 / (1 + x ^ 2) - 1 + x ^ 2)
    (fun x => by
      have := ((Real.hasDerivAt_arctan x).sub (hasDerivAt_id x)).add ((hasDerivAt_pow 3 x).div_const 3)
      refine this.congr_deriv ?_
      norm_num)
    (by simp)
    (fun x _ => by
      have hp : 0 < 1 + x ^ 2 := by positivity
      have : 1 - x ^ 2 ≤ 1 / (1 + x ^ 2) := by
        rw [le_div_iff₀ hp]; nlinarith [sq_nonneg (x ^ 2)]
      linarith) hy
  linarith

/-! ### W3: the main term of the count from below on a cell -/

/-- (b − a)(log a − log 2π)/(2π) ≤ Mf b − Mf a for 0 < a ≤ b (Mf' = (log t − log 2π)/2π is increasing). -/
theorem Mf_sub_ge {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (b - a) * (Real.log a - Real.log (2 * π)) / (2 * π) ≤ Mf b - Mf a := by
  set g : ℝ → ℝ := fun t => Mf t - t * ((Real.log a - Real.log (2 * π)) / (2 * π))
  have hd : ∀ t, 0 < t → HasDerivAt g ((Real.log t - Real.log (2 * π)) / (2 * π) -
      (Real.log a - Real.log (2 * π)) / (2 * π)) t := fun t ht => by
    exact (hasDerivAt_Mf ht).sub (hasDerivAt_mul_const ((Real.log a - Real.log (2 * π)) / (2 * π)))
  have hmono : MonotoneOn g (Ici a) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici a)
    · exact fun t ht => (hd t (lt_of_lt_of_le ha ht)).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      exact (hd t (ha.trans ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      rw [(hd t (ha.trans ht)).deriv]
      have hl : Real.log a ≤ Real.log t := Real.log_le_log ha (le_of_lt ht)
      have hpi : 0 < 2 * π := by positivity
      rw [sub_nonneg]
      exact div_le_div_of_nonneg_right (by linarith) hpi.le
  have := hmono (mem_Ici.2 le_rfl) (mem_Ici.2 hab) hab
  simp only [g] at this
  have e : (b - a) * (Real.log a - Real.log (2 * π)) / (2 * π) =
      b * ((Real.log a - Real.log (2 * π)) / (2 * π)) - a * ((Real.log a - Real.log (2 * π)) / (2 * π)) := by ring
  rw [e]
  linarith

/-- **Zeros in one shell**, numerically: for 4 ≤ a ≤ b with La ≤ log a, 1.84 ≤ La and log b ≤ 100,
zcount b − zcount a ≥ 2(b − a)(La − 1.84)/(2·3.141593) − 4(110·100 + 1) (`zcount_sub_le`, `Mf_sub_ge`). -/
theorem zcount_shell_ge {a b La : ℝ} (h4 : 4 ≤ a) (hab : a ≤ b) (hLa : La ≤ Real.log a) (hLa0 : 1.84 ≤ La)
    (hb : Real.log b ≤ 100) :
    2 * (b - a) * (La - 1.84) / (2 * 3.141593) - 4 * (110 * 100 + 1) ≤ zcount b - zcount a := by
  have ha0 : 0 < a := by linarith
  have h := (abs_le.1 (zcount_sub_le h4 hab)).1
  have hM := Mf_sub_ge ha0 hab
  have hl2 := log_two_pi_le_sharp
  have hpi1 := Real.pi_lt_d6
  have hpi0 := Real.pi_pos
  have hla : Real.log a ≤ 100 := (Real.log_le_log ha0 hab).trans hb
  have hla0 : 0 ≤ Real.log a := Real.log_nonneg (by linarith)
  have hlb0 : 0 ≤ Real.log b := Real.log_nonneg (by linarith)
  have hEa : Ex a ≤ 110 * 100 + 1 := by unfold Ex; linarith
  have hEb : Ex b ≤ 110 * 100 + 1 := by unfold Ex; linarith
  have hq : (b - a) * (La - 1.84) / (2 * 3.141593) ≤ (b - a) * (Real.log a - Real.log (2 * π)) / (2 * π) :=
    div_le_div₀ (mul_nonneg (by linarith) (by linarith)) (mul_le_mul_of_nonneg_left (by linarith) (by linarith))
      (by positivity) (by linarith)
  have e : 2 * (b - a) * (La - 1.84) / (2 * 3.141593) = 2 * ((b - a) * (La - 1.84) / (2 * 3.141593)) := by ring
  rw [e]
  linarith

/-! ### W4: one cell of zeros -/

lemma posW_nonneg (N n : ℕ) (ρ : ℂ) : 0 ≤ posW N n ρ := by
  unfold posW
  split_ifs
  · have h1 := Real.cos_le_one (N * Real.arctan (1 / |ρ.im|))
    have h2 := Real.cos_le_one (N * (|ρ.im| / (ρ.im ^ 2 - 1 / 4)))
    have : 0 ≤ min (1 - Real.cos (N * Real.arctan (1 / |ρ.im|))) (1 - Real.cos (N * (|ρ.im| / (ρ.im ^ 2 - 1 / 4)))) :=
      le_min (by linarith) (by linarith)
    positivity
  · exact le_rfl

lemma posW_scale {N : ℕ} (hN : 0 < N) (n : ℕ) (ρ : ℂ) : posW N n ρ = ((n : ℝ) / N) ^ 2 * posW N N ρ := by
  have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  unfold posW
  split_ifs
  · rw [div_self hN0]; ring
  · ring

/-- **One cell.** Every zero with a < |γ| ≤ b has posW N N ρ ≥ 2m. -/
theorem posW_ge_cell {N : ℕ} (hN : 0 < N) {a b L U m : ℝ} (ha : 1 ≤ a) (hL0 : 0 ≤ L)
    (hL : L ≤ N * (1 / b - (1 / b) ^ 3 / 3)) (hU : N * (a / (a ^ 2 - 1 / 4)) ≤ U) (hU2 : U ≤ 2 * π)
    (hmL : m ≤ 1 - Real.cos L) (hmU : m ≤ 1 - Real.cos U) {ρ : ℂ} (h1 : a < |ρ.im|) (h2 : |ρ.im| ≤ b) :
    2 * m ≤ posW N N ρ := by
  set g := |ρ.im| with hg
  have hg1 : 1 ≤ g := ha.trans h1.le
  have hg0 : 0 < g := by linarith
  have hb0 : 0 < b := by linarith
  have hsq : ρ.im ^ 2 = g ^ 2 := (sq_abs ρ.im).symm
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hden : 0 < g ^ 2 - 1 / 4 := by nlinarith
  have hrat : g / (g ^ 2 - 1 / 4) ≤ a / (a ^ 2 - 1 / 4) := ratio_anti ha h1.le
  have hx2 : (N : ℝ) * (g / (g ^ 2 - 1 / 4)) ≤ U := (mul_le_mul_of_nonneg_left hrat hN0.le).trans hU
  -- x₁ = N arctan (1/g) ∈ [L, x₂]
  have hinv : 1 / b ≤ 1 / g := one_div_le_one_div_of_le hg0 h2
  have hat1 : 1 / b - (1 / b) ^ 3 / 3 ≤ Real.arctan (1 / g) :=
    (arctan_ge_cube (by positivity)).trans (Real.arctan_strictMono.monotone hinv)
  have hat2 : Real.arctan (1 / g) ≤ 1 / g := Real.arctan_le_self (by positivity)
  have hig : 1 / g ≤ g / (g ^ 2 - 1 / 4) := by
    rw [div_le_div_iff₀ hg0 hden]; nlinarith
  have hx1L : L ≤ N * Real.arctan (1 / g) := hL.trans (mul_le_mul_of_nonneg_left hat1 hN0.le)
  have hx12 : (N : ℝ) * Real.arctan (1 / g) ≤ N * (g / (g ^ 2 - 1 / 4)) :=
    mul_le_mul_of_nonneg_left (hat2.trans hig) hN0.le
  have hmin1 := one_sub_cos_ge_min hL0 hx1L (hx12.trans hx2) hU2
  have hmin2 := one_sub_cos_ge_min hL0 (hx1L.trans hx12) hx2 hU2
  have hm : m ≤ min (1 - Real.cos L) (1 - Real.cos U) := le_min hmL hmU
  unfold posW
  rw [if_pos ⟨hg1, by rw [hsq]; exact hx2.trans hU2⟩, hsq, div_self hN0.ne']
  have := le_min (hm.trans hmin1) (hm.trans hmin2)
  nlinarith

/-! ### W5/W6: the criterion -/

/-- The multiplicity of ρ if |Im ρ| ≤ t, else 0. Its sum over the zeros is `zcount t`. -/
def leInd (t : ℝ) (ρ : StripZero) : ℝ := if |ρ.1.im| ≤ t then mult ρ else 0

lemma leInd_zero_of_not_mem {t : ℝ} {ρ : StripZero} (h : ρ ∉ window t) : leInd t ρ = 0 := by
  unfold leInd; rw [if_neg (fun h' => h (mem_window.2 h'))]

lemma summable_leInd (t : ℝ) : Summable (leInd t) :=
  summable_of_ne_finset_zero (s := window t) (fun _ h => leInd_zero_of_not_mem h)

lemma tsum_leInd (t : ℝ) : ∑' ρ, leInd t ρ = zcount t := by
  rw [tsum_eq_sum (s := window t) (fun _ h => leInd_zero_of_not_mem h)]
  unfold zcount
  refine Finset.sum_congr rfl fun ρ hρ => ?_
  unfold leInd; rw [if_pos (mem_window.1 hρ)]

lemma leInd_nonneg (t : ℝ) (ρ : StripZero) : 0 ≤ leInd t ρ := by
  unfold leInd; split_ifs
  · exact mult_nonneg ρ
  · exact le_rfl

lemma leInd_le (t : ℝ) (ρ : StripZero) : leInd t ρ ≤ mult ρ := by
  unfold leInd; split_ifs
  · exact le_rfl
  · exact mult_nonneg ρ

lemma leInd_mono {t u : ℝ} (htu : t ≤ u) (ρ : StripZero) : leInd t ρ ≤ leInd u ρ := by
  unfold leInd; split_ifs with h1 h2
  · exact le_rfl
  · exact absurd (h1.trans htu) h2
  · exact mult_nonneg ρ
  · exact le_rfl

/-- The cells' sum is at most the zero's posW (shells are disjoint; telescoping). -/
lemma cells_le_posW {N K : ℕ} {s m : ℕ → ℝ} (hs : ∀ i < K, s i ≤ s (i + 1))
    (hcell : ∀ i < K, ∀ ρ : ℂ, s i < |ρ.im| → |ρ.im| ≤ s (i + 1) → 2 * m i ≤ posW N N ρ) (ρ : StripZero) :
    ∑ i ∈ Finset.range K, 2 * m i * (leInd (s (i + 1)) ρ - leInd (s i) ρ) ≤ mult ρ * posW N N ρ.1 := by
  have hP := posW_nonneg N N ρ.1
  have hterm : ∀ i ∈ Finset.range K, 2 * m i * (leInd (s (i + 1)) ρ - leInd (s i) ρ) ≤
      posW N N ρ.1 * (leInd (s (i + 1)) ρ - leInd (s i) ρ) := fun i hi => by
    have hiK := Finset.mem_range.1 hi
    unfold leInd
    split_ifs with h1 h2 h3
    · simp
    · have := hcell i hiK ρ.1 (lt_of_not_ge h2) h1
      have := mult_nonneg ρ
      nlinarith
    · exact absurd (h3.trans (hs i hiK)) h1
    · simp
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.mul_sum, Finset.sum_range_sub (fun i => leInd (s i) ρ)]
  have := leInd_le (s K) ρ
  have := leInd_nonneg (s 0) ρ
  nlinarith

/-- **Partial Li with the window positivity sum** (rung R3). The loss side is that of
`liCoeff_pos_of_RH_upTo_genKc`; the positivity side is Σ_{i<K} 2 m_i c_i over cells s_i < |γ| ≤ s_{i+1}, with
2 m_i ≤ posW N N ρ on cell i and c_i ≤ zcount s_{i+1} − zcount s_i. -/
theorem liCoeff_pos_of_RH_upTo_genW {N K : ℕ} {T c' B' κ : ℝ} (A B : ℝ) (s m c : ℕ → ℝ) (hNpos : 0 < N)
    (hκ0 : 0 ≤ κ) (hT : 2 * Real.pi ≤ T) (hTc : T ≤ c')
    (hRH : ∀ ρ : StripZero, |ρ.1.im| ≤ T → ρ.1.re = 1 / 2)
    (hQ : ∀ ρ : StripZero, |2 * ρ.1.re - 1| ≤ κ)
    (hD : ∀ t₁ t₂, T ≤ t₁ → t₁ ≤ t₂ →
      |zcount t₂ - zcount t₁ - 2 * (Mf t₂ - Mf t₁)| ≤ 2 * (EG A B t₁ + EG A B t₂))
    (hB : ∀ R, c' ≤ R → ∫ t in T..R, phi (κ * N / (2 * t ^ 2)) * ufG A t ≤ B')
    (hs : ∀ i < K, s i ≤ s (i + 1)) (hm0 : ∀ i < K, 0 ≤ m i)
    (hcell : ∀ i < K, ∀ ρ : ℂ, s i < |ρ.im| → |ρ.im| ≤ s (i + 1) → 2 * m i ≤ posW N N ρ)
    (hc : ∀ i < K, c i ≤ zcount (s (i + 1)) - zcount (s i))
    (hcrit : phi (κ * N / (2 * T ^ 2)) * (4 * EG A B T) + B' < ∑ i ∈ Finset.range K, 2 * m i * c i)
    {n : ℕ} (hn1 : 1 ≤ n) (hn : n ≤ N) : 0 < liCoeff n := by
  have hNR : (0 : ℝ) < N := by exact_mod_cast hNpos
  have hT0 : 0 < T := by linarith [Real.pi_pos]
  set h : StripZero → ℝ := fun ρ => |ρ.1.im|
  have hNf : ∀ t, Nf mult h finite_absIm_le t = zcount t := fun t => rfl
  have hup : ∀ t, T ≤ t → Nf mult h finite_absIm_le t - Nf mult h finite_absIm_le T ≤
      2 * (Mf t - Mf T + EG A B t + EG A B T) := fun t ht => by
    rw [hNf, hNf]
    have h1 := abs_le.1 (hD T t le_rfl ht)
    linarith [h1.2]
  -- the loss sum, at κN
  set fL : StripZero → ℝ := fun ρ => if T < h ρ then mult ρ * phi (κ * (N : ℝ) / (2 * h ρ ^ 2)) else 0
  obtain ⟨hsL, hSL⟩ := tsum_phi_leG mult h finite_absIm_le mult_nonneg A B (N := κ * (N : ℝ))
    (mul_nonneg hκ0 hNR.le) hT hTc hup hB
  -- the positivity sum, by cells
  set F : StripZero → ℝ := fun ρ =>
    ∑ i ∈ Finset.range K, 2 * m i * (leInd (s (i + 1)) ρ - leInd (s i) ρ)
  have hsF : Summable F := by
    refine summable_sum fun i _ => ?_
    exact ((summable_leInd _).sub (summable_leInd _)).mul_left _
  have hSF : ∑' ρ, F ρ = ∑ i ∈ Finset.range K, 2 * m i * (zcount (s (i + 1)) - zcount (s i)) := by
    rw [Summable.tsum_finsetSum (fun i _ => ((summable_leInd _).sub (summable_leInd _)).mul_left _)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [tsum_mul_left, (summable_leInd _).tsum_sub (summable_leInd _), tsum_leInd, tsum_leInd]
  have hFc : ∑ i ∈ Finset.range K, 2 * m i * c i ≤ ∑' ρ, F ρ := by
    rw [hSF]
    refine Finset.sum_le_sum fun i hi => ?_
    have hiK := Finset.mem_range.1 hi
    have := hm0 i hiK
    have := hc i hiK
    nlinarith
  set d := ((n : ℝ) / N) ^ 2
  have hterm : ∀ ρ : StripZero, d * F ρ - d * fL ρ ≤ mult ρ * pair n ρ.1 := fun ρ => by
    have hp := pair_ge_kappa_w ρ.2.2.1 ρ.2.2.2 hn hNpos hT0 (hRH ρ) hκ0 (hQ ρ)
    rw [posW_scale hNpos] at hp
    have hm := mult_nonneg ρ
    have hd : 0 ≤ d := by positivity
    have hF := cells_le_posW (N := N) hs hcell ρ
    have e4 : d * fL ρ = mult ρ * (d * lossK κ N T ρ.1) := by
      simp only [fL, lossK, h, d]; split_ifs <;> [rw [sq_abs]; skip] <;> ring
    rw [e4]
    have h1 := mul_le_mul_of_nonneg_left hF hd
    have h2 := mul_le_mul_of_nonneg_left hp hm
    nlinarith
  have hsum := (hsF.mul_left d).sub (hsL.mul_left d)
  have hle := Summable.tsum_le_tsum hterm hsum (hasSum_pair n).summable
  rw [(hasSum_pair n).tsum_eq, (hsF.mul_left d).tsum_sub (hsL.mul_left d), tsum_mul_left,
    tsum_mul_left] at hle
  have hdpos : 0 < d := by
    have : (0 : ℝ) < n := by exact_mod_cast hn1
    positivity
  have : 0 < d * (∑' ρ, F ρ - ∑' ρ, fL ρ) := mul_pos hdpos (by linarith)
  nlinarith

end LeanClassics.PartialLi
