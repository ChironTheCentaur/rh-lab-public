import LeanClassics.PartialLiWindowSum
import LeanClassics.PartialLiLayer
import LeanClassics.PartialLiLayerCount

/-!
Partial Li, P3 rung D (D1c): the window criterion with the layered loss.

`liCoeff_pos_of_RH_upTo_genWL` is `liCoeff_pos_of_RH_upTo_genW` (PartialLiWindowSum.lean) with the loss side
replaced. Each zero above T keeps its own κ_ρ = |2 Re ρ − 1| ≤ κ_J (`pair_ge_kappa_w` at κ := κ_ρ), and its loss
φ(κ_ρ·x), x = N/(2γ²), is split (`phi_layer_split`) into

* φ(κ₀x) for every zero above T, summed by `tsum_phi_leG` (constant B0),
* for T < |γ| ≤ a_K and each layer j < J with κ_j < κ_ρ, the weight `layerW κ_j κ_{j+1} N |γ|`, summed by parts on
  the cells a₀ = T ≤ a₁ ≤ … ≤ a_K (`abel_cells`) against any upper bounds U j k ≥ 4·N((1 + κ_j)/2; 0, a_k)
  (`offcount_le`); a zero-density theorem supplies the U j k,
* for |γ| > a_K, the worst case φ(κ_J x), summed by `tsum_phi_leG` from a_K (constant B1).
The positivity side (cells s, m, c) is unchanged.
-/

open Real MeasureTheory Set Filter Topology

noncomputable section

namespace LeanClassics.PartialLi

open LeanClassics.Li LeanClassics.ZeroSum LeanClassics.Density

/-- The bound of one layer after summation by parts on the cells. -/
def layerBound (κ : ℕ → ℝ) (U : ℕ → ℕ → ℝ) (a : ℕ → ℝ) (N : ℝ) (K j : ℕ) : ℝ :=
  layerW (κ j) (κ (j + 1)) N (a K) * U j K +
    ∑ k ∈ Finset.range K, U j (k + 1) * (layerW (κ j) (κ (j + 1)) N (a k) - layerW (κ j) (κ (j + 1)) N (a (k + 1)))

/-- **Window criterion, layered loss.** As `liCoeff_pos_of_RH_upTo_genW`, with the loss bounded layer by layer.
Layers: κ : ℕ → ℝ monotone, 0 ≤ κ 0, every zero has |2 Re ρ − 1| ≤ κ J. Cells for the layers: a monotone,
a 0 = T. Counts: U j k ≥ 4·N((1 + κ j)/2; 0, a k) for j < J, 1 ≤ k ≤ K. -/
theorem liCoeff_pos_of_RH_upTo_genWL {N K J L : ℕ} {T c0 c1 B0 B1 : ℝ} (A B : ℝ) (s m c : ℕ → ℝ)
    (κ : ℕ → ℝ) (a : ℕ → ℝ) (U : ℕ → ℕ → ℝ) (hNpos : 0 < N)
    (hκ0 : 0 ≤ κ 0) (hκ : Monotone κ) (ha : Monotone a) (ha0 : a 0 = T)
    (hT : 2 * Real.pi ≤ T) (hTc : T ≤ c0) (hKc : a L ≤ c1)
    (hRH : ∀ ρ : StripZero, |ρ.1.im| ≤ T → ρ.1.re = 1 / 2)
    (hQ : ∀ ρ : StripZero, |2 * ρ.1.re - 1| ≤ κ J)
    (hD : ∀ t₁ t₂, T ≤ t₁ → t₁ ≤ t₂ →
      |zcount t₂ - zcount t₁ - 2 * (Mf t₂ - Mf t₁)| ≤ 2 * (EG A B t₁ + EG A B t₂))
    (hB0 : ∀ R, c0 ≤ R → ∫ t in T..R, phi (κ 0 * N / (2 * t ^ 2)) * ufG A t ≤ B0)
    (hB1 : ∀ R, c1 ≤ R → ∫ t in (a L)..R, phi (κ J * N / (2 * t ^ 2)) * ufG A t ≤ B1)
    (hL : 1 ≤ L)
    (hU : ∀ j < J, ∀ k, 1 ≤ k → k ≤ L → 4 * (Nsigma ((1 + κ j) / 2) 0 (a k) : ℝ) ≤ U j k)
    (hs : ∀ i < K, s i ≤ s (i + 1)) (hm0 : ∀ i < K, 0 ≤ m i)
    (hcell : ∀ i < K, ∀ ρ : ℂ, s i < |ρ.im| → |ρ.im| ≤ s (i + 1) → 2 * m i ≤ posW N N ρ)
    (hc : ∀ i < K, c i ≤ zcount (s (i + 1)) - zcount (s i))
    (hcrit : phi (κ 0 * N / (2 * T ^ 2)) * (4 * EG A B T) + B0 +
        (phi (κ J * N / (2 * a L ^ 2)) * (4 * EG A B (a L)) + B1) +
        ∑ j ∈ Finset.range J, layerBound κ U a N L j < ∑ i ∈ Finset.range K, 2 * m i * c i)
    {n : ℕ} (hn1 : 1 ≤ n) (hn : n ≤ N) : 0 < liCoeff n := by
  classical
  have hNR : (0 : ℝ) < N := by exact_mod_cast hNpos
  have hT0 : 0 < T := by linarith [Real.pi_pos]
  have hTaL : T ≤ a L := ha0 ▸ ha (Nat.zero_le L)
  have hκj : ∀ j, 0 ≤ κ j := fun j => le_trans hκ0 (hκ (Nat.zero_le j))
  set h : StripZero → ℝ := fun ρ => |ρ.1.im|
  have hNf : ∀ t, Nf mult h finite_absIm_le t = zcount t := fun t => rfl
  have hupG : ∀ T', T ≤ T' → ∀ t, T' ≤ t → Nf mult h finite_absIm_le t - Nf mult h finite_absIm_le T' ≤
      2 * (Mf t - Mf T' + EG A B t + EG A B T') := fun T' hT' t ht => by
    rw [hNf, hNf]
    have h1 := abs_le.1 (hD T' t hT' ht)
    linarith [h1.2]
  -- the three loss pieces
  set g0 : StripZero → ℝ := fun ρ => if T < h ρ then mult ρ * phi (κ 0 * (N : ℝ) / (2 * h ρ ^ 2)) else 0
  set g1 : StripZero → ℝ := fun ρ => if a L < h ρ then mult ρ * phi (κ J * (N : ℝ) / (2 * h ρ ^ 2)) else 0
  set gj : ℕ → StripZero → ℝ := fun j ρ =>
    if T < h ρ ∧ h ρ ≤ a L ∧ κ j < |2 * ρ.1.re - 1| then mult ρ * layerW (κ j) (κ (j + 1)) N (h ρ) else 0
  obtain ⟨hs0, hS0⟩ := tsum_phi_leG mult h finite_absIm_le mult_nonneg A B (N := κ 0 * (N : ℝ))
    (mul_nonneg hκ0 hNR.le) hT hTc (hupG T le_rfl) hB0
  obtain ⟨hs1, hS1⟩ := tsum_phi_leG mult h finite_absIm_le mult_nonneg A B (N := κ J * (N : ℝ))
    (mul_nonneg (hκj J) hNR.le) (le_trans hT hTaL) hKc (hupG (a L) hTaL) hB1
  -- each layer: finitely supported, summed by parts on the cells
  have hgj_supp : ∀ j, ∀ ρ ∉ window (a L), gj j ρ = 0 := fun j ρ hρ => by
    rw [mem_window] at hρ
    simp only [gj, h]
    rw [if_neg]
    rintro ⟨-, h2, -⟩
    exact hρ h2
  have hsj : ∀ j, Summable (gj j) := fun j => summable_of_ne_finset_zero (hgj_supp j)
  have hSj : ∀ j < J, ∑' ρ, gj j ρ ≤ layerBound κ U a N L j := by
    intro j hjJ
    rw [tsum_eq_sum (hgj_supp j)]
    set S := (window (a L)).filter (fun ρ => T < h ρ ∧ h ρ ≤ a L ∧ κ j < |2 * ρ.1.re - 1|)
    have hsum : ∑ ρ ∈ window (a L), gj j ρ = ∑ ρ ∈ S, mult ρ * layerW (κ j) (κ (j + 1)) N (h ρ) := by
      simp only [gj, S]
      rw [Finset.sum_filter]
    rw [hsum]
    have hab := abel_cells S mult h (fun ρ _ => mult_nonneg ρ) a ha L hL
      (fun ρ hρ => by
        rw [Finset.mem_filter] at hρ
        exact ⟨ha0 ▸ hρ.2.1, hρ.2.2.1⟩)
      (layerW (κ j) (κ (j + 1)) N)
      (fun t _ => layerW_nonneg (hκj j) (hκ (Nat.le_succ j)) hNR.le)
      (fun x y hx hxy => layerW_anti (hκj j) (hκ (Nat.le_succ j)) hNR.le (by rw [ha0] at hx; linarith) hxy)
      (U j)
      (fun k hk1 hkL => by
        have hsub : S.filter (fun ρ => h ρ ≤ a k) ⊆
            (window (a k)).filter (fun ρ => T < |ρ.1.im| ∧ κ j < |2 * ρ.1.re - 1|) := by
          intro ρ hρ
          simp only [S, Finset.mem_filter, mem_window, h] at hρ ⊢
          exact ⟨hρ.2, hρ.1.2.1, hρ.1.2.2.2⟩
        calc ∑ ρ ∈ S.filter (fun ρ => h ρ ≤ a k), mult ρ
            ≤ ∑ ρ ∈ (window (a k)).filter (fun ρ => T < |ρ.1.im| ∧ κ j < |2 * ρ.1.re - 1|), mult ρ :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub (fun ρ _ _ => mult_nonneg ρ)
          _ ≤ 4 * (Nsigma ((1 + κ j) / 2) 0 (a k) : ℝ) := offcount_le hT0.le
          _ ≤ U j k := hU j hjJ k hk1 hkL)
    simpa only [layerBound] using hab
  -- pointwise: the layered loss of a zero is at most g0 + g1 + Σ_j gj
  set fL : StripZero → ℝ := fun ρ => mult ρ * lossK |2 * ρ.1.re - 1| N T ρ.1
  have hfL0 : ∀ ρ, 0 ≤ fL ρ := fun ρ => by
    simp only [fL, lossK]
    split_ifs
    · exact mul_nonneg (mult_nonneg ρ) (phi_nonneg _)
    · rw [mul_zero]
  set G : StripZero → ℝ := fun ρ => g0 ρ + g1 ρ + ∑ j ∈ Finset.range J, gj j ρ
  have hptw : ∀ ρ, fL ρ ≤ G ρ := by
    intro ρ
    have hm := mult_nonneg ρ
    set kρ := |2 * ρ.1.re - 1|
    have hk0 : 0 ≤ kρ := abs_nonneg _
    set x : ℝ := (N : ℝ) / (2 * h ρ ^ 2)
    have hx : 0 ≤ x := div_nonneg hNR.le (by positivity)
    have hg0 : 0 ≤ g0 ρ := by
      simp only [g0]; split_ifs
      · exact mul_nonneg hm (phi_nonneg _)
      · exact le_rfl
    have hg1 : 0 ≤ g1 ρ := by
      simp only [g1]; split_ifs
      · exact mul_nonneg hm (phi_nonneg _)
      · exact le_rfl
    have hgjn : ∀ j, 0 ≤ gj j ρ := fun j => by
      simp only [gj]; split_ifs
      · exact mul_nonneg hm (layerW_nonneg (hκj j) (hκ (Nat.le_succ j)) hNR.le)
      · exact le_rfl
    have hsumj : 0 ≤ ∑ j ∈ Finset.range J, gj j ρ := Finset.sum_nonneg fun j _ => hgjn j
    have hlk : ∀ k : ℝ, k * (N : ℝ) / (2 * ρ.1.im ^ 2) = k * x := fun k => by
      simp only [x, h, sq_abs]; ring
    have hlk' : ∀ k : ℝ, k * (N : ℝ) / (2 * h ρ ^ 2) = k * x := fun k => by
      simp only [x]; ring
    by_cases hTh : T < h ρ
    · have hfe : fL ρ = mult ρ * phi (kρ * x) := by
        simp only [fL, lossK]
        rw [if_pos hTh, hlk]
      rw [hfe]
      by_cases hK : a L < h ρ
      · have hg1e : g1 ρ = mult ρ * phi (κ J * x) := by
          simp only [g1]; rw [if_pos hK, hlk']
        have := mul_le_mul_of_nonneg_left
          (phi_mono (mul_nonneg hk0 hx) (mul_le_mul_of_nonneg_right (hQ ρ) hx)) hm
        simp only [G]
        rw [hg1e]
        linarith
      · have hg0e : g0 ρ = mult ρ * phi (κ 0 * x) := by
          simp only [g0]; rw [if_pos hTh, hlk']
        have hg1z : g1 ρ = 0 := by simp only [g1]; rw [if_neg hK]
        have hgje : ∀ j, gj j ρ = mult ρ * ((phi (κ (j + 1) * x) - phi (κ j * x)) *
            (if κ j < kρ then 1 else 0)) := fun j => by
          simp only [gj, layerW]
          by_cases hj : κ j < kρ
          · rw [if_pos ⟨hTh, not_lt.1 hK, hj⟩, if_pos hj, mul_one]
          · rw [if_neg (fun h' => hj h'.2.2), if_neg hj, mul_zero, mul_zero]
        have hsplit := phi_layer_split κ hκ0 hκ hk0 hx J
        rw [min_eq_left (hQ ρ)] at hsplit
        simp only [G]
        rw [hg0e, hg1z, Finset.sum_congr rfl (fun j _ => hgje j), ← Finset.mul_sum]
        have := mul_le_mul_of_nonneg_left hsplit hm
        rw [mul_add] at this
        linarith
    · have hfe : fL ρ = 0 := by
        simp only [fL, lossK]
        rw [if_neg (by simpa [h] using hTh), mul_zero]
      rw [hfe]
      simp only [G]
      linarith
  have hsG : Summable G := (hs0.add hs1).add (summable_sum fun j _ => hsj j)
  have hsL : Summable fL := Summable.of_nonneg_of_le hfL0 hptw hsG
  have hSL : ∑' ρ, fL ρ ≤ phi (κ 0 * N / (2 * T ^ 2)) * (4 * EG A B T) + B0 +
      (phi (κ J * N / (2 * a L ^ 2)) * (4 * EG A B (a L)) + B1) +
      ∑ j ∈ Finset.range J, layerBound κ U a N L j := by
    have h1 := Summable.tsum_le_tsum hptw hsL hsG
    have hGe : ∑' ρ, G ρ = ∑' ρ, g0 ρ + ∑' ρ, g1 ρ + ∑ j ∈ Finset.range J, ∑' ρ, gj j ρ := by
      simp only [G]
      rw [(hs0.add hs1).tsum_add (summable_sum fun j _ => hsj j), hs0.tsum_add hs1,
        Summable.tsum_finsetSum (fun j _ => hsj j)]
    have h2 : ∑ j ∈ Finset.range J, ∑' ρ, gj j ρ ≤ ∑ j ∈ Finset.range J, layerBound κ U a N L j :=
      Finset.sum_le_sum fun j hj => hSj j (Finset.mem_range.1 hj)
    linarith
  -- the positivity sum, by cells (as in genW)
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
    have hp := pair_ge_kappa_w ρ.2.2.1 ρ.2.2.2 hn hNpos hT0 (hRH ρ) (abs_nonneg _) le_rfl
    rw [posW_scale hNpos] at hp
    have hm := mult_nonneg ρ
    have hd : 0 ≤ d := by positivity
    have hF := cells_le_posW (N := N) hs hcell ρ
    have e4 : d * fL ρ = mult ρ * (d * lossK |2 * ρ.1.re - 1| N T ρ.1) := by
      simp only [fL]; ring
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

/-! ### The zero-density hypothesis (Fiori–Kadiri–Swidinsky 2023)

Fiori, Kadiri, Swidinsky, *Sharper bounds for the Chebyshev function ψ(x)*, J. Math. Anal. Appl. 527 (2023)
127426 (arXiv:2204.02588 v3), Corollary ZDinterval with Table NSigmaOptTable2 (subconvexity constant a₁ = 0.77,
H₀ = 3·10¹²): for σ₁ ≤ σ ≤ σ₂ and T ≥ H₀,
N(σ, T) ≤ c̃₁ T^{8(1−σ)/3} (log T)^{5−2σ} + c̃₂ (log T)²,
where N(σ, T) counts the zeros with 0 < γ < T and σ ≤ β < 1 (loc. cit. §2). `Density.Nsigma σ 0 T'` counts
0 < γ ≤ T' and σ ≤ β, so it is at most N(σ, T) for every T' < T: `FKSRow` below is implied by the published
statement. The rows (σ₁, σ₂, c̃₁, c̃₂) are cut from the paper's LaTeX by the generator, never typed.
The KLN 2018 table is NOT used: it rests on the a₁ = 0.63 subconvexity bound, which is unreliable (loc. cit.
Remark 'subconv'). -/

/-- One row of FKS Table NSigmaOptTable2, as a hypothesis. -/
def FKSRow (s1 s2 c1 c2 : ℝ) : Prop :=
  ∀ σ ∈ Icc s1 s2, ∀ T : ℝ, 3 * 10 ^ 12 ≤ T → ∀ T' < T,
    (Nsigma σ 0 T' : ℝ) ≤ c1 * T ^ (8 / 3 * (1 - σ)) * Real.log T ^ (5 - 2 * σ) + c2 * Real.log T ^ (2 : ℝ)

/-- The count bound `liCoeff_pos_of_RH_upTo_genWL` asks for, from one FKS row: at a cell end a < b with
b ≥ 3·10¹², 4·N(σ; 0, a) ≤ 4·(c̃₁ b^{8(1−σ)/3} (log b)^{5−2σ} + c̃₂ (log b)²). -/
theorem fks_count_le {s1 s2 c1 c2 σ a b : ℝ} (hrow : FKSRow s1 s2 c1 c2) (hσ : σ ∈ Icc s1 s2)
    (hb : 3 * 10 ^ 12 ≤ b) (hab : a < b) :
    4 * (Nsigma σ 0 a : ℝ) ≤
      4 * (c1 * b ^ (8 / 3 * (1 - σ)) * Real.log b ^ (5 - 2 * σ) + c2 * Real.log b ^ (2 : ℝ)) := by
  have := hrow σ hσ b hb a hab
  linarith

end LeanClassics.PartialLi
