/-
**G2 rung 2: the off-line zero sum, by layers and dyadic blocks.** If ζ has no zero with Re s > b, then for any
grid step h > 0 and ε ∈ (0, 1/2) there are J, K₀, K_j, T₀ with, for every Λ ≥ 0 and T ≥ T₀,

    ∑_ρ m_ρ e^{max(β−1/2,0)Λ} T²/(T²+γ²)
      ≤ e^{hΛ} K₀ T (log(T+3) + 1) + ∑_{j=1}^{J} e^{(j+1)hΛ} K_j T^{3(1/2 − jh) + ε},

and every layer used has 1/2 + jh ≤ b (`tsum_wOff_le`). The left side is the weight `InghamZeroSum.wOff` of rung 1.

Proof.
* Layers (`exp_layer`): with u = max(β − 1/2, 0) ≤ b − 1/2 < (J+1)h, e^{uΛ} ≤ e^{hΛ} + ∑_{j=1}^{J} e^{(j+1)hΛ}·[jh ≤ u].
  The j-th indicator is [β ≥ σ_j], σ_j = 1/2 + jh. So zeros left of the line, and on it, cost e^{hΛ} times the
  RH-type count ∑ m_ρ T²/(T²+γ²) = O(T log T) (`Cramer.tsum_carrier_wT_le`, `Cramer.tsum_upper_wT_le`).
* Conjugation (`tsum_carrier_le_two_upper`): the carrier sum of a weight invariant under ρ ↦ ρ̄ is at most twice the
  sum over zeros with γ > 0 (the argument of `Cramer.tsum_carrier_wT_le` with a general weight).
* Dyadic blocks (`w_le_dyadic`, `upper_layer_le`): T²/(T²+γ²) ≤ ∑_k 4^{1−k} [γ ≤ 2^k T], so on every finite set of
  zeros the layer sum is ≤ ∑_k 4^{1−k} N(σ; 0, 2^k T) ≤ 4K T^e ∑_k (2^e/4)^k, e = 3(1−σ)+ε < 2
  (`DensityIngham.Nsigma_isBigO_ingham`, one constant per layer; finitely many layers).
-/
import LeanClassics.InghamZeroSum
import LeanClassics.DensityIngham
import LeanClassics.Abscissa

open Complex Filter Topology Set
open Zeta23 Zeta23.XiPrime Zeta23.XiPrime.ZeroFree
open scoped ComplexConjugate
open LeanClassics.SBMGen LeanClassics.Abscissa

noncomputable section

namespace LeanClassics.InghamLayers

open LeanClassics.InghamZeroSum

local notation "C" => zetaZeroConfig.carrier

/-- Zeros of ζ in the critical strip with γ > 0. -/
abbrev UZ : Type := LeanClassics.RvM.UpperZero

/-- The multiplicity of an upper zero. -/
def um (ρ : UZ) : ℝ := ((analyticOrderAt riemannZeta ρ.1).toNat : ℝ)

lemma um_nonneg (ρ : UZ) : 0 ≤ um ρ := Nat.cast_nonneg _

/-! ### Conjugation -/

/-- The carrier sum of a conjugation-invariant weight is at most twice its sum over the upper zeros. -/
lemma tsum_carrier_le_two_upper (φ : ℂ → ℝ) (hφ0 : ∀ ρ, 0 ≤ φ ρ) (hφc : ∀ ρ, φ (conj ρ) = φ ρ)
    (hs : Summable fun ρ : C => (zeroMult (ρ : ℂ) : ℝ) * φ ρ) :
    ∑' ρ : C, (zeroMult (ρ : ℂ) : ℝ) * φ ρ ≤ 2 * ∑' ρ : UZ, um ρ * φ ρ.1 := by
  set g : UZ → ℝ := fun ρ => um ρ * φ ρ.1 with hg
  let ι : UZ → C := fun ρ => ⟨ρ.1, by rw [zetaZeroConfig_carrier]; exact ⟨ρ.2.1, ρ.2.2.1, ρ.2.2.2.1⟩⟩
  have hι : Function.Injective ι := fun x y h => Subtype.ext (congrArg (fun z : C => (z : ℂ)) h)
  have hgs : Summable g := (hs.comp_injective hι).congr fun ρ => rfl
  have hg0 : ∀ ρ, 0 ≤ g ρ := fun ρ => mul_nonneg (um_nonneg ρ) (hφ0 _)
  set S : Set C := {ρ | 0 < (ρ : ℂ).im}
  let φp : S → UZ := fun ρ => ⟨ρ.1.1, ρ.1.2.1, ρ.1.2.2.1, ρ.1.2.2.2, ρ.2⟩
  have hφp : Function.Injective φp := fun x y h => by
    apply Subtype.ext; apply Subtype.ext
    have := congrArg Subtype.val h
    exact this
  have hne1 : ∀ ρ : C, (ρ : ℂ) ≠ 1 := fun ρ h => by
    have := ρ.2.2.2; rw [h, Complex.one_re] at this; exact lt_irrefl _ this
  let φm : (Sᶜ : Set C) → UZ := fun ρ =>
    ⟨conj (ρ.1 : ℂ), by
      rw [riemannZeta_conj (hne1 ρ.1), ρ.1.2.1, map_zero], by
      rw [Complex.conj_re]; exact ρ.1.2.2.1, by
      rw [Complex.conj_re]; exact ρ.1.2.2.2, by
      rw [Complex.conj_im]
      have h1 : ¬ 0 < (ρ.1 : ℂ).im := ρ.2
      have h2 := LeanClassics.VonKoch.im_ne_zero ρ.1
      have : (ρ.1 : ℂ).im < 0 := lt_of_le_of_ne (not_lt.mp h1) h2
      linarith⟩
  have hφm : Function.Injective φm := fun x y h => by
    apply Subtype.ext; apply Subtype.ext
    have := congrArg (fun z => conj (Subtype.val z)) h
    simpa [φm] using this
  rw [← hs.tsum_subtype_add_tsum_subtype_compl S, two_mul]
  refine add_le_add ?_ ?_
  · refine (hs.subtype S).tsum_le_tsum_of_inj φp hφp (fun c _ => hg0 c) (fun ρ => le_of_eq ?_) hgs
    simp only [hg, φp, um]
    rfl
  · refine (hs.subtype Sᶜ).tsum_le_tsum_of_inj φm hφm (fun c _ => hg0 c) (fun ρ => le_of_eq ?_) hgs
    simp only [hg, φm, um]
    rw [hφc, analyticOrderAt_zeta_conj (hne1 ρ.1)]
    rfl

/-! ### Dyadic blocks -/

/-- Zeros with `γ > 0`, `β ≥ σ`, `γ ≤ U` in a finite set count at most `N(σ; 0, U)`. -/
lemma sum_upper_le_Nsigma (σ U : ℝ) (F : Finset UZ) :
    ∑ ρ ∈ F, (if σ ≤ ρ.1.re ∧ ρ.1.im ≤ U then um ρ else 0) ≤ (Density.Nsigma σ 0 U : ℝ) := by
  set S : Set ℂ := Zeta23.zerosIn 0 U ∩ {ρ | σ ≤ ρ.re}
  have hS : S.Finite := (Zeta23.zerosIn_finite 0 U).subset Set.inter_subset_left
  have hN : (Density.Nsigma σ 0 U : ℝ) = ∑ ρ ∈ hS.toFinset, (zeroMult ρ : ℝ) := by
    rw [Density.Nsigma, finsum_mem_eq_finite_toFinset_sum _ hS]; push_cast; rfl
  rw [hN, ← Finset.sum_filter]
  set p : UZ → Prop := fun ρ => σ ≤ ρ.1.re ∧ ρ.1.im ≤ U
  have hmap : ∑ ρ ∈ F.filter (fun ρ => σ ≤ ρ.1.re ∧ ρ.1.im ≤ U), um ρ
      = ∑ x ∈ (F.filter (fun ρ => σ ≤ ρ.1.re ∧ ρ.1.im ≤ U)).map (Function.Embedding.subtype _),
          (zeroMult x : ℝ) := by
    rw [Finset.sum_map]; rfl
  rw [hmap]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => Nat.cast_nonneg _)
  intro x hx
  rw [Finset.mem_map] at hx
  obtain ⟨ρ, hρ, rfl⟩ := hx
  rw [Finset.mem_filter] at hρ
  rw [Set.Finite.mem_toFinset]
  exact ⟨LeanClassics.RvM.mem_zerosIn_of_upper ρ hρ.2.2, hρ.2.1⟩

/-- `T²/(T² + t²) ≤ ∑_{k ≤ K} 4 (1/4)^k [t ≤ 2^k T]` when `0 < t ≤ 2^K T`. -/
lemma w_le_dyadic {T t : ℝ} (hT : 0 < T) {K : ℕ} (htK : t ≤ 2 ^ K * T) :
    T ^ 2 / (T ^ 2 + t ^ 2) ≤
      ∑ k ∈ Finset.range (K + 1), 4 * (1 / 4 : ℝ) ^ k * (if t ≤ 2 ^ k * T then 1 else 0) := by
  have hex : ∃ k : ℕ, t ≤ 2 ^ k * T := ⟨K, htK⟩
  classical
  set k0 := Nat.find hex with hk0
  have hk0K : k0 ≤ K := Nat.find_min' hex htK
  have hspec : t ≤ 2 ^ k0 * T := Nat.find_spec hex
  have hnn : ∀ k ∈ Finset.range (K + 1),
      0 ≤ 4 * (1 / 4 : ℝ) ^ k * (if t ≤ 2 ^ k * T then 1 else 0) := fun k _ => by
    split_ifs <;> positivity
  have hmem : k0 ∈ Finset.range (K + 1) := Finset.mem_range.mpr (by omega)
  refine le_trans ?_ (Finset.single_le_sum hnn hmem)
  rw [if_pos hspec, mul_one]
  have hT2 : 0 < T ^ 2 := by positivity
  rcases Nat.eq_zero_or_pos k0 with h0 | hpos
  · rw [h0, pow_zero, mul_one, div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg t]
  · obtain ⟨j, hj⟩ : ∃ j, k0 = j + 1 := ⟨k0 - 1, by omega⟩
    have hlt : ¬ t ≤ 2 ^ j * T := Nat.find_min hex (by omega)
    push Not at hlt
    have h2j : 0 < (2 : ℝ) ^ j * T := by positivity
    have ht2 : ((2 : ℝ) ^ j * T) ^ 2 ≤ t ^ 2 := by nlinarith
    have hq : (1 / 4 : ℝ) ^ j * ((2 : ℝ) ^ j) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm j 2, pow_mul, ← mul_pow]; norm_num
    have h4 : 4 * (1 / 4 : ℝ) ^ (j + 1) = (1 / 4) ^ j := by rw [pow_succ]; ring
    rw [hj, h4, div_le_iff₀ (by positivity)]
    have hq0 : 0 ≤ (1 / 4 : ℝ) ^ j := by positivity
    have := mul_le_mul_of_nonneg_left ht2 hq0
    have e : (1 / 4 : ℝ) ^ j * ((2 : ℝ) ^ j * T) ^ 2 = T ^ 2 := by
      rw [mul_pow, ← mul_assoc, hq, one_mul]
    nlinarith [sq_nonneg t]

/-- The indicator weight `[β ≥ σ] · T²/(T² + γ²)`. -/
def wS (σ T : ℝ) (ρ : ℂ) : ℝ := (if σ ≤ ρ.re then 1 else 0) * (T ^ 2 / (T ^ 2 + ρ.im ^ 2))

lemma wS_nonneg (σ T : ℝ) (ρ : ℂ) : 0 ≤ wS σ T ρ := by
  unfold wS
  have : 0 ≤ T ^ 2 / (T ^ 2 + ρ.im ^ 2) := by
    rcases eq_or_lt_of_le (sq_nonneg T) with h | h
    · rw [← h, zero_div]
    · positivity
  split_ifs <;> positivity

/-- **One layer**: if `N(σ; 0, U) ≤ K U^e` for `U ≥ T` and `e < 2`, the upper sum of `[β ≥ σ] T²/(T²+γ²)` is at most
`4K T^e/(1 − 2^e/4)`. -/
lemma upper_layer_le {σ T Kc e : ℝ} (hT : 0 < T) (he : e < 2)
    (hK : ∀ U, T ≤ U → (Density.Nsigma σ 0 U : ℝ) ≤ Kc * U ^ e) :
    ∑' ρ : UZ, um ρ * wS σ T ρ.1 ≤ 4 * (Kc * T ^ e) * (1 - 2 ^ e / 4)⁻¹ := by
  set q : ℝ := 2 ^ e / 4 with hq
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q < 1 := by
    rw [hq, div_lt_one (by norm_num)]
    calc (2 : ℝ) ^ e < 2 ^ (2 : ℝ) := Real.rpow_lt_rpow_of_exponent_lt (by norm_num) he
      _ = 4 := by norm_num
  have hKT : 0 ≤ Kc * T ^ e := (Nat.cast_nonneg _).trans (hK T le_rfl)
  have hB0 : 0 ≤ 4 * (Kc * T ^ e) * (1 - q)⁻¹ := by
    have : 0 < 1 - q := by linarith
    positivity
  refine tsum_le_of_sum_le' hB0 (fun F => ?_)
  -- a dyadic scale above every ordinate in F
  set Msum := ∑ ρ ∈ F, ρ.1.im with hMsum
  obtain ⟨K, hK'⟩ := pow_unbounded_of_one_lt (Msum / T) (by norm_num : (1 : ℝ) < 2)
  have himK : ∀ ρ ∈ F, ρ.1.im ≤ 2 ^ K * T := fun ρ hρ => by
    have h1 : ρ.1.im ≤ Msum :=
      Finset.single_le_sum (f := fun ρ : UZ => ρ.1.im) (fun ρ _ => ρ.2.2.2.2.le) hρ
    have h2 : Msum < 2 ^ K * T := by rwa [div_lt_iff₀ hT] at hK'
    linarith
  set tk : ℕ → ℝ := fun k => 4 * (1 / 4 : ℝ) ^ k with htk
  have hpt : ∀ ρ ∈ F, um ρ * wS σ T ρ.1 ≤
      ∑ k ∈ Finset.range (K + 1), tk k * (if σ ≤ ρ.1.re ∧ ρ.1.im ≤ 2 ^ k * T then um ρ else 0) := by
    intro ρ hρ
    have hw := w_le_dyadic hT (himK ρ hρ)
    unfold wS
    by_cases hs : σ ≤ ρ.1.re
    · rw [if_pos hs, one_mul]
      calc um ρ * (T ^ 2 / (T ^ 2 + ρ.1.im ^ 2))
          ≤ um ρ * ∑ k ∈ Finset.range (K + 1), 4 * (1 / 4 : ℝ) ^ k
              * (if ρ.1.im ≤ 2 ^ k * T then 1 else 0) := mul_le_mul_of_nonneg_left hw (um_nonneg ρ)
        _ = _ := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          by_cases hk : ρ.1.im ≤ 2 ^ k * T
          · rw [if_pos hk, if_pos ⟨hs, hk⟩]; ring
          · rw [if_neg hk, if_neg (fun h => hk h.2)]; ring
    · rw [if_neg hs, zero_mul, mul_zero]
      refine Finset.sum_nonneg fun k _ => ?_
      rw [if_neg (fun h => hs h.1), mul_zero]
  calc ∑ ρ ∈ F, um ρ * wS σ T ρ.1
      ≤ ∑ ρ ∈ F, ∑ k ∈ Finset.range (K + 1),
          tk k * (if σ ≤ ρ.1.re ∧ ρ.1.im ≤ 2 ^ k * T then um ρ else 0) := Finset.sum_le_sum hpt
    _ = ∑ k ∈ Finset.range (K + 1),
          tk k * ∑ ρ ∈ F, (if σ ≤ ρ.1.re ∧ ρ.1.im ≤ 2 ^ k * T then um ρ else 0) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.mul_sum]
    _ ≤ ∑ k ∈ Finset.range (K + 1), tk k * (Kc * T ^ e * (2 ^ e) ^ k) := by
        refine Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left ?_ (by positivity)
        refine (sum_upper_le_Nsigma σ (2 ^ k * T) F).trans ((hK _ ?_).trans (le_of_eq ?_))
        · exact le_mul_of_one_le_left hT.le (one_le_pow₀ (by norm_num))
        · rw [Real.mul_rpow (by positivity) hT.le, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
            mul_comm (k : ℝ) e, Real.rpow_mul (by norm_num), Real.rpow_natCast]
          ring
    _ = 4 * (Kc * T ^ e) * ∑ k ∈ Finset.range (K + 1), q ^ k := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp only [htk, hq]
        rw [div_pow, div_pow, one_pow]
        field_simp
    _ ≤ 4 * (Kc * T ^ e) * (1 - q)⁻¹ := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [← tsum_geometric_of_lt_one hq0 hq1]
        exact (summable_geometric_of_lt_one hq0 hq1).sum_le_tsum _ (fun k _ => pow_nonneg hq0 k)

/-! ### Layers -/

/-- `e^{uΛ} ≤ e^{hΛ} + ∑_{j=1}^{J} e^{(j+1)hΛ} [jh ≤ u]` for `0 ≤ u < (J+1)h`. -/
lemma exp_layer {u h Λ : ℝ} (hu : 0 ≤ u) (hh : 0 < h) (hΛ : 0 ≤ Λ) {J : ℕ} (huJ : u < (J + 1) * h) :
    Real.exp (u * Λ) ≤ Real.exp (h * Λ)
      + ∑ j ∈ Finset.Icc 1 J, Real.exp ((j + 1) * h * Λ) * (if (j : ℝ) * h ≤ u then 1 else 0) := by
  set j0 := ⌊u / h⌋₊ with hj0
  have hf1 : (j0 : ℝ) ≤ u / h := Nat.floor_le (div_nonneg hu hh.le)
  have hf2 : u / h < j0 + 1 := Nat.lt_floor_add_one _
  have hlo : (j0 : ℝ) * h ≤ u := by rwa [le_div_iff₀ hh] at hf1
  have hhi : u < (j0 + 1) * h := by rwa [div_lt_iff₀ hh] at hf2
  have hj0J : j0 ≤ J := by
    have : (j0 : ℝ) < J + 1 := lt_of_le_of_lt hf1 (by rwa [div_lt_iff₀ hh])
    exact_mod_cast Nat.lt_succ_iff.mp (by exact_mod_cast this)
  have hnn : ∀ j ∈ Finset.Icc 1 J,
      0 ≤ Real.exp ((j + 1) * h * Λ) * (if (j : ℝ) * h ≤ u then 1 else 0) := fun j _ => by
    split_ifs <;> positivity
  have hsum0 := Finset.sum_nonneg hnn
  rcases Nat.eq_zero_or_pos j0 with h0 | hpos
  · rw [h0] at hhi
    have : Real.exp (u * Λ) ≤ Real.exp (h * Λ) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by push_cast at hhi; linarith) hΛ)
    linarith
  · have hmem : j0 ∈ Finset.Icc 1 J := Finset.mem_Icc.mpr ⟨hpos, hj0J⟩
    have hs := Finset.single_le_sum hnn hmem
    rw [if_pos hlo, mul_one] at hs
    have : Real.exp (u * Λ) ≤ Real.exp ((j0 + 1) * h * Λ) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hhi.le hΛ)
    have := Real.exp_pos (h * Λ)
    linarith

/-! ### Assembly of the layers -/

lemma w_nonneg (T t : ℝ) : 0 ≤ T ^ 2 / (T ^ 2 + t ^ 2) :=
  div_nonneg (sq_nonneg _) (add_nonneg (sq_nonneg _) (sq_nonneg _))

/-- `[jh ≤ max(β − 1/2, 0)] = [β ≥ 1/2 + jh]` when `jh > 0`. -/
lemma ind_layer {jh β : ℝ} (hjh : 0 < jh) :
    (if jh ≤ max (β - 1 / 2) 0 then (1 : ℝ) else 0) = (if 1 / 2 + jh ≤ β then 1 else 0) := by
  by_cases h1 : 1 / 2 + jh ≤ β
  · rw [if_pos h1, if_pos (le_max_of_le_left (by linarith))]
  · rw [if_neg h1, if_neg]
    intro h2
    rcases le_max_iff.mp h2 with h3 | h3 <;> linarith

lemma summable_carrier_wS (σ T : ℝ) : Summable fun ρ : C => (zeroMult (ρ : ℂ) : ℝ) * wS σ T ρ :=
  Summable.of_nonneg_of_le (fun ρ => mul_nonneg (Nat.cast_nonneg _) (wS_nonneg _ _ _))
    (fun ρ => mul_le_mul_of_nonneg_left (by
      unfold wS
      split_ifs
      · rw [one_mul]
      · rw [zero_mul]; exact w_nonneg _ _) (Nat.cast_nonneg _))
    (Cramer.summable_carrier_wT T)

lemma wS_conj (σ T : ℝ) (ρ : ℂ) : wS σ T (conj ρ) = wS σ T ρ := by
  unfold wS; rw [Complex.conj_re, Complex.conj_im, neg_sq]

/-- **One layer on the carrier**: `∑_ρ m_ρ [β ≥ σ] T²/(T²+γ²) ≤ 8K T^e/(1 − 2^e/4)`. -/
lemma carrier_layer_le {σ T Kc e : ℝ} (hT : 0 < T) (he : e < 2)
    (hK : ∀ U, T ≤ U → (Density.Nsigma σ 0 U : ℝ) ≤ Kc * U ^ e) :
    ∑' ρ : C, (zeroMult (ρ : ℂ) : ℝ) * wS σ T ρ ≤ 2 * (4 * (Kc * T ^ e) * (1 - 2 ^ e / 4)⁻¹) :=
  (tsum_carrier_le_two_upper (wS σ T) (wS_nonneg σ T) (wS_conj σ T) (summable_carrier_wS σ T)).trans
    (mul_le_mul_of_nonneg_left (upper_layer_le hT he hK) (by norm_num))

/-- **G2 rung 2.** Under `ZeroFreeRight b`, for a grid step `h > 0` and `0 < ε < 1/2`: the off-line zero sum of rung 1
splits into an RH-type part `e^{hΛ} K₀ T (log(T+3)+1)` and finitely many layers `σ_j = 1/2 + jh ≤ b`, each costing
`e^{(j+1)hΛ} K_j T^{3(1−σ_j)+ε}` (Ingham's density exponent). -/
theorem tsum_wOff_le {b : ℝ} (hb : ZeroFreeRight b) {h ε : ℝ} (hh : 0 < h) (hε : 0 < ε) (hε1 : ε < 1 / 2) :
    ∃ (J : ℕ) (K₀ T₀ : ℝ) (K : ℕ → ℝ), 0 ≤ K₀ ∧ (∀ j, 0 ≤ K j) ∧ 1 ≤ T₀ ∧
      (∀ j ∈ Finset.Icc 1 J, 1 / 2 + (j : ℝ) * h ≤ b) ∧
      ∀ Λ : ℝ, 0 ≤ Λ → ∀ T : ℝ, T₀ ≤ T →
        ∑' ρ : C, (zeroMult (ρ : ℂ) : ℝ) * wOff Λ T ρ ≤
          Real.exp (h * Λ) * (K₀ * (T * (Real.log (T + 3) + 1)))
          + ∑ j ∈ Finset.Icc 1 J,
              Real.exp ((j + 1) * h * Λ) * (K j * T ^ (3 * (1 / 2 - j * h) + ε)) := by
  have hb2 := half_le_of_zeroFreeRight hb
  set J := ⌊(b - 1 / 2) / h⌋₊ with hJdef
  have hJb : (J : ℝ) * h ≤ b - 1 / 2 := by
    have := Nat.floor_le (div_nonneg (by linarith : (0 : ℝ) ≤ b - 1 / 2) hh.le)
    rwa [← hJdef, le_div_iff₀ hh] at this
  have hJ : ∀ j ∈ Finset.Icc 1 J, 1 / 2 + (j : ℝ) * h ≤ b := by
    intro j hj
    have hjJ : (j : ℝ) ≤ J := by exact_mod_cast (Finset.mem_Icc.mp hj).2
    nlinarith
  have hJ1 : b - 1 / 2 < (J + 1) * h := by
    have := Nat.lt_floor_add_one ((b - 1 / 2) / h)
    rwa [← hJdef, div_lt_iff₀ hh] at this
  have hlay : ∀ j : ℕ, ∃ Kc T0 : ℝ, ∀ U, T0 ≤ U →
      (Density.Nsigma (1 / 2 + j * h) 0 U : ℝ) ≤ Kc * U ^ (3 * (1 / 2 - j * h) + ε) := by
    intro j
    obtain ⟨c, hc⟩ := (DensityIngham.Nsigma_isBigO_ingham (1 / 2 + j * h) hε).bound
    obtain ⟨T0, hT0⟩ := eventually_atTop.mp (hc.and (eventually_gt_atTop 0))
    refine ⟨|c|, T0, fun U hU => ?_⟩
    obtain ⟨h1, h2⟩ := hT0 U hU
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Real.rpow_nonneg h2.le _)] at h1
    have e : 3 * (1 - (1 / 2 + j * h)) + ε = 3 * (1 / 2 - j * h) + ε := by ring
    rw [e] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (le_abs_self c) (Real.rpow_nonneg h2.le _))
  choose Kc T0 hKT using hlay
  obtain ⟨A₀, hA₀1, hA⟩ := Zeta23.RvM.zeta_local_zero_count
  set N01 : ℝ := (Zeta23.Ncount 0 1 : ℝ) with hN01
  have hN0 : 0 ≤ N01 := Nat.cast_nonneg _
  set q : ℕ → ℝ := fun j => (1 - 2 ^ (3 * (1 / 2 - j * h) + ε) / 4)⁻¹ with hq
  have hTs : 0 ≤ ∑ j ∈ Finset.Icc 1 J, |T0 j| := Finset.sum_nonneg fun j _ => abs_nonneg _
  have hKc0 : ∀ j, 0 ≤ Kc j := fun j => by
    have h1 := hKT j (max (T0 j) 1) (le_max_left _ _)
    have h2 : 0 < max (T0 j) 1 ^ (3 * (1 / 2 - j * h) + ε) :=
      Real.rpow_pos_of_pos (lt_of_lt_of_le one_pos (le_max_right _ _)) _
    have h3 : (0 : ℝ) ≤ Density.Nsigma (1 / 2 + j * h) 0 (max (T0 j) 1) := Nat.cast_nonneg _
    by_contra hneg
    push Not at hneg
    nlinarith
  have hq0 : ∀ j, 0 ≤ q j := fun j => by
    have hjh : 0 ≤ (j : ℝ) * h := by positivity
    have h2 : (2 : ℝ) ^ (3 * (1 / 2 - j * h) + ε) ≤ 2 ^ (2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have h4 : (2 : ℝ) ^ (2 : ℝ) = 4 := by norm_num
    simp only [hq]
    exact inv_nonneg.mpr (by linarith)
  refine ⟨J, 2 * N01 + 16 * A₀, 1 + ∑ j ∈ Finset.Icc 1 J, |T0 j|, fun j => 2 * (4 * Kc j * q j),
    by linarith, fun j => by have := hKc0 j; have := hq0 j; positivity, by linarith, hJ,
    fun Λ hΛ T hT => ?_⟩
  have hT1 : 1 ≤ T := le_trans (by linarith) hT
  have hT0 : 0 < T := by linarith
  have hTj : ∀ j ∈ Finset.Icc 1 J, T0 j ≤ T := fun j hj =>
    (le_abs_self _).trans ((Finset.single_le_sum (fun j _ => abs_nonneg (T0 j)) hj).trans (by linarith))
  -- the RH-type part
  have hbase : ∑' ρ : C, (zeroMult (ρ : ℂ) : ℝ) * (T ^ 2 / (T ^ 2 + (ρ : ℂ).im ^ 2))
      ≤ (2 * N01 + 16 * A₀) * (T * (Real.log (T + 3) + 1)) := by
    have h1 := (Cramer.tsum_carrier_wT_le T).trans
      (mul_le_mul_of_nonneg_left (Cramer.tsum_upper_wT_le hT1 (by linarith) hA) (by norm_num : (0 : ℝ) ≤ 2))
    have hl : 0 ≤ Real.log (T + 3) := Real.log_nonneg (by linarith)
    have hTl : 1 ≤ T * (Real.log (T + 3) + 1) := by nlinarith
    have hA0 : 0 ≤ A₀ := by linarith
    refine h1.trans ?_
    rw [← hN01]
    nlinarith [mul_nonneg hA0 (mul_nonneg hT0.le hl)]
  -- the layers
  have hlayer : ∀ j ∈ Finset.Icc 1 J, ∑' ρ : C, (zeroMult (ρ : ℂ) : ℝ) * wS (1 / 2 + j * h) T ρ
      ≤ 2 * (4 * Kc j * q j) * T ^ (3 * (1 / 2 - j * h) + ε) := by
    intro j hj
    have hjh : 0 ≤ (j : ℝ) * h := by positivity
    have he : 3 * (1 / 2 - j * h) + ε < 2 := by linarith
    refine (carrier_layer_le hT0 he (fun U hU => hKT j U ((hTj j hj).trans hU))).trans (le_of_eq ?_)
    simp only [hq]; ring
  -- pointwise
  have hpt : ∀ ρ : C, (zeroMult (ρ : ℂ) : ℝ) * wOff Λ T ρ ≤
      Real.exp (h * Λ) * ((zeroMult (ρ : ℂ) : ℝ) * (T ^ 2 / (T ^ 2 + (ρ : ℂ).im ^ 2)))
      + ∑ j ∈ Finset.Icc 1 J,
          Real.exp ((j + 1) * h * Λ) * ((zeroMult (ρ : ℂ) : ℝ) * wS (1 / 2 + j * h) T ρ) := by
    intro ρ
    have hre := nontrivial_re_le hb (ρ.2 : IsNontrivialZero (ρ : ℂ))
    have huJ : max ((ρ : ℂ).re - 1 / 2) 0 < (J + 1) * h :=
      lt_of_le_of_lt (max_le (by linarith) (by linarith)) hJ1
    have hL := exp_layer (le_max_right _ _) hh hΛ huJ
    have hmw : 0 ≤ (zeroMult (ρ : ℂ) : ℝ) * (T ^ 2 / (T ^ 2 + (ρ : ℂ).im ^ 2)) :=
      mul_nonneg (Nat.cast_nonneg _) (w_nonneg _ _)
    have := mul_le_mul_of_nonneg_left hL hmw
    calc (zeroMult (ρ : ℂ) : ℝ) * wOff Λ T ρ
        = (zeroMult (ρ : ℂ) : ℝ) * (T ^ 2 / (T ^ 2 + (ρ : ℂ).im ^ 2))
            * Real.exp (max ((ρ : ℂ).re - 1 / 2) 0 * Λ) := by unfold wOff; ring
      _ ≤ _ := this
      _ = _ := by
        rw [mul_add, Finset.mul_sum]
        congr 1
        · ring
        · refine Finset.sum_congr rfl fun j hj => ?_
          have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast (Finset.mem_Icc.mp hj).1
          rw [ind_layer (by positivity)]
          unfold wS; ring
  have hsL := summable_carrier_wOff hΛ T
  have hs0 := (Cramer.summable_carrier_wT T).mul_left (Real.exp (h * Λ))
  have hsj : ∀ j ∈ Finset.Icc 1 J, Summable fun ρ : C =>
      Real.exp ((j + 1) * h * Λ) * ((zeroMult (ρ : ℂ) : ℝ) * wS (1 / 2 + j * h) T ρ) :=
    fun j _ => (summable_carrier_wS _ T).mul_left _
  have hsR := hs0.add (summable_sum hsj)
  calc ∑' ρ : C, (zeroMult (ρ : ℂ) : ℝ) * wOff Λ T ρ
      ≤ ∑' ρ : C, (Real.exp (h * Λ) * ((zeroMult (ρ : ℂ) : ℝ) * (T ^ 2 / (T ^ 2 + (ρ : ℂ).im ^ 2)))
          + ∑ j ∈ Finset.Icc 1 J,
            Real.exp ((j + 1) * h * Λ) * ((zeroMult (ρ : ℂ) : ℝ) * wS (1 / 2 + j * h) T ρ)) :=
        hsL.tsum_le_tsum hpt hsR
    _ = Real.exp (h * Λ) * ∑' ρ : C, (zeroMult (ρ : ℂ) : ℝ) * (T ^ 2 / (T ^ 2 + (ρ : ℂ).im ^ 2))
          + ∑ j ∈ Finset.Icc 1 J,
            Real.exp ((j + 1) * h * Λ) * ∑' ρ : C, (zeroMult (ρ : ℂ) : ℝ) * wS (1 / 2 + j * h) T ρ := by
        rw [hs0.tsum_add (summable_sum hsj), tsum_mul_left, Summable.tsum_finsetSum hsj]
        congr 1
        exact Finset.sum_congr rfl fun j _ => tsum_mul_left
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hbase (Real.exp_pos _).le)
        (Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (hlayer j hj) (Real.exp_pos _).le)

end LeanClassics.InghamLayers
