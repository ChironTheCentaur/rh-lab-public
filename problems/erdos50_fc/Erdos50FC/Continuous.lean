import Erdos50FC.Residual

/-!
# Erdős #50, rung R4a: the distribution function is continuous on `[0,1]`

For every `f` with `IsDistributionOfPhiRatio f` (formal-conjectures' wording), `ContinuousOn f (Icc 0 1)`. This is
the first conjunct of FC's `IsPurelySingularOn f (Icc 0 1)` (statement `erdos_50_singular`, Erdős 1939; continuity
itself is Schoenberg 1928). Known mathematics; the point is the machine-checked version from FC's hypothesis alone.

Proof (a Lévy-type "no atom" argument; nothing beyond `hf` is assumed).

Fix `N ≥ 2`, `Q = {p ≤ N prime}`, `T(n) = {p ∈ Q : p ∣ n}`, `h_T = ∏_{p∈T} (1 − 1/p)` and
`Z_T(c) = {n : T(n) = T, φ(n) < c n}`.

1. *Self-similarity* (`hd_selfsim`, `Z_selfsim`). For `p ∈ T`, `n ∈ Z_T(c)` iff `p ∣ n` and `n/p ∈ Z_T(c)` or
   `n/p ∈ Z_{T∖p}(c/(1 − 1/p))`. So the counting function satisfies `#W(b) = #W(⌈b/p⌉) + #U(⌈b/p⌉)`, and a
   contraction argument (`tendsto_of_contract`) gives `d(Z_T(c)) = d(Z_{T∖p}(c/(1−1/p)))/(p − 1)` whenever the
   right-hand density exists.
2. *Existence* (`Z_exists`). Induction on `j` with `c (1 + 1/N)^j > 1`: for `T ≠ ∅` use 1. one level down;
   `Z_∅(c) = S(c) ∖ ⋃_{T ≠ ∅} Z_T(c)` with `S(c) = {φ(n) < cn}` of density `f(c)` by `hf`. Closed form
   (`hd_Z_closed`): `d(Z_T(c)) = G(c/h_T)/∏_{p∈T}(p − 1)`, `G = d(Z_∅(·))`.
3. *The `h_T` are distinct* (`h_inj`): if `h_A = h_B` with `A, B` disjoint sets of primes then
   `φ(a) b = φ(b) a` for `a = ∏A`, `b = ∏B` coprime, so `a ∣ φ(a)`, `a = 1`.
4. *Band bound* (`band_le`). For `c > 0` and small `ε`, the intervals `[(c−ε)/h_T, (c+ε)/h_T)` are disjoint, so
   `F(c+ε) − F(c−ε) = ∑_T (G((c+ε)/h_T) − G((c−ε)/h_T))/∏(p−1) ≤ d(⋃_T bands) ≤ d{T(n) = ∅} = ∏_{p ≤ N}(1 − 1/p)`,
   which tends to 0 (`∑ 1/p = ∞`, R3's `exists_sprod_lt`).
5. *At `c = 0`* (`hd_S_small`): Markov on `∑_{p ∣ n, p > Y} 1/p` gives `d{φ(n) < εn} ≤ 4/Y` for `ε ≤ ρ_Y/2`.
-/

open Filter Finset Real Topology
open scoped Nat

noncomputable section

namespace Erdos50
namespace Cont

open AtE

/-! ### 0. Densities: counting, finite additivity, monotonicity -/

/-- The counting function `#(S ∩ [0, b))`. -/
def cnt (S : Set ℕ) (b : ℕ) : ℕ := (S ∩ Set.Iio b).ncard

lemma finite_inter_Iio (S : Set ℕ) (b : ℕ) : (S ∩ Set.Iio b).Finite :=
  (Set.finite_Iio b).inter_of_right S

lemma pd_eq (S : Set ℕ) (b : ℕ) : S.partialDensity Set.univ b = (cnt S b : ℝ) / b := by
  have h2 : (Set.univ ∩ Set.Iio b : Set ℕ) = ↑(Finset.range b) := by ext n; simp
  simp only [Set.partialDensity, Set.inter_univ, h2, Set.ncard_coe_finset, Finset.card_range, cnt]

lemma hasDensity_iff (S : Set ℕ) (a : ℝ) :
    S.HasDensity a ↔ Tendsto (fun b : ℕ => (cnt S b : ℝ) / b) atTop (𝓝 a) := by
  unfold Set.HasDensity
  simp only [pd_eq]

lemma cnt_le (S : Set ℕ) (b : ℕ) : cnt S b ≤ b := by
  calc cnt S b ≤ (Set.Iio b).ncard := Set.ncard_le_ncard Set.inter_subset_right (Set.finite_Iio b)
    _ = b := by
      rw [show (Set.Iio b : Set ℕ) = ↑(Finset.range b) by ext; simp, Set.ncard_coe_finset,
        Finset.card_range]

lemma cnt_mono {A B : Set ℕ} (h : A ⊆ B) (b : ℕ) : cnt A b ≤ cnt B b :=
  Set.ncard_le_ncard (Set.inter_subset_inter_left _ h) (finite_inter_Iio B b)

lemma cnt_union {A B : Set ℕ} (h : Disjoint A B) (b : ℕ) : cnt (A ∪ B) b = cnt A b + cnt B b := by
  unfold cnt
  rw [Set.union_inter_distrib_right]
  exact Set.ncard_union_eq (h.mono Set.inter_subset_left Set.inter_subset_left)
    (finite_inter_Iio A b) (finite_inter_Iio B b)

lemma hd_union {A B : Set ℕ} {a b : ℝ} (hA : A.HasDensity a) (hB : B.HasDensity b) (h : Disjoint A B) :
    (A ∪ B).HasDensity (a + b) := by
  rw [hasDensity_iff] at *
  have := hA.add hB
  refine this.congr (fun x => ?_)
  rw [cnt_union h]; push_cast; ring

lemma hd_diff {A B : Set ℕ} {a b : ℝ} (hA : A.HasDensity a) (hB : B.HasDensity b) (h : B ⊆ A) :
    (A \ B).HasDensity (a - b) := by
  rw [hasDensity_iff] at *
  have := hA.sub hB
  refine this.congr (fun x => ?_)
  have hu : A = (A \ B) ∪ B := (Set.sdiff_union_of_subset h).symm
  have hc : cnt A x = cnt (A \ B) x + cnt B x := by
    conv_lhs => rw [hu]
    exact cnt_union Set.disjoint_sdiff_left x
  rw [hc]; push_cast; ring

lemma hd_le {A B : Set ℕ} {a b : ℝ} (hA : A.HasDensity a) (hB : B.HasDensity b) (h : A ⊆ B) : a ≤ b := by
  rw [hasDensity_iff] at *
  refine le_of_tendsto_of_tendsto' hA hB (fun x => ?_)
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact_mod_cast cnt_mono h x

lemma hd_unique {A : Set ℕ} {a b : ℝ} (ha : A.HasDensity a) (hb : A.HasDensity b) : a = b :=
  tendsto_nhds_unique ha hb

lemma hd_nonneg {A : Set ℕ} {a : ℝ} (ha : A.HasDensity a) : 0 ≤ a := by
  rw [hasDensity_iff] at ha
  exact ge_of_tendsto' ha (fun x => by positivity)

lemma hd_empty : (∅ : Set ℕ).HasDensity 0 := by
  rw [hasDensity_iff]
  have : (fun b : ℕ => (cnt ∅ b : ℝ) / b) = fun _ => 0 := by
    funext b; simp [cnt]
  rw [this]; exact tendsto_const_nhds

lemma hd_biUnion {ι : Type*} [DecidableEq ι] (s : Finset ι) (Y : ι → Set ℕ) (d : ι → ℝ)
    (hY : ∀ i ∈ s, (Y i).HasDensity (d i))
    (hdisj : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (Y i) (Y j)) :
    (⋃ i ∈ s, Y i).HasDensity (∑ i ∈ s, d i) := by
  induction s using Finset.induction_on with
  | empty => simpa using hd_empty
  | insert k s hk ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert hk]
    refine hd_union (hY k (mem_insert_self k s))
      (ih (fun i hi => hY i (mem_insert_of_mem hi))
        (fun i hi j hj hij => hdisj i (mem_insert_of_mem hi) j (mem_insert_of_mem hj) hij)) ?_
    rw [Set.disjoint_iUnion₂_right]
    intro i hi
    exact hdisj k (mem_insert_self k s) i (mem_insert_of_mem hi) (by rintro rfl; exact hk hi)

/-! ### 1. A contraction lemma and the self-similar density -/

lemma tendsto_of_contract (a r s : ℕ → ℝ) (σ : ℕ → ℕ) (M : ℝ) (hM : ∀ b, |a b| ≤ M)
    (hσ : Tendsto σ atTop atTop) {ρ τ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hr : Tendsto r atTop (𝓝 ρ)) (hs : Tendsto s atTop (𝓝 τ))
    (h : ∀ᶠ b in atTop, a b = r b * (a (σ b) + s b)) :
    Tendsto a atTop (𝓝 (ρ * τ / (1 - ρ))) := by
  set v := ρ * τ / (1 - ρ) with hv_def
  have h1ρ : 0 < 1 - ρ := by linarith
  have hvfix : ρ * (v + τ) - v = 0 := by
    rw [hv_def]; field_simp; ring
  set θ := (1 + ρ) / 2 with hθ
  have hθ0 : 0 ≤ θ := by linarith
  have hθ1 : θ < 1 := by linarith
  have hrθ : ∀ᶠ b in atTop, |r b| ≤ θ := by
    have := hr.eventually (Ioo_mem_nhds (show -θ < ρ by linarith) (show ρ < θ by linarith))
    filter_upwards [this] with b hb
    exact abs_le.mpr ⟨hb.1.le, hb.2.le⟩
  -- error term
  set e : ℕ → ℝ := fun b => r b * (v + s b) - v
  have he : Tendsto e atTop (𝓝 0) := by
    have := (hr.mul ((tendsto_const_nhds (x := v)).add hs)).sub (tendsto_const_nhds (x := v))
    rw [hvfix] at this
    exact this
  have hrel : ∀ᶠ b in atTop, a b - v = r b * (a (σ b) - v) + e b := by
    filter_upwards [h] with b hb
    rw [hb]; simp only [e]; ring
  set B := M + |v|
  have hB : ∀ b, |a b - v| ≤ B := fun b => by
    calc |a b - v| ≤ |a b| + |v| := abs_sub _ _
      _ ≤ B := by linarith [hM b]
  rw [Metric.tendsto_nhds]
  intro η hη
  set δ := η * (1 - θ) / 2 with hδ
  have hδ0 : 0 < δ := by rw [hδ]; have : 0 < 1 - θ := by linarith
                         positivity
  have heδ : ∀ᶠ b in atTop, |e b| ≤ δ := by
    have := he.eventually (Metric.closedBall_mem_nhds 0 hδ0)
    filter_upwards [this] with b hb
    simpa [Metric.mem_closedBall, Real.dist_eq] using hb
  have hclaim : ∀ k : ℕ, ∀ᶠ b in atTop, |a b - v| ≤ θ ^ k * B + δ / (1 - θ) := by
    intro k
    induction k with
    | zero =>
      refine Eventually.of_forall (fun b => ?_)
      have : 0 ≤ δ / (1 - θ) := by have : 0 < 1 - θ := by linarith
                                   positivity
      simp only [pow_zero, one_mul]
      linarith [hB b]
    | succ k ih =>
      have ih' := hσ.eventually ih
      filter_upwards [ih', hrθ, heδ, hrel] with b hb1 hb2 hb3 hb4
      rw [hb4]
      have h1θ : 0 < 1 - θ := by linarith
      calc |r b * (a (σ b) - v) + e b| ≤ |r b * (a (σ b) - v)| + |e b| := abs_add_le _ _
        _ = |r b| * |a (σ b) - v| + |e b| := by rw [abs_mul]
        _ ≤ θ * (θ ^ k * B + δ / (1 - θ)) + δ := by
            have := abs_nonneg (a (σ b) - v)
            have := abs_nonneg (r b)
            gcongr
        _ = θ ^ (k + 1) * B + δ / (1 - θ) := by
            field_simp; ring
  have hB0 : 0 ≤ B := le_trans (abs_nonneg _) (hB 0)
  obtain ⟨k, hk⟩ : ∃ k : ℕ, θ ^ k * B < η / 2 := by
    by_cases hB0' : B = 0
    · exact ⟨0, by rw [hB0']; linarith⟩
    · have hBp : 0 < B := lt_of_le_of_ne hB0 (Ne.symm hB0')
      obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (show 0 < η / 2 / B by positivity) hθ1
      refine ⟨k, ?_⟩
      rw [lt_div_iff₀ hBp] at hk
      exact hk
  filter_upwards [hclaim k] with b hb
  rw [Real.dist_eq]
  have : δ / (1 - θ) = η / 2 := by
    rw [hδ]; have : (1 - θ) ≠ 0 := by linarith
    field_simp
  linarith

/-- `#{n < b : n ∈ W} = #{m < ⌈b/p⌉ : m ∈ W ∪ U}` when `n ∈ W ↔ p ∣ n ∧ n/p ∈ W ∪ U`. -/
lemma cnt_selfsim {W U : Set ℕ} {p : ℕ} (hp : 2 ≤ p)
    (hW : ∀ n, n ∈ W ↔ p ∣ n ∧ (n / p ∈ W ∨ n / p ∈ U)) (b : ℕ) :
    cnt W b = cnt (W ∪ U) ((b + p - 1) / p) := by
  have hp0 : 0 < p := by omega
  have himg : W ∩ Set.Iio b = (fun m => p * m) '' ((W ∪ U) ∩ Set.Iio ((b + p - 1) / p)) := by
    ext n
    simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_image, Set.mem_union]
    constructor
    · rintro ⟨hn, hnb⟩
      have h := (hW n).mp hn
      refine ⟨n / p, ⟨h.2, ?_⟩, Nat.mul_div_cancel' h.1⟩
      have hc := Nat.div_mul_cancel h.1
      have : n / p + 1 ≤ (b + p - 1) / p := by
        rw [Nat.le_div_iff_mul_le hp0, add_mul, one_mul, hc]; omega
      omega
    · rintro ⟨m, ⟨hm, hmb⟩, rfl⟩
      refine ⟨(hW (p * m)).mpr ⟨dvd_mul_right p m, by rwa [Nat.mul_div_cancel_left m hp0]⟩, ?_⟩
      have h1 : m + 1 ≤ (b + p - 1) / p := hmb
      rw [Nat.le_div_iff_mul_le hp0, add_mul, one_mul] at h1
      rw [mul_comm]
      set q := m * p
      omega
  unfold cnt
  rw [himg, Set.ncard_image_of_injective _ (fun x y hxy => Nat.eq_of_mul_eq_mul_left hp0 hxy)]


lemma hd_selfsim {W U : Set ℕ} {p : ℕ} (hp : 2 ≤ p)
    (hW : ∀ n, n ∈ W ↔ p ∣ n ∧ (n / p ∈ W ∨ n / p ∈ U)) (hdisj : Disjoint W U) {u : ℝ}
    (hU : U.HasDensity u) : W.HasDensity (u / ((p : ℝ) - 1)) := by
  have hp0 : 0 < p := by omega
  have hpR : (2 : ℝ) ≤ p := by exact_mod_cast hp
  set σ : ℕ → ℕ := fun b => (b + p - 1) / p with hσdef
  have hσ : Tendsto σ atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro B
    refine ⟨B * p, fun b hb => ?_⟩
    simp only [hσdef]
    rw [Nat.le_div_iff_mul_le hp0]; omega
  -- bounds on σ b
  have hσup : ∀ b : ℕ, (σ b : ℝ) ≤ b / p + 1 := by
    intro b
    have h1 : (σ b : ℝ) ≤ ((b + p - 1 : ℕ) : ℝ) / p := Nat.cast_div_le
    have h2 : ((b + p - 1 : ℕ) : ℝ) ≤ b + p := by
      have : b + p - 1 ≤ b + p := by omega
      exact_mod_cast this
    calc (σ b : ℝ) ≤ ((b + p - 1 : ℕ) : ℝ) / p := h1
      _ ≤ (b + p) / p := by gcongr
      _ = b / p + 1 := by field_simp
  have hσlo : ∀ b : ℕ, (b : ℝ) / p ≤ σ b := by
    intro b
    have h := Nat.div_add_mod (b + p - 1) p
    have hm := Nat.mod_lt (b + p - 1) hp0
    have : b ≤ p * σ b := by simp only [hσdef]; omega
    rw [div_le_iff₀ (by positivity)]
    have : (b : ℝ) ≤ p * σ b := by exact_mod_cast this
    linarith
  set a : ℕ → ℝ := fun b => (cnt W b : ℝ) / b
  set r : ℕ → ℝ := fun b => (σ b : ℝ) / b
  set s : ℕ → ℝ := fun b => (cnt U (σ b) : ℝ) / σ b
  have hr : Tendsto r atTop (𝓝 (1 / p)) := by
    have hlo : Tendsto (fun b : ℕ => (1 / p : ℝ) - 0 * (1 / (b : ℝ))) atTop (𝓝 (1 / p)) := by
      simpa using (tendsto_const_nhds (x := (1 / p : ℝ)))
    have hup : Tendsto (fun b : ℕ => (1 / p : ℝ) + 1 / (b : ℝ)) atTop (𝓝 (1 / p)) := by
      simpa using (tendsto_const_nhds (x := (1 / p : ℝ))).add tendsto_one_div_atTop_nhds_zero_nat
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hup ?_ ?_
    · filter_upwards [eventually_gt_atTop 0] with b hb
      have hb' : (0 : ℝ) < b := by exact_mod_cast hb
      simp only [r, zero_mul, sub_zero]
      rw [le_div_iff₀ hb']
      have := hσlo b
      calc 1 / (p : ℝ) * b = b / p := by ring
        _ ≤ σ b := this
    · filter_upwards [eventually_gt_atTop 0] with b hb
      have hb' : (0 : ℝ) < b := by exact_mod_cast hb
      simp only [r]
      rw [div_le_iff₀ hb']
      have := hσup b
      calc (σ b : ℝ) ≤ b / p + 1 := this
        _ = (1 / p + 1 / b) * b := by field_simp
  have hs : Tendsto s atTop (𝓝 u) := by
    rw [hasDensity_iff] at hU
    exact hU.comp hσ
  have hrel : ∀ᶠ b in atTop, a b = r b * (a (σ b) + s b) := by
    filter_upwards [eventually_gt_atTop 0] with b hb
    have hσ0 : 0 < σ b := Nat.div_pos (by omega) hp0
    have hb' : (b : ℝ) ≠ 0 := by exact_mod_cast hb.ne'
    have hσ' : (σ b : ℝ) ≠ 0 := by exact_mod_cast hσ0.ne'
    simp only [a, r, s]
    rw [cnt_selfsim hp hW b, cnt_union hdisj]
    change _ = ((((b + p - 1) / p : ℕ) : ℝ) / b) * (_ / (((b + p - 1) / p : ℕ) : ℝ) + _ / (((b + p - 1) / p : ℕ) : ℝ))
    have hσ'' : (((b + p - 1) / p : ℕ) : ℝ) ≠ 0 := hσ'
    push_cast
    field_simp
    rfl
  have hM : ∀ b, |a b| ≤ 1 := by
    intro b
    simp only [a]
    rw [abs_of_nonneg (by positivity)]
    rcases Nat.eq_zero_or_pos b with rfl | hb
    · simp
    · rw [div_le_one (by exact_mod_cast hb)]; exact_mod_cast cnt_le W b
  have hρ1 : (1 / p : ℝ) < 1 := by rw [div_lt_one (by positivity)]; linarith
  have := tendsto_of_contract a r s σ 1 hM hσ (by positivity) hρ1 hr hs hrel
  rw [hasDensity_iff]
  convert this using 2
  have : (p : ℝ) - 1 ≠ 0 := by linarith
  field_simp

/-! ### 2. The sets `Z_T(c)` -/

/-- `T(n) = {p ≤ N prime : p ∣ n}`. -/
def Tn (N n : ℕ) : Finset ℕ := (primesTo N).filter (· ∣ n)

/-- `h_T = ∏_{p ∈ T} (1 − 1/p)`. -/
def h (T : Finset ℕ) : ℝ := ∏ p ∈ T, (1 - 1 / (p : ℝ))

/-- `w_T = ∏_{p ∈ T} (p − 1)`. -/
def w (T : Finset ℕ) : ℝ := ∏ p ∈ T, ((p : ℝ) - 1)

/-- `S(c) = {n : φ(n) < c n}`. -/
def S (c : ℝ) : Set ℕ := {n | (φ n : ℝ) < c * n}

/-- `Z_T(c) = {n : T(n) = T, φ(n) < c n}`. -/
def Z (N : ℕ) (T : Finset ℕ) (c : ℝ) : Set ℕ := {n | Tn N n = T ∧ (φ n : ℝ) < c * n}

lemma prime_of_mem_primesTo {N p : ℕ} (hp : p ∈ primesTo N) : p.Prime := (Finset.mem_filter.mp hp).2

lemma one_sub_inv_pos {p : ℕ} (hp : p.Prime) : 0 < 1 - 1 / (p : ℝ) := by
  have : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have : 1 / (p : ℝ) < 1 := by rw [div_lt_one (by linarith)]; exact this
  linarith

lemma h_pos {T : Finset ℕ} (hT : ∀ p ∈ T, p.Prime) : 0 < h T :=
  Finset.prod_pos fun p hp => one_sub_inv_pos (hT p hp)

lemma w_ge_one {T : Finset ℕ} (hT : ∀ p ∈ T, p.Prime) : 1 ≤ w T := by
  unfold w
  induction T using Finset.induction_on with
  | empty => simp
  | insert q T hq ih =>
    rw [Finset.prod_insert hq]
    have h1 := ih (fun p hp => hT p (mem_insert_of_mem hp))
    have : (2 : ℝ) ≤ q := by exact_mod_cast (hT q (mem_insert_self q T)).two_le
    nlinarith

lemma not_mem_Z_zero (N : ℕ) (T : Finset ℕ) (c : ℝ) : 0 ∉ Z N T c := by
  simp [Z]

lemma Tn_mul_of_dvd {N p m : ℕ} (hp : p ∈ primesTo N) (hpm : p ∣ m) : Tn N (p * m) = Tn N m := by
  ext q
  simp only [Tn, Finset.mem_filter]
  constructor
  · rintro ⟨hq, hqd⟩
    refine ⟨hq, ?_⟩
    rcases (Nat.Prime.dvd_mul (prime_of_mem_primesTo hq)).mp hqd with h1 | h1
    · have := (Nat.prime_dvd_prime_iff_eq (prime_of_mem_primesTo hq) (prime_of_mem_primesTo hp)).mp h1
      subst this; exact hpm
    · exact h1
  · rintro ⟨hq, hqd⟩; exact ⟨hq, Dvd.dvd.mul_left hqd p⟩

lemma Tn_mul_of_not_dvd {N p m : ℕ} (hp : p ∈ primesTo N) :
    Tn N (p * m) = insert p (Tn N m) := by
  ext q
  simp only [Tn, Finset.mem_filter, Finset.mem_insert]
  constructor
  · rintro ⟨hq, hqd⟩
    rcases (Nat.Prime.dvd_mul (prime_of_mem_primesTo hq)).mp hqd with h1 | h1
    · left
      exact (Nat.prime_dvd_prime_iff_eq (prime_of_mem_primesTo hq) (prime_of_mem_primesTo hp)).mp h1
    · right; exact ⟨hq, h1⟩
  · rintro (rfl | ⟨hq, hqd⟩)
    · exact ⟨hp, dvd_mul_right _ _⟩
    · exact ⟨hq, Dvd.dvd.mul_left hqd p⟩

lemma mem_Tn {N p n : ℕ} : p ∈ Tn N n ↔ p ∈ primesTo N ∧ p ∣ n := Finset.mem_filter

/-- Membership of `p m` in `Z_T(c)`, for `p ∈ T`. -/
lemma mul_mem_Z {N p : ℕ} {T : Finset ℕ} (hT : T ⊆ primesTo N) (hpT : p ∈ T) (c : ℝ) (m : ℕ) :
    p * m ∈ Z N T c ↔ (m ∈ Z N T c ∨ m ∈ Z N (T.erase p) (c / (1 - 1 / (p : ℝ)))) := by
  have hpQ := hT hpT
  have hp := prime_of_mem_primesTo hpQ
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hpos := one_sub_inv_pos hp
  by_cases hpm : p ∣ m
  · rw [show Z N T c = {n | Tn N n = T ∧ (φ n : ℝ) < c * n} from rfl]
    simp only [Z, Set.mem_ofPred_eq, Tn_mul_of_dvd hpQ hpm]
    have hne : Tn N m ≠ T.erase p := by
      intro h'
      have : p ∈ Tn N m := mem_Tn.mpr ⟨hpQ, hpm⟩
      rw [h'] at this; simp at this
    rw [Nat.totient_mul_of_prime_of_dvd hp hpm]
    push_cast
    have hp0 : (0 : ℝ) < p := by linarith
    constructor
    · rintro ⟨h1, h2⟩
      left; exact ⟨h1, by nlinarith⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact ⟨h1, by nlinarith⟩
      · exact absurd h1 hne
  · simp only [Z, Set.mem_ofPred_eq, Tn_mul_of_not_dvd (m := m) hpQ]
    have hpn : p ∉ Tn N m := fun h' => hpm (mem_Tn.mp h').2
    have hcop : Nat.Coprime p m := (Nat.Prime.coprime_iff_not_dvd hp).mpr hpm
    rw [Nat.totient_mul hcop, Nat.totient_prime hp]
    have hins : insert p (Tn N m) = T ↔ Tn N m = T.erase p := by
      constructor
      · rintro rfl; rw [Finset.erase_insert hpn]
      · rintro h'; rw [h', Finset.insert_erase hpT]
    rw [hins]
    have hTm : Tn N m ≠ T := fun h' => hpn (h' ▸ hpT)
    have hcast : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
      rw [Nat.cast_sub hp.one_lt.le]; simp
    push_cast [hcast]
    have hp0 : (0 : ℝ) < p := by linarith
    have hkey : ((p : ℝ) - 1) * φ m < c * (p * m) ↔ (φ m : ℝ) < c / (1 - 1 / p) * m := by
      have : c / (1 - 1 / (p : ℝ)) = c * p / (p - 1) := by
        field_simp
      rw [this, div_mul_eq_mul_div, lt_div_iff₀ (by linarith)]
      constructor <;> intro h' <;> linarith
    constructor
    · rintro ⟨h1, h2⟩; right; exact ⟨h1, hkey.mp (by linarith)⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact absurd h1 hTm
      · exact ⟨h1, by have := hkey.mpr h2; linarith⟩

lemma Z_selfsim {N p : ℕ} {T : Finset ℕ} (hT : T ⊆ primesTo N) (hpT : p ∈ T) (c : ℝ) (n : ℕ) :
    n ∈ Z N T c ↔ p ∣ n ∧ (n / p ∈ Z N T c ∨ n / p ∈ Z N (T.erase p) (c / (1 - 1 / (p : ℝ)))) := by
  have hpQ := hT hpT
  constructor
  · intro hn
    have hpn : p ∣ n := by
      have : p ∈ Tn N n := by rw [hn.1]; exact hpT
      exact (mem_Tn.mp this).2
    refine ⟨hpn, ?_⟩
    rw [← mul_mem_Z hT hpT c (n / p), Nat.mul_div_cancel' hpn]
    exact hn
  · rintro ⟨hpn, h'⟩
    rw [← mul_mem_Z hT hpT c (n / p), Nat.mul_div_cancel' hpn] at h'
    exact h'

lemma Z_disjoint_erase {N p : ℕ} {T : Finset ℕ} (hpT : p ∈ T) (c c' : ℝ) :
    Disjoint (Z N T c) (Z N (T.erase p) c') := by
  rw [Set.disjoint_left]
  rintro n ⟨h1, -⟩ ⟨h2, -⟩
  rw [h1] at h2
  have : p ∈ T.erase p := h2 ▸ hpT
  simp at this

/-- **Self-similarity**: `d Z_T(c) = d Z_{T∖p}(c/(1−1/p)) / (p − 1)`. -/
lemma hd_Z_insert {N p : ℕ} {T : Finset ℕ} (hT : T ⊆ primesTo N) (hpT : p ∈ T) (c : ℝ) {u : ℝ}
    (hu : (Z N (T.erase p) (c / (1 - 1 / (p : ℝ)))).HasDensity u) :
    (Z N T c).HasDensity (u / ((p : ℝ) - 1)) :=
  hd_selfsim (prime_of_mem_primesTo (hT hpT)).two_le (Z_selfsim hT hpT c) (Z_disjoint_erase hpT _ _) hu


/-! ### 3. Base case: integers with no prime factor `≤ N` -/

lemma cnt_eq_card (A : Set ℕ) [DecidablePred (· ∈ A)] (b : ℕ) :
    cnt A b = ((Finset.range b).filter (· ∈ A)).card := by
  unfold cnt
  have : A ∩ Set.Iio b = ↑((Finset.range b).filter (· ∈ A)) := by ext n; simp [and_comm]
  rw [this, Set.ncard_coe_finset]

lemma card_coprime_range_mul (P k : ℕ) :
    ((Finset.range (k * P)).filter (P.Coprime ·)).card = k * φ P := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hsplit : Finset.range ((k + 1) * P) = Finset.range (k * P) ∪ Finset.Ico (k * P) (k * P + P) := by
      rw [Finset.range_eq_Ico, Finset.range_eq_Ico, show (k + 1) * P = k * P + P by ring]
      exact (Finset.Ico_union_Ico_eq_Ico (by omega) (by omega)).symm
    rw [hsplit, Finset.filter_union, Finset.card_union_of_disjoint
      (Finset.disjoint_filter_filter (by
        rw [Finset.range_eq_Ico]; exact Finset.Ico_disjoint_Ico_consecutive _ _ _)), ih,
      Nat.filter_coprime_Ico_eq_totient]
    ring

lemma hd_coprime {P : ℕ} (hP : 0 < P) : {n : ℕ | P.Coprime n}.HasDensity ((φ P : ℝ) / P) := by
  rw [hasDensity_iff]
  have hP' : (0 : ℝ) < P := by exact_mod_cast hP
  have hcnt : ∀ b, cnt {n : ℕ | P.Coprime n} b = ((Finset.range b).filter (P.Coprime ·)).card := by
    intro b; rw [cnt_eq_card]; rfl
  have hlo : ∀ b : ℕ, ((b / P : ℕ) : ℝ) * φ P ≤ cnt {n : ℕ | P.Coprime n} b := by
    intro b
    rw [hcnt, ← Nat.cast_mul, ← card_coprime_range_mul]
    exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _
      (Finset.range_subset_range.mpr (Nat.div_mul_le_self b P)))
  have hup : ∀ b : ℕ, (cnt {n : ℕ | P.Coprime n} b : ℝ) ≤ ((b / P + 1 : ℕ) : ℝ) * φ P := by
    intro b
    rw [hcnt, ← Nat.cast_mul, ← card_coprime_range_mul]
    exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _
      (Finset.range_subset_range.mpr (by
        have := Nat.lt_div_mul_add (a := b) hP
        rw [add_mul, one_mul]; omega)))
  have hφ : (0 : ℝ) ≤ φ P := Nat.cast_nonneg _
  have hL : Tendsto (fun b : ℕ => (φ P : ℝ) / P - φ P * (1 / (b : ℝ))) atTop (𝓝 ((φ P : ℝ) / P)) := by
    simpa using (tendsto_const_nhds (x := (φ P : ℝ) / P)).sub
      ((tendsto_const_nhds (x := (φ P : ℝ))).mul tendsto_one_div_atTop_nhds_zero_nat)
  have hU : Tendsto (fun b : ℕ => (φ P : ℝ) / P + φ P * (1 / (b : ℝ))) atTop (𝓝 ((φ P : ℝ) / P)) := by
    simpa using (tendsto_const_nhds (x := (φ P : ℝ) / P)).add
      ((tendsto_const_nhds (x := (φ P : ℝ))).mul tendsto_one_div_atTop_nhds_zero_nat)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hL hU ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with b hb
    have hb' : (0 : ℝ) < b := by exact_mod_cast hb
    rw [le_div_iff₀ hb']
    have h1 := hlo b
    have h2 : (b : ℝ) / P - 1 ≤ ((b / P : ℕ) : ℝ) := by
      have := Nat.lt_div_mul_add (a := b) hP
      have : (b : ℝ) < ((b / P : ℕ) : ℝ) * P + P := by exact_mod_cast this
      rw [div_sub_one hP'.ne', div_le_iff₀ hP']; linarith
    have : ((φ P : ℝ) / P - φ P * (1 / b)) * b = ((b : ℝ) / P - 1) * φ P := by
      field_simp
    rw [this]
    nlinarith
  · filter_upwards [eventually_gt_atTop 0] with b hb
    have hb' : (0 : ℝ) < b := by exact_mod_cast hb
    rw [div_le_iff₀ hb']
    have h1 := hup b
    have h2 : ((b / P + 1 : ℕ) : ℝ) ≤ (b : ℝ) / P + 1 := by
      push_cast; have := (Nat.cast_div_le (m := b) (n := P) (α := ℝ)); linarith
    have : ((φ P : ℝ) / P + φ P * (1 / b)) * b = ((b : ℝ) / P + 1) * φ P := by
      field_simp
    rw [this]
    nlinarith

/-- Integers with no prime factor `≤ N`. -/
def C0 (N : ℕ) : Set ℕ := {n | Tn N n = ∅}

lemma C0_eq (N : ℕ) : C0 N = {n : ℕ | (bigP N).Coprime n} := by
  ext n
  simp only [C0, Set.mem_ofPred_eq, bigP, Nat.coprime_prod_left_iff, Tn, Finset.filter_eq_empty_iff]
  constructor
  · intro h p hp
    exact (Nat.Prime.coprime_iff_not_dvd (prime_of_mem_primesTo hp)).mpr (h hp)
  · intro h p hp
    exact (Nat.Prime.coprime_iff_not_dvd (prime_of_mem_primesTo hp)).mp (h p hp)

lemma hd_C0 (N : ℕ) : (C0 N).HasDensity (rho N) := by
  rw [C0_eq]
  have h := hd_coprime (bigP_pos N)
  have hP : ((bigP N : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (bigP_pos N).ne'
  rwa [totient_bigP, mul_div_cancel_left₀ _ hP] at h

lemma two_mem_primesTo {N : ℕ} (hN : 2 ≤ N) : 2 ∈ primesTo N :=
  Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le _, hN⟩, Nat.prime_two⟩

lemma Z_empty_eq_C0 {N : ℕ} (hN : 2 ≤ N) {c : ℝ} (hc : 1 < c) : Z N ∅ c = C0 N := by
  ext n
  simp only [Z, C0, Set.mem_ofPred_eq]
  constructor
  · exact fun h => h.1
  · intro h
    refine ⟨h, ?_⟩
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exfalso
      have : 2 ∈ Tn N 0 := mem_Tn.mpr ⟨two_mem_primesTo hN, dvd_zero 2⟩
      rw [h] at this; simp at this
    · have h1 : (φ n : ℝ) ≤ n := by exact_mod_cast Nat.totient_le n
      have h2 : (0 : ℝ) < n := by exact_mod_cast hn
      nlinarith

lemma Z_subset_C0 (N : ℕ) (c : ℝ) : Z N ∅ c ⊆ C0 N := fun _ h => h.1

lemma Z_mono (N : ℕ) (T : Finset ℕ) {c c' : ℝ} (hcc : c ≤ c') : Z N T c ⊆ Z N T c' := by
  rintro n ⟨h1, h2⟩
  refine ⟨h1, lt_of_lt_of_le h2 ?_⟩
  exact mul_le_mul_of_nonneg_right hcc (Nat.cast_nonneg n)

lemma Z_nonpos (N : ℕ) (T : Finset ℕ) {c : ℝ} (hc : c ≤ 0) : Z N T c = ∅ := by
  ext n
  simp only [Z, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
  intro _
  have : c * n ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hc (Nat.cast_nonneg n)
  have : (0 : ℝ) ≤ φ n := Nat.cast_nonneg _
  linarith

lemma S_eq_iUnion (N : ℕ) (c : ℝ) : S c = ⋃ T ∈ (primesTo N).powerset, Z N T c := by
  ext n
  simp only [S, Z, Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_powerset, exists_prop]
  constructor
  · intro h; exact ⟨Tn N n, Finset.filter_subset _ _, rfl, h⟩
  · rintro ⟨T, -, -, h⟩; exact h

lemma Z_disjoint (N : ℕ) {T T' : Finset ℕ} (hTT : T ≠ T') (c c' : ℝ) : Disjoint (Z N T c) (Z N T' c') := by
  rw [Set.disjoint_left]
  rintro n ⟨h1, -⟩ ⟨h2, -⟩
  exact hTT (h1.symm.trans h2)

/-! ### 4. Every `Z_T(c)` has a density -/

section Exist

variable {N : ℕ} (hN : 2 ≤ N) (hS : ∀ c : ℝ, ∃ v, (S c).HasDensity v)
include hN

lemma one_add_le_of_mem {p : ℕ} (hp : p ∈ primesTo N) : (1 + 1 / (N : ℝ)) * (1 - 1 / p) ≤ 1 := by
  have hpN : p ≤ N := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (prime_of_mem_primesTo hp).two_le
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hpN' : (p : ℝ) ≤ N := by exact_mod_cast hpN
  have key : (1 + 1 / (N : ℝ)) * (1 - 1 / p) = 1 - ((N : ℝ) - p + 1) / (N * p) := by
    field_simp; ring
  rw [key]
  have : 0 ≤ ((N : ℝ) - p + 1) / (N * p) := div_nonneg (by linarith) (by positivity)
  linarith

lemma base_exists : ∀ T ⊆ primesTo N, ∀ c : ℝ, 1 < c → ∃ v, (Z N T c).HasDensity v := by
  intro T
  induction T using Finset.induction_on with
  | empty => intro _ c hc; exact ⟨rho N, (Z_empty_eq_C0 hN hc) ▸ hd_C0 N⟩
  | insert p T hp ih =>
    intro hT c hc
    have hpQ := hT (mem_insert_self p T)
    have hpos := one_sub_inv_pos (prime_of_mem_primesTo hpQ)
    have hlt : 1 - 1 / (p : ℝ) ≤ 1 := by
      have : (0 : ℝ) ≤ 1 / p := by positivity
      linarith
    have hc' : 1 < c / (1 - 1 / (p : ℝ)) := by
      rw [lt_div_iff₀ hpos]; nlinarith
    obtain ⟨u, hu⟩ := ih ((Finset.subset_insert p T).trans hT) _ hc'
    rw [← Finset.erase_insert hp] at hu
    exact ⟨_, hd_Z_insert hT (mem_insert_self p T) c hu⟩

include hS in
lemma level_exists : ∀ j : ℕ, ∀ c : ℝ, 1 < c * (1 + 1 / (N : ℝ)) ^ j →
    ∀ T ⊆ primesTo N, ∃ v, (Z N T c).HasDensity v := by
  intro j
  induction j with
  | zero => intro c hc T hT; simp at hc; exact base_exists hN T hT c hc
  | succ j ih =>
    intro c hc T hT
    have hq : 1 < 1 + 1 / (N : ℝ) := lt_add_of_pos_right 1 (by positivity)
    have hc0 : 0 < c := by
      by_contra h0; push_neg at h0
      have : c * (1 + 1 / (N : ℝ)) ^ (j + 1) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg h0 (by positivity)
      linarith
    -- every nonempty `T` from one level down
    have hne : ∀ T ⊆ primesTo N, T ≠ ∅ → ∃ v, (Z N T c).HasDensity v := by
      intro T hT hT0
      obtain ⟨p, hpT⟩ := Finset.nonempty_iff_ne_empty.mpr hT0
      have hpQ := hT hpT
      have hpos := one_sub_inv_pos (prime_of_mem_primesTo hpQ)
      have hc' : 1 < c / (1 - 1 / (p : ℝ)) * (1 + 1 / (N : ℝ)) ^ j := by
        have h1 := one_add_le_of_mem hN hpQ
        have h2 : c * (1 + 1 / (N : ℝ)) ≤ c / (1 - 1 / (p : ℝ)) := by
          rw [le_div_iff₀ hpos]; nlinarith
        calc 1 < c * (1 + 1 / (N : ℝ)) ^ (j + 1) := hc
          _ = c * (1 + 1 / (N : ℝ)) * (1 + 1 / (N : ℝ)) ^ j := by ring
          _ ≤ c / (1 - 1 / (p : ℝ)) * (1 + 1 / (N : ℝ)) ^ j := by gcongr
      obtain ⟨u, hu⟩ := ih _ hc' (T.erase p) ((Finset.erase_subset p T).trans hT)
      exact ⟨_, hd_Z_insert hT hpT c hu⟩
    by_cases hT0 : T ≠ ∅
    · exact hne T hT hT0
    push_neg at hT0
    subst hT0
    set s := (primesTo N).powerset.erase ∅
    have hs : ∀ T ∈ s, ∃ v, (Z N T c).HasDensity v := fun T hT =>
      hne T (Finset.mem_powerset.mp (Finset.mem_of_mem_erase hT)) (Finset.ne_of_mem_erase hT)
    choose! d hd using hs
    have hU := hd_biUnion s (fun T => Z N T c) d hd
      (fun i _ j _ hij => Z_disjoint N hij c c)
    obtain ⟨v, hv⟩ := hS c
    have hsub : (⋃ T ∈ s, Z N T c) ⊆ S c := by
      intro n hn
      rw [S_eq_iUnion N c]
      simp only [Set.mem_iUnion, exists_prop] at hn ⊢
      obtain ⟨T, hT, hn⟩ := hn
      exact ⟨T, Finset.mem_of_mem_erase hT, hn⟩
    have heq : Z N ∅ c = S c \ ⋃ T ∈ s, Z N T c := by
      ext n
      constructor
      · intro hn
        refine ⟨hn.2, ?_⟩
        simp only [Set.mem_iUnion, exists_prop, not_exists, not_and]
        intro T hT hnT
        exact Z_disjoint N (Finset.ne_of_mem_erase hT).symm c c |>.ne_of_mem hn hnT rfl
      · rintro ⟨hn, hn'⟩
        rw [S_eq_iUnion N c] at hn
        simp only [Set.mem_iUnion, exists_prop] at hn hn'
        obtain ⟨T, hT, hnT⟩ := hn
        by_cases h0 : T = ∅
        · exact h0 ▸ hnT
        · exact absurd ⟨T, Finset.mem_erase.mpr ⟨h0, hT⟩, hnT⟩ hn'
    exact ⟨_, heq ▸ hd_diff hv hU hsub⟩

include hS in
lemma Z_exists (T : Finset ℕ) (hT : T ⊆ primesTo N) (c : ℝ) : ∃ v, (Z N T c).HasDensity v := by
  by_cases hc : c ≤ 0
  · exact ⟨0, (Z_nonpos N T hc) ▸ hd_empty⟩
  push_neg at hc
  have hq : 1 < 1 + 1 / (N : ℝ) := lt_add_of_pos_right 1 (by positivity)
  obtain ⟨j, hj⟩ := ((tendsto_pow_atTop_atTop_of_one_lt hq).eventually
    (eventually_gt_atTop (1 / c))).exists
  refine level_exists hN hS j c ?_ T hT
  rw [div_lt_iff₀ hc] at hj; linarith

end Exist

open Classical in
/-- `G(c) = d Z_∅(c)` (junk value `0` if it does not exist). -/
def G (N : ℕ) (c : ℝ) : ℝ := if h : ∃ v, (Z N ∅ c).HasDensity v then h.choose else 0

section Closed

variable {N : ℕ} (hN : 2 ≤ N) (hS : ∀ c : ℝ, ∃ v, (S c).HasDensity v)
include hN hS

lemma hd_G (c : ℝ) : (Z N ∅ c).HasDensity (G N c) := by
  have h := Z_exists hN hS ∅ (Finset.empty_subset _) c
  rw [G, dif_pos h]; exact h.choose_spec

lemma G_mono {c c' : ℝ} (hcc : c ≤ c') : G N c ≤ G N c' :=
  hd_le (hd_G hN hS c) (hd_G hN hS c') (Z_mono N ∅ hcc)

lemma G_le_rho (c : ℝ) : G N c ≤ rho N := hd_le (hd_G hN hS c) (hd_C0 N) (Z_subset_C0 N c)

/-- **Closed form**: `d Z_T(c) = G(c/h_T)/w_T`. -/
lemma hd_Z_closed : ∀ T ⊆ primesTo N, ∀ c : ℝ, (Z N T c).HasDensity (G N (c / h T) / w T) := by
  intro T
  induction T using Finset.induction_on with
  | empty => intro _ c; simpa [h, w] using hd_G hN hS c
  | insert p T hp ih =>
    intro hT c
    have hpQ := hT (mem_insert_self p T)
    have hu := ih ((Finset.subset_insert p T).trans hT) (c / (1 - 1 / (p : ℝ)))
    rw [← Finset.erase_insert hp] at hu
    have := hd_Z_insert hT (mem_insert_self p T) c hu
    rw [Finset.erase_insert hp] at this
    convert this using 1
    rw [h, w, Finset.prod_insert hp, Finset.prod_insert hp, div_div, ← h, ← w, div_div]
    ring_nf

/-- `f(c) = ∑_T G(c/h_T)/w_T` (as densities of `S(c)`). -/
lemma hd_S_sum (c : ℝ) :
    (S c).HasDensity (∑ T ∈ (primesTo N).powerset, G N (c / h T) / w T) := by
  rw [S_eq_iUnion N c]
  exact hd_biUnion _ (fun T => Z N T c) _
    (fun T hT => hd_Z_closed hN hS T (Finset.mem_powerset.mp hT) c)
    (fun i _ j _ hij => Z_disjoint N hij c c)

end Closed


/-! ### 5. The products `h_T` are pairwise distinct -/

lemma prod_anti {s t : Finset ℕ} (hst : s ⊆ t) (ht : ∀ p ∈ t, p.Prime) :
    ∏ p ∈ t, (1 - 1 / (p : ℝ)) ≤ ∏ p ∈ s, (1 - 1 / (p : ℝ)) := by
  rw [← Finset.prod_sdiff hst]
  have h0 : 0 ≤ ∏ p ∈ s, (1 - 1 / (p : ℝ)) :=
    Finset.prod_nonneg fun p hp => (one_sub_inv_pos (ht p (hst hp))).le
  have h1 : ∏ p ∈ t \ s, (1 - 1 / (p : ℝ)) ≤ 1 :=
    Finset.prod_le_one₀ (fun p hp => (one_sub_inv_pos (ht p (Finset.sdiff_subset hp))).le)
      (fun p _ => by have : (0 : ℝ) ≤ 1 / p := by positivity
                     linarith)
  nlinarith

lemma h_eq_totient {A : Finset ℕ} (hA : ∀ p ∈ A, p.Prime) :
    h A = (φ (∏ p ∈ A, p) : ℝ) / (∏ p ∈ A, p : ℕ) := by
  have hpos : 0 < ∏ p ∈ A, p := Finset.prod_pos fun p hp => (hA p hp).pos
  rw [totient_eq_mul_prod, Nat.primeFactors_prod hA, h]
  have : ((∏ p ∈ A, p : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hpos.ne'
  field_simp

lemma eq_empty_of_h_eq {A B : Finset ℕ} (hA : ∀ p ∈ A, p.Prime) (hB : ∀ p ∈ B, p.Prime)
    (hAB : Disjoint A B) (heq : h A = h B) : A = ∅ := by
  set a := ∏ p ∈ A, p
  set b := ∏ p ∈ B, p
  have ha : 0 < a := Finset.prod_pos fun p hp => (hA p hp).pos
  have hb : 0 < b := Finset.prod_pos fun p hp => (hB p hp).pos
  have hcross : φ a * b = φ b * a := by
    rw [h_eq_totient hA, h_eq_totient hB,
      div_eq_div_iff (by exact_mod_cast ha.ne') (by exact_mod_cast hb.ne')] at heq
    exact_mod_cast heq
  have hcop : Nat.Coprime a b :=
    Nat.Coprime.prod_left fun p hp => Nat.Coprime.prod_right fun q hq =>
      (Nat.coprime_primes (hA p hp) (hB q hq)).mpr (fun hpq => by
        subst hpq; exact Finset.disjoint_left.mp hAB hp hq)
  have hdvd : a ∣ φ a * b := by rw [hcross]; exact dvd_mul_left a _
  have ha1 : a ∣ φ a := hcop.dvd_of_dvd_mul_right hdvd
  have hle : a ≤ φ a := Nat.le_of_dvd (Nat.totient_pos.mpr ha) ha1
  have ha_one : a = 1 := by
    by_contra hne
    have : 1 < a := by omega
    have := Nat.totient_lt a this
    omega
  rw [Finset.eq_empty_iff_forall_notMem]
  intro p hp
  have : p ∣ a := Finset.dvd_prod_of_mem _ hp
  rw [ha_one] at this
  exact (hA p hp).one_lt.ne' (Nat.dvd_one.mp this)

lemma h_inj {T T' : Finset ℕ} (hT : ∀ p ∈ T, p.Prime) (hT' : ∀ p ∈ T', p.Prime) (heq : h T = h T') :
    T = T' := by
  have e1 : h T = h (T \ T') * h (T ∩ T') := by
    rw [h, h, h, ← Finset.prod_sdiff (Finset.inter_subset_left (s₁ := T) (s₂ := T')),
      Finset.sdiff_inter_self_left]
  have e2 : h T' = h (T' \ T) * h (T ∩ T') := by
    have : T' \ (T ∩ T') = T' \ T := by ext x; simp
    rw [h, h, h, ← Finset.prod_sdiff (Finset.inter_subset_right (s₁ := T) (s₂ := T')), this]
  have hC : 0 < h (T ∩ T') := h_pos fun p hp => hT p (Finset.mem_inter.mp hp).1
  have hAB : h (T \ T') = h (T' \ T) := by
    rw [e1, e2] at heq; exact mul_right_cancel₀ hC.ne' heq
  have hd : Disjoint (T \ T') (T' \ T) := by
    rw [Finset.disjoint_left]; intro x hx hx'; simp at hx hx'; exact hx.2 hx'.1
  have hA := eq_empty_of_h_eq (fun p hp => hT p (Finset.sdiff_subset hp))
    (fun p hp => hT' p (Finset.sdiff_subset hp)) hd hAB
  have hB := eq_empty_of_h_eq (fun p hp => hT' p (Finset.sdiff_subset hp))
    (fun p hp => hT p (Finset.sdiff_subset hp)) hd.symm hAB.symm
  exact Finset.Subset.antisymm (Finset.sdiff_eq_empty_iff_subset.mp hA)
    (Finset.sdiff_eq_empty_iff_subset.mp hB)

/-! ### 6. The band bound -/

section Band

variable {N : ℕ} (hN : 2 ≤ N) (hS : ∀ c : ℝ, ∃ v, (S c).HasDensity v)
include hN hS

lemma band_le {c : ℝ} (hc : 0 < c) : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
    ∑ T ∈ (primesTo N).powerset, (G N ((c + ε) / h T) - G N ((c - ε) / h T)) ≤ rho N := by
  set P := (primesTo N).powerset
  have hprime : ∀ T ∈ P, ∀ p ∈ T, p.Prime := fun T hT p hp =>
    prime_of_mem_primesTo (Finset.mem_powerset.mp hT hp)
  have tp : ∀ T : Finset ℕ, Tendsto (fun ε : ℝ => (c + ε) / h T) (𝓝[>] 0) (𝓝 (c / h T)) := by
    intro T
    have : Continuous (fun ε : ℝ => (c + ε) / h T) := (continuous_const.add continuous_id).div_const _
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  have tm : ∀ T : Finset ℕ, Tendsto (fun ε : ℝ => (c - ε) / h T) (𝓝[>] 0) (𝓝 (c / h T)) := by
    intro T
    have : Continuous (fun ε : ℝ => (c - ε) / h T) := (continuous_const.sub continuous_id).div_const _
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  have hpair : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ TT ∈ P ×ˢ P, TT.1 ≠ TT.2 →
      ((c + ε) / h TT.1 ≤ (c - ε) / h TT.2 ∨ (c + ε) / h TT.2 ≤ (c - ε) / h TT.1) := by
    rw [Filter.eventually_all_finset]
    rintro ⟨T, T'⟩ hTT
    obtain ⟨hT, hT'⟩ := Finset.mem_product.mp hTT
    by_cases he : T = T'
    · exact Eventually.of_forall (fun _ h' => absurd he h')
    have h1 := h_pos (hprime T hT)
    have h2 := h_pos (hprime T' hT')
    have hne : c / h T ≠ c / h T' := by
      intro hh
      apply he
      apply h_inj (hprime T hT) (hprime T' hT')
      rw [div_eq_div_iff h1.ne' h2.ne'] at hh
      exact (mul_left_cancel₀ hc.ne' hh).symm
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · filter_upwards [(tp T).eventually_lt (tm T') hlt] with ε hε _
      left; exact hε.le
    · filter_upwards [(tp T').eventually_lt (tm T) hlt] with ε hε _
      right; exact hε.le
  filter_upwards [hpair, self_mem_nhdsWithin] with ε hε hε0
  have hε0' : (0 : ℝ) < ε := hε0
  set Y : Finset ℕ → Set ℕ := fun T => Z N ∅ ((c + ε) / h T) \ Z N ∅ ((c - ε) / h T)
  have hY : ∀ T ∈ P, (Y T).HasDensity (G N ((c + ε) / h T) - G N ((c - ε) / h T)) := by
    intro T hT
    exact hd_diff (hd_G hN hS _) (hd_G hN hS _) (Z_mono N ∅
      (div_le_div_of_nonneg_right (by linarith) (h_pos (hprime T hT)).le))
  have hdisj : ∀ T ∈ P, ∀ T' ∈ P, T ≠ T' → Disjoint (Y T) (Y T') := by
    intro T hT T' hT' hne
    rw [Set.disjoint_left]
    rintro n ⟨⟨hn0, hn1⟩, hn2⟩ ⟨⟨-, hn3⟩, hn4⟩
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    rcases hε (T, T') (Finset.mem_product.mpr ⟨hT, hT'⟩) hne with hle | hle
    · apply hn4
      exact ⟨hn0, lt_of_lt_of_le hn1 (mul_le_mul_of_nonneg_right hle hn)⟩
    · apply hn2
      exact ⟨hn0, lt_of_lt_of_le hn3 (mul_le_mul_of_nonneg_right hle hn)⟩
  have hU := hd_biUnion P Y _ hY hdisj
  have hsub : (⋃ T ∈ P, Y T) ⊆ C0 N := by
    intro n hn
    simp only [Set.mem_iUnion, exists_prop] at hn
    obtain ⟨T, -, hnT⟩ := hn
    exact hnT.1.1
  exact hd_le hU (hd_C0 N) hsub

lemma sum_diff_le {c ε : ℝ} (hε : 0 ≤ ε) :
    (∑ T ∈ (primesTo N).powerset, G N ((c + ε) / h T) / w T) -
      ∑ T ∈ (primesTo N).powerset, G N ((c - ε) / h T) / w T ≤
    ∑ T ∈ (primesTo N).powerset, (G N ((c + ε) / h T) - G N ((c - ε) / h T)) := by
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro T hT
  have hprime : ∀ p ∈ T, p.Prime := fun p hp => prime_of_mem_primesTo (Finset.mem_powerset.mp hT hp)
  rw [← sub_div]
  apply div_le_self _ (w_ge_one hprime)
  exact sub_nonneg.mpr (G_mono hN hS (div_le_div_of_nonneg_right (by linarith) (h_pos hprime).le))

end Band

/-! ### 7. Near `c = 0`: Markov on the large prime factors -/

/-- `s_Y(n) = ∑_{p ∣ n, p > Y} 1/p`. -/
def sY (Y n : ℕ) : ℝ := ∑ p ∈ n.primeFactors.filter (fun p => ¬ p ≤ Y), 1 / (p : ℝ)

lemma sum_sY_le (Y M : ℕ) (hY : 1 ≤ Y) : ∑ n ∈ Finset.Ioc 0 M, sY Y n ≤ 2 * M / Y := by
  set A := Finset.Ioc 0 M
  set T := (Finset.Ioc Y M).filter Nat.Prime
  have hstep : ∀ k ∈ A, sY Y k ≤ ∑ p ∈ T, (if p ∣ k then 1 / (p : ℝ) else 0) := by
    intro k hk
    have hkM : k ≤ M := (Finset.mem_Ioc.mp hk).2
    have hsub : k.primeFactors.filter (fun p => ¬ p ≤ Y) ⊆ T := by
      intro p hp
      have hp' := Finset.mem_filter.mp hp
      refine Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega, ?_⟩,
        Nat.prime_of_mem_primeFactors hp'.1⟩
      exact (Nat.le_of_mem_primeFactors hp'.1).trans hkM
    calc sY Y k
        = ∑ p ∈ k.primeFactors.filter (fun p => ¬ p ≤ Y), (if p ∣ k then 1 / (p : ℝ) else 0) :=
          Finset.sum_congr rfl fun p hp => by
            rw [if_pos (Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hp).1)]
      _ ≤ ∑ p ∈ T, (if p ∣ k then 1 / (p : ℝ) else 0) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun p _ _ => by positivity
  calc ∑ k ∈ A, sY Y k
      ≤ ∑ k ∈ A, ∑ p ∈ T, (if p ∣ k then 1 / (p : ℝ) else 0) := Finset.sum_le_sum hstep
    _ = ∑ p ∈ T, ∑ k ∈ A, (if p ∣ k then 1 / (p : ℝ) else 0) := Finset.sum_comm
    _ ≤ ∑ p ∈ T, (M : ℝ) * ((p : ℝ) ^ 2)⁻¹ := by
        apply Finset.sum_le_sum
        intro p hp
        have hp0 : (0 : ℝ) < p := by
          exact_mod_cast (Finset.mem_filter.mp hp).2.pos
        rw [← Finset.sum_filter]
        have hcard : ((A.filter (p ∣ ·)).card : ℝ) ≤ (M : ℝ) / p := by
          have h1 := Nat.Ioc_filter_dvd_card_eq_div M p
          calc ((A.filter (p ∣ ·)).card : ℝ) = ((M / p : ℕ) : ℝ) := by exact_mod_cast h1
            _ ≤ (M : ℝ) / p := Nat.cast_div_le
        rw [Finset.sum_const, nsmul_eq_mul]
        calc ((A.filter (p ∣ ·)).card : ℝ) * (1 / (p : ℝ))
            ≤ (M : ℝ) / p * (1 / (p : ℝ)) :=
              mul_le_mul_of_nonneg_right hcard (by positivity)
          _ = (M : ℝ) * ((p : ℝ) ^ 2)⁻¹ := by field_simp
    _ = (M : ℝ) * ∑ p ∈ T, ((p : ℝ) ^ 2)⁻¹ := by rw [Finset.mul_sum]
    _ ≤ (M : ℝ) * ∑ i ∈ Finset.Ioo Y (M + 1), ((i : ℝ) ^ 2)⁻¹ := by
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg M)
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro p hp
          have := Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1
          exact Finset.mem_Ioo.mpr ⟨this.1, by omega⟩
        · intro i _ _; positivity
    _ ≤ (M : ℝ) * (2 / (Y + 1)) :=
        mul_le_mul_of_nonneg_left (sum_Ioo_inv_sq_le Y (M + 1)) (Nat.cast_nonneg M)
    _ ≤ 2 * M / Y := by
        have hY0 : (0 : ℝ) < Y := by exact_mod_cast hY
        rw [mul_div_assoc', div_le_div_iff₀ (by positivity) hY0]
        nlinarith [Nat.cast_nonneg (α := ℝ) M]

lemma rho_pos (Y : ℕ) : 0 < rho Y := Finset.prod_pos fun p hp => one_sub_inv_pos (prime_of_mem_primesTo hp)

lemma totient_ge (Y n : ℕ) : (n : ℝ) * (rho Y * (1 - sY Y n)) ≤ φ n := by
  rw [totient_eq_mul_prod]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg n)
  have hpr : ∀ p ∈ n.primeFactors, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors hp
  rw [← Finset.prod_filter_mul_prod_filter_not n.primeFactors (fun p => p ≤ Y)]
  set P1 := ∏ p ∈ n.primeFactors.filter (fun p => p ≤ Y), (1 - 1 / (p : ℝ))
  set P2 := ∏ p ∈ n.primeFactors.filter (fun p => ¬ p ≤ Y), (1 - 1 / (p : ℝ))
  have h1 : rho Y ≤ P1 := by
    apply prod_anti
    · intro p hp
      have hp' := Finset.mem_filter.mp hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le _, hp'.2⟩, hpr p hp'.1⟩
    · intro p hp; exact prime_of_mem_primesTo hp
  have h2 : 1 - sY Y n ≤ P2 := by
    apply one_sub_sum_le_prod
    · intro p _; positivity
    · intro p hp
      have := (hpr p (Finset.mem_filter.mp hp).1).one_lt
      rw [div_le_one (by positivity)]; exact_mod_cast this.le
  have h3 : 0 ≤ P2 := Finset.prod_nonneg fun p hp => (one_sub_inv_pos (hpr p (Finset.mem_filter.mp hp).1)).le
  have h4 := (rho_pos Y).le
  nlinarith

lemma hd_S_small (Y : ℕ) (hY : 1 ≤ Y) {ε v : ℝ} (hε : ε ≤ rho Y / 2) (hv : (S ε).HasDensity v) :
    v ≤ 4 / Y := by
  classical
  rw [hasDensity_iff] at hv
  have hY0 : (0 : ℝ) < Y := by exact_mod_cast hY
  apply le_of_tendsto hv
  filter_upwards [eventually_gt_atTop 0] with b hb
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  rw [div_le_iff₀ hb', cnt_eq_card]
  set B := (Finset.Ioc 0 b).filter (fun n => (1 : ℝ) / 2 ≤ sY Y n)
  have hsub : (Finset.range b).filter (· ∈ S ε) ⊆ B := by
    intro n hn
    obtain ⟨hnb, hnS⟩ := Finset.mem_filter.mp hn
    have hnS' : (φ n : ℝ) < ε * n := hnS
    have hn0 : 0 < n := by
      rcases Nat.eq_zero_or_pos n with rfl | h
      · simp at hnS'
      · exact h
    have hn0' : (0 : ℝ) < n := by exact_mod_cast hn0
    refine Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hn0, (Finset.mem_range.mp hnb).le⟩, ?_⟩
    by_contra hlt
    push_neg at hlt
    have := totient_ge Y n
    have hr := rho_pos Y
    have : (n : ℝ) * (rho Y / 2) < n * (rho Y * (1 - sY Y n)) := by
      apply mul_lt_mul_of_pos_left _ hn0'; nlinarith
    nlinarith
  have hcard : (1 / 2 : ℝ) * B.card ≤ 2 * b / Y := by
    calc (1 / 2 : ℝ) * B.card = ∑ n ∈ B, (1 / 2 : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ n ∈ B, sY Y n := Finset.sum_le_sum fun n hn => (Finset.mem_filter.mp hn).2
      _ ≤ ∑ n ∈ Finset.Ioc 0 b, sY Y n :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun n _ _ => Finset.sum_nonneg fun p _ => by positivity
      _ ≤ 2 * b / Y := sum_sY_le Y b hY
  have h1 : (((Finset.range b).filter (· ∈ S ε)).card : ℝ) ≤ B.card := by
    exact_mod_cast Finset.card_le_card hsub
  have : (B.card : ℝ) ≤ 4 * b / Y := by
    have : (4 : ℝ) * b / Y = 2 * (2 * b / Y) := by ring
    rw [this]; linarith
  calc (((Finset.range b).filter (· ∈ S ε)).card : ℝ) ≤ 4 * b / Y := h1.trans this
    _ = 4 / Y * b := by ring

/-! ### 8. Assembly -/

lemma hd_univ : (Set.univ : Set ℕ).HasDensity 1 := by
  rw [hasDensity_iff]
  have : ∀ b : ℕ, cnt Set.univ b = b := by
    intro b; unfold cnt
    rw [Set.univ_inter, show (Set.Iio b : Set ℕ) = ↑(Finset.range b) by ext; simp,
      Set.ncard_coe_finset, Finset.card_range]
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with b hb
  rw [this]
  have : (b : ℝ) ≠ 0 := by exact_mod_cast hb.ne'
  field_simp

lemma hd_zero : ({0} : Set ℕ).HasDensity 0 := by
  rw [hasDensity_iff]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    tendsto_one_div_atTop_nhds_zero_nat (fun b => by positivity) (fun b => ?_)
  have : cnt {0} b ≤ 1 := by
    unfold cnt
    calc ({0} ∩ Set.Iio b : Set ℕ).ncard ≤ ({0} : Set ℕ).ncard :=
          Set.ncard_le_ncard Set.inter_subset_left (Set.finite_singleton 0)
      _ = 1 := Set.ncard_singleton 0
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · simp
  · have h' : (cnt {0} b : ℝ) ≤ 1 := by
      have h := (Nat.cast_le (α := ℝ)).mpr this
      simpa using h
    exact div_le_div_of_nonneg_right h' (Nat.cast_nonneg _)

lemma S_nonpos {c : ℝ} (hc : c ≤ 0) : S c = ∅ := by
  ext n
  simp only [S, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
  have : c * n ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hc (Nat.cast_nonneg n)
  have : (0 : ℝ) ≤ φ n := Nat.cast_nonneg _
  linarith

lemma S_gt_one {c : ℝ} (hc : 1 < c) : S c = Set.univ \ {0} := by
  ext n
  simp only [S, Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_univ, Set.mem_singleton_iff, true_and]
  constructor
  · rintro h rfl; simp at h
  · intro hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
    have : (φ n : ℝ) ≤ n := by exact_mod_cast Nat.totient_le n
    nlinarith

/-- FC's hypothesis gives a density of `S(c)` for every real `c`. -/
lemma hS_of_hf {f : ℝ → ℝ} (hf : IsDistributionOfPhiRatio f) : ∀ c : ℝ, ∃ v, (S c).HasDensity v := by
  intro c
  by_cases h0 : c < 0
  · exact ⟨0, (S_nonpos h0.le) ▸ hd_empty⟩
  by_cases h1 : 1 < c
  · exact ⟨1 - 0, (S_gt_one h1) ▸ hd_diff hd_univ hd_zero (Set.subset_univ _)⟩
  push_neg at h0 h1
  exact ⟨f c, hf c ⟨h0, h1⟩⟩

lemma exists_rho_lt {δ : ℝ} (hδ : 0 < δ) : ∃ N, 2 ≤ N ∧ rho N < δ := by
  obtain ⟨L, -, hL⟩ := Residual.exists_sprod_lt 0 hδ
  refine ⟨L + 2, by omega, lt_of_le_of_lt ?_ hL⟩
  apply prod_anti
  · intro p hp
    have hp' := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le _,
      by have := (Finset.mem_Ico.mp hp'.1).2; omega⟩, hp'.2⟩
  · intro p hp; exact prime_of_mem_primesTo hp

/-- **R4a.** For every `f` with `IsDistributionOfPhiRatio f`, `f` is continuous on `[0,1]`: the first conjunct of
FC's `IsPurelySingularOn f (Icc 0 1)`. -/
theorem continuousOn (f : ℝ → ℝ) (hf : IsDistributionOfPhiRatio f) : ContinuousOn f (Set.Icc 0 1) := by
  have hS := hS_of_hf hf
  choose F hF using hS
  have hfF : ∀ c ∈ Set.Icc (0 : ℝ) 1, f c = F c := fun c hc => hd_unique (hf c hc) (hF c)
  have hmono : ∀ {x y : ℝ}, x ≤ y → F x ≤ F y := fun {x y} hxy =>
    hd_le (hF x) (hF y) (fun n hn => lt_of_lt_of_le hn
      (mul_le_mul_of_nonneg_right hxy (Nat.cast_nonneg n)))
  have hF0 : F 0 = 0 := hd_unique (hF 0) ((S_nonpos le_rfl) ▸ hd_empty)
  intro c hc
  rw [Metric.continuousWithinAt_iff]
  intro δ hδ
  rcases eq_or_lt_of_le hc.1 with hc0 | hc0
  · -- `c = 0`
    subst hc0
    obtain ⟨Y, hY⟩ := exists_nat_gt (4 / δ)
    have hY1 : 1 ≤ Y := by
      have : (0 : ℝ) < Y := lt_trans (by positivity) hY
      exact_mod_cast this
    have hYδ : 4 / (Y : ℝ) < δ := by
      have hY0 : (0 : ℝ) < Y := by exact_mod_cast hY1
      rw [div_lt_iff₀ hY0]; rw [div_lt_iff₀ hδ] at hY; linarith
    refine ⟨rho Y / 2, by have := rho_pos Y; positivity, fun {x} hx hdx => ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hx.1] at hdx
    rw [Real.dist_eq, hfF x hx, hfF 0 hc, hF0, sub_zero]
    have hle : F x ≤ F (rho Y / 2) := hmono hdx.le
    have hsmall := hd_S_small Y hY1 le_rfl (hF (rho Y / 2))
    have hnn : 0 ≤ F x := hd_nonneg (hF x)
    rw [abs_of_nonneg hnn]
    linarith
  · -- `c > 0`
    obtain ⟨N, hN, hNδ⟩ := exists_rho_lt hδ
    have hS' : ∀ c : ℝ, ∃ v, (S c).HasDensity v := fun c => ⟨F c, hF c⟩
    obtain ⟨ε, hε, hε0⟩ := ((band_le hN hS' hc0).and self_mem_nhdsWithin).exists
    have hε0' : (0 : ℝ) < ε := hε0
    have hsum : ∀ x, F x = ∑ T ∈ (primesTo N).powerset, G N (x / h T) / w T :=
      fun x => hd_unique (hF x) (hd_S_sum hN hS' x)
    have hgap : F (c + ε) - F (c - ε) < δ := by
      rw [hsum, hsum]
      exact lt_of_le_of_lt ((sum_diff_le hN hS' hε0'.le).trans hε) hNδ
    refine ⟨ε, hε0', fun {x} hx hdx => ?_⟩
    rw [Real.dist_eq, abs_lt] at hdx
    rw [Real.dist_eq, hfF x hx, hfF c hc, abs_lt]
    have h1 : F (c - ε) ≤ F x := hmono (by linarith)
    have h2 : F x ≤ F (c + ε) := hmono (by linarith)
    have h3 : F (c - ε) ≤ F c := hmono (by linarith)
    have h4 : F c ≤ F (c + ε) := hmono (by linarith)
    constructor <;> linarith

/-- **R4a, in FC's vocabulary.** Given `hf`, FC's `erdos_50_singular` (`IsPurelySingularOn f (Icc 0 1)`) is
equivalent to its almost-everywhere part alone: the continuity conjunct is `continuousOn`. -/
theorem singular_iff_ae (f : ℝ → ℝ) (hf : IsDistributionOfPhiRatio f) :
    IsPurelySingularOn f (Set.Icc 0 1) ↔
      ∀ᵐ x ∂(MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)), derivWithin f (Set.Icc 0 1) x = 0 :=
  ⟨fun h => h.2, fun h => ⟨continuousOn f hf, h⟩⟩

end Cont
end Erdos50
