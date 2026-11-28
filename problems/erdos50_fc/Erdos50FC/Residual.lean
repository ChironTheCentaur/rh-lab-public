import Erdos50FC.Main

/-!
# Erdős #50 on a residual set (rung R3)

For every `f` with `IsDistributionOfPhiRatio f` (formal-conjectures' wording), the points `x ∈ [0,1]` at which the
upper right Dini derivative of `f` is `+∞` contain `G ∩ [0,1]` for a dense `G_δ` set `G ⊆ ℝ`: precisely, *residually
many* real `x` (`∀ᶠ x in residual ℝ`) satisfy
`x ∈ Icc 0 1 → ∀ M, ∃ t ∈ Icc 0 1, x < t < x + 1/(M+1), (f t − f x)/(t − x) > M`.
At such `x`, `f` has no derivative within `Icc 0 1` (of any value). So formal-conjectures' open `erdos_50` holds on a
comeagre subset of `[0,1]`.

Published incumbents say "dense set" (Erdős 1974, remark) and "dense continuum" (erdosproblemaday report, 2026-07-27,
unrefereed); comeagre is stronger, but routine for a monotone function with a dense set of one-sided infinite spikes,
so this is folklore-level made explicit, not new mathematics. It says nothing about Lebesgue measure: the trace of
the set on `[0,1]` is Lebesgue-null (`f` is monotone, so it has a finite derivative a.e.), and the open problem lives
on its complement.

Proof.
1. (`eventually_left_gt`) At `t = φ(m)/m`, for every `K`, eventually as `ε → 0⁺`, `K ε < f t − f (t(1 − ε))`
   (the R1 spike with `Y = ⌊ε⁻²⌋` and Mertens).
2. (`exists_left_interval`) Hence every `x` in a left interval `(t − r, t)` has `(f t − f x)/(t − x) > M`.
3. (`totient_ratio_dense`) `E = {φ(m)/m}` is dense in `[0,1]`: walk down the partial products of `(1 − 1/p)` over
   primes `p ≥ P₀` (steps `≤ 1/P₀`; they reach any `b > 0` because `∑ 1/p = ∞`).
4. So `U_M = interior {x : good at level M} ∪ (Icc 0 1)ᶜ` is open and dense, and Baire (`residual ℝ` is closed
   under countable intersections) finishes.
-/

open Filter Set Finset Real Topology
open scoped Nat

noncomputable section

namespace Erdos50
namespace Residual

open AtE

/-! ### 1. The left spike beats every line -/

/-- At `t = φ(m)/m`, for every `K`, eventually as `ε → 0⁺`, `K ε < f t − f(t(1 − ε))`. -/
theorem eventually_left_gt (f : ℝ → ℝ) (hf : IsDistributionOfPhiRatio f) {m : ℕ} (hm : 0 < m) (K : ℝ) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), K * ε < f ((φ m : ℝ) / m) - f ((φ m : ℝ) / m * (1 - ε)) := by
  set t : ℝ := (φ m : ℝ) / m with ht_def
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  set Cm := Real.exp Real.eulerMascheroniConstant + 1 with hCm
  have hCm0 : 0 < Cm := by positivity
  set B := 2 * Cm * (m * (|K| + 1) + 4) with hB
  have hB0 : 0 < B := by positivity
  -- ε log(1/ε) → 0
  have hg : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε * Real.log ε⁻¹ * B < 1 := by
    have hc : Tendsto (fun ε : ℝ => ε * Real.log ε) (𝓝[>] 0) (𝓝 0) := by
      have := Real.continuous_mul_log.tendsto 0
      simpa using this.mono_left nhdsWithin_le_nhds
    have : Tendsto (fun ε : ℝ => ε * Real.log ε⁻¹ * B) (𝓝[>] 0) (𝓝 0) := by
      have h := (hc.neg).mul_const B
      simp only [neg_zero, zero_mul] at h
      refine h.congr fun ε => ?_
      rw [Real.log_inv]; ring
    exact this.eventually (gt_mem_nhds one_pos)
  have hx : Tendsto (fun ε : ℝ => ε⁻¹ ^ 2) (𝓝[>] 0) atTop :=
    (tendsto_pow_atTop two_ne_zero).comp tendsto_inv_nhdsGT_zero
  have hmert := hx.eventually eventually_rho_ge
  have hbig := hx.eventually (eventually_ge_atTop ((m : ℝ) + 2))
  filter_upwards [hg, hmert, hbig, Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with ε hgε hmε hbε hε01
  by_contra hle
  push_neg at hle
  have hε0 := hε01.1
  have hε1 := hε01.2
  have hdε : f t - f (t * (1 - ε)) ≤ ε * (|K| + 1) := by
    have : K * ε ≤ ε * (|K| + 1) := by
      have := le_abs_self K
      nlinarith
    linarith
  set x := ε⁻¹ ^ 2 with hxdef
  set Y := ⌊x⌋₊
  have hx2 : 2 ≤ x := by
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    linarith
  have hYx : x - 1 ≤ (Y : ℝ) := by
    have := Nat.lt_floor_add_one x; linarith
  have hmY : m ≤ Y := by
    apply Nat.le_floor
    linarith
  have hY1 : 1 ≤ Y := by
    apply Nat.le_floor; push_cast; linarith
  have hYpos : (0 : ℝ) < Y := by exact_mod_cast hY1
  have hεx : ε * x = ε⁻¹ := by
    simp only [hxdef]; field_simp
  have hsmall : 2 / (ε * Y) ≤ 4 * ε := by
    rw [div_le_iff₀ (by positivity)]
    have hY2 : x / 2 ≤ (Y : ℝ) := by linarith
    have : ε * (x / 2) ≤ ε * Y := mul_le_mul_of_nonneg_left hY2 hε0.le
    have hεx' : ε * ε * x = 1 := by
      rw [mul_assoc, hεx, mul_inv_cancel₀ hε0.ne']
    nlinarith
  have hL : Real.log x = 2 * Real.log ε⁻¹ := by
    simp only [hxdef]; rw [Real.log_pow]; push_cast; ring
  have hL0 : 0 < Real.log ε⁻¹ := Real.log_pos (one_lt_inv_iff₀.mpr ⟨hε0, hε1⟩)
  have hρ : 1 / (Cm * (2 * Real.log ε⁻¹)) ≤ rho Y := by
    rw [← hL]; exact hmε
  have hρ' : 1 ≤ rho Y * (2 * Cm * Real.log ε⁻¹) := by
    rw [div_le_iff₀ (by positivity)] at hρ
    linarith
  have hg' : ε * Real.log ε⁻¹ * (8 * Cm) < 1 := by
    have : 8 * Cm ≤ B := by
      simp only [hB]
      have : (0 : ℝ) ≤ m * (|K| + 1) := by positivity
      nlinarith
    have hpos : 0 ≤ ε * Real.log ε⁻¹ := by positivity
    nlinarith
  have ha : 2 / (ε * Y) ≤ rho Y := by
    refine hsmall.trans ?_
    have hK : 0 < 2 * Cm * Real.log ε⁻¹ := by positivity
    by_contra hlt
    push_neg at hlt
    have : rho Y * (2 * Cm * Real.log ε⁻¹) < 4 * ε * (2 * Cm * Real.log ε⁻¹) :=
      mul_lt_mul_of_pos_right hlt hK
    nlinarith
  have hsp := spike f hf hm hε0 hε1.le hmY hY1 ha
  have hchain : rho Y ≤ m * (ε * (|K| + 1)) + 4 * ε := by
    have h := hsp.trans hdε
    rw [div_le_iff₀ hm'] at h
    nlinarith
  have hK : 0 < 2 * Cm * Real.log ε⁻¹ := by positivity
  have : 1 ≤ (m * (ε * (|K| + 1)) + 4 * ε) * (2 * Cm * Real.log ε⁻¹) :=
    hρ'.trans (mul_le_mul_of_nonneg_right hchain hK.le)
  have heq : (m * (ε * (|K| + 1)) + 4 * ε) * (2 * Cm * Real.log ε⁻¹) = ε * Real.log ε⁻¹ * B := by
    simp only [hB]; ring
  linarith

/-! ### 2. Good points at level `M` -/

/-- `x` is good at level `M`: some `t ∈ [0,1]` with `x < t < x + 1/(M+1)` has difference quotient `> M`. -/
def good (f : ℝ → ℝ) (M : ℕ) : Set ℝ :=
  {x | ∃ t ∈ Icc (0 : ℝ) 1, x < t ∧ t < x + 1 / ((M : ℝ) + 1) ∧ (M : ℝ) < (f t - f x) / (t - x)}

/-- A whole left interval of `t = φ(m)/m` is good at level `M`. -/
theorem exists_left_interval (f : ℝ → ℝ) (hf : IsDistributionOfPhiRatio f) {m : ℕ} (hm : 0 < m) (M : ℕ) :
    ∃ r > 0, Ioo ((φ m : ℝ) / m - r) ((φ m : ℝ) / m) ⊆ good f M := by
  set t : ℝ := (φ m : ℝ) / m with ht_def
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hφm : (0 : ℝ) < φ m := by exact_mod_cast Nat.totient_pos.mpr hm
  have ht0 : 0 < t := by positivity
  have ht1 : t ≤ 1 := by rw [div_le_one hm']; exact_mod_cast Nat.totient_le m
  have hev := eventually_left_gt f hf hm ((M : ℝ) * t)
  obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hev
  have hu0 : (0 : ℝ) < u := hu
  have hM1 : (0 : ℝ) < (M : ℝ) + 1 := by positivity
  refine ⟨min (t * u) (1 / ((M : ℝ) + 1)), lt_min (by positivity) (by positivity), ?_⟩
  intro x hx
  obtain ⟨hx1, hx2⟩ := hx
  have hr1 := min_le_left (t * u) (1 / ((M : ℝ) + 1))
  have hr2 := min_le_right (t * u) (1 / ((M : ℝ) + 1))
  set ε := (t - x) / t with hε
  have hε0 : 0 < ε := div_pos (by linarith) ht0
  have hεu : ε < u := by
    rw [hε, div_lt_iff₀ ht0]; linarith
  have hxε : t * (1 - ε) = x := by
    rw [hε]; field_simp; ring
  have hgt := hsub ⟨hε0, hεu⟩
  simp only [Set.mem_setOf_eq] at hgt
  rw [hxε] at hgt
  have htx : 0 < t - x := by linarith
  refine ⟨t, ⟨ht0.le, ht1⟩, hx2, by linarith, ?_⟩
  rw [lt_div_iff₀ htx]
  have : (M : ℝ) * t * ε = M * (t - x) := by
    rw [hε]; field_simp
  linarith

/-! ### 3. `E = {φ(m)/m}` is dense in `[0,1]` -/

/-- Primes in `[P, L)`. -/
def primesIco (P L : ℕ) : Finset ℕ := (Finset.Ico P L).filter Nat.Prime

/-- `s(P, L) = ∏_{P ≤ p < L} (1 − 1/p)`. -/
def sprod (P L : ℕ) : ℝ := ∏ p ∈ primesIco P L, (1 - 1 / (p : ℝ))

lemma sprod_eq_totient (P L : ℕ) :
    sprod P L = (φ (∏ p ∈ primesIco P L, p) : ℝ) / (∏ p ∈ primesIco P L, p : ℕ) := by
  have hpos : 0 < ∏ p ∈ primesIco P L, p :=
    Finset.prod_pos fun p hp => (Finset.mem_filter.mp hp).2.pos
  have hpf : (∏ p ∈ primesIco P L, p).primeFactors = primesIco P L :=
    Nat.primeFactors_prod fun p hp => (Finset.mem_filter.mp hp).2
  rw [totient_eq_mul_prod, hpf, sprod]
  have : ((∏ p ∈ primesIco P L, p : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hpos.ne'
  field_simp

lemma sprod_self (P : ℕ) : sprod P P = 1 := by
  simp [sprod, primesIco]

lemma sprod_succ_ge (P L : ℕ) (hP : 1 ≤ P) (hPL : P ≤ L) :
    sprod P L - 1 / (P : ℝ) ≤ sprod P (L + 1) := by
  have h0 : 0 ≤ sprod P L := Finset.prod_nonneg fun p hp => by
    have := (Finset.mem_filter.mp hp).2.one_lt
    have : (1 : ℝ) / p ≤ 1 := by rw [div_le_one (by positivity)]; exact_mod_cast this.le
    linarith
  have h1 : sprod P L ≤ 1 := Finset.prod_le_one₀ (fun p hp => by
      have := (Finset.mem_filter.mp hp).2.one_lt
      have : (1 : ℝ) / p ≤ 1 := by rw [div_le_one (by positivity)]; exact_mod_cast this.le
      linarith)
    (fun p _ => by have : (0 : ℝ) ≤ 1 / p := by positivity
                   linarith)
  have hP0 : (0 : ℝ) < P := by exact_mod_cast hP
  by_cases hL : L.Prime
  · have hins : primesIco P (L + 1) = insert L (primesIco P L) := by
      ext q
      simp only [primesIco, Finset.mem_filter, Finset.mem_Ico, Finset.mem_insert]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩
        by_cases hq : q = L
        · left; exact hq
        · right; exact ⟨⟨h1, by omega⟩, h3⟩
      · rintro (rfl | ⟨⟨h1, h2⟩, h3⟩)
        · exact ⟨⟨hPL, by omega⟩, hL⟩
        · exact ⟨⟨h1, by omega⟩, h3⟩
    have hnot : L ∉ primesIco P L := by simp [primesIco]
    have hs : sprod P (L + 1) = (1 - 1 / (L : ℝ)) * sprod P L := by
      unfold sprod; rw [hins, Finset.prod_insert hnot]
    rw [hs]
    have hLP : (1 : ℝ) / L ≤ 1 / P := by
      apply one_div_le_one_div_of_le hP0; exact_mod_cast hPL
    have : (1 - 1 / (L : ℝ)) * sprod P L = sprod P L - 1 / L * sprod P L := by ring
    rw [this]
    have : 1 / (L : ℝ) * sprod P L ≤ 1 / L := by
      have : (0 : ℝ) ≤ 1 / L := by positivity
      nlinarith
    linarith
  · have heq : primesIco P (L + 1) = primesIco P L := by
      ext q
      simp only [primesIco, Finset.mem_filter, Finset.mem_Ico]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩
        refine ⟨⟨h1, ?_⟩, h3⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp h2 with h | h
        · exact h
        · exact absurd (h ▸ h3) hL
      · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨h1, by omega⟩, h3⟩
    have hs : sprod P (L + 1) = sprod P L := by unfold sprod; rw [heq]
    rw [hs]
    have : (0 : ℝ) ≤ 1 / P := by positivity
    linarith

/-- The partial products over primes `≥ P` fall below every `b > 0` (`∑ 1/p = ∞`). -/
lemma exists_sprod_lt (P : ℕ) {b : ℝ} (hb : 0 < b) : ∃ L, P ≤ L ∧ sprod P L < b := by
  -- partial sums of 1/p over primes diverge
  have hns : ¬ Summable (Set.indicator {p : ℕ | p.Prime} (fun n : ℕ => (1 : ℝ) / n)) :=
    not_summable_one_div_on_primes
  have hT : Tendsto (fun L : ℕ => ∑ n ∈ Finset.range L,
      Set.indicator {p : ℕ | p.Prime} (fun n : ℕ => (1 : ℝ) / n) n) atTop atTop :=
    (not_summable_iff_tendsto_nat_atTop_of_nonneg
      (fun n => Set.indicator_nonneg (fun n _ => by positivity) n)).mp hns
  set C : ℝ := ∑ n ∈ Finset.range P, Set.indicator {p : ℕ | p.Prime} (fun n : ℕ => (1 : ℝ) / n) n
  obtain ⟨L, hL⟩ := (hT.eventually (eventually_ge_atTop (C + Real.log b⁻¹ + 1))).and
    (eventually_ge_atTop P) |>.exists
  refine ⟨L, hL.2, ?_⟩
  -- ∑_{P ≤ p < L} 1/p ≥ log(1/b) + 1
  have hsplit : ∑ n ∈ Finset.range L, Set.indicator {p : ℕ | p.Prime} (fun n : ℕ => (1 : ℝ) / n) n =
      C + ∑ p ∈ primesIco P L, 1 / (p : ℝ) := by
    rw [← Finset.sum_range_add_sum_Ico _ hL.2]
    congr 1
    rw [primesIco, Finset.sum_filter]
    refine Finset.sum_congr rfl fun n _ => ?_
    by_cases hn : n.Prime <;> simp [Set.indicator, hn]
  have hS : Real.log b⁻¹ + 1 ≤ ∑ p ∈ primesIco P L, 1 / (p : ℝ) := by linarith [hL.1]
  -- ∏ (1 − 1/p) ≤ exp(−∑ 1/p)
  have hexp : sprod P L ≤ Real.exp (-∑ p ∈ primesIco P L, 1 / (p : ℝ)) := by
    rw [sprod, ← Finset.sum_neg_distrib, Real.exp_sum]
    apply Finset.prod_le_prod₀
    · intro p hp
      have := (Finset.mem_filter.mp hp).2.one_lt
      have : (1 : ℝ) / p ≤ 1 := by rw [div_le_one (by positivity)]; exact_mod_cast this.le
      linarith
    · intro p _
      have := Real.add_one_le_exp (-(1 / (p : ℝ)))
      linarith
  calc sprod P L ≤ Real.exp (-∑ p ∈ primesIco P L, 1 / (p : ℝ)) := hexp
    _ ≤ Real.exp (-(Real.log b⁻¹ + 1)) := Real.exp_le_exp.mpr (by linarith)
    _ < Real.exp (-(Real.log b⁻¹)) := Real.exp_lt_exp.mpr (by linarith)
    _ = b := by rw [Real.log_inv, neg_neg, Real.exp_log hb]

/-- **`E = {φ(m)/m : m ≥ 1}` is dense in `[0,1]`.** -/
theorem totient_ratio_dense {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    ∃ m : ℕ, 0 < m ∧ a < (φ m : ℝ) / m ∧ (φ m : ℝ) / m < b := by
  classical
  have hb0 : 0 < b := by linarith
  -- a step size 1/P < b − a
  obtain ⟨P, hP⟩ := exists_nat_gt (1 / (b - a))
  have hba : 0 < b - a := by linarith
  have hP1 : 1 ≤ P := by
    have h1 : (0 : ℝ) < 1 / (b - a) := by positivity
    have h2 : (0 : ℝ) < P := lt_trans h1 hP
    have h3 : 0 < P := by exact_mod_cast h2
    omega
  have hP0 : (0 : ℝ) < P := by exact_mod_cast hP1
  have hstep : 1 / (P : ℝ) < b - a := by
    rw [div_lt_iff₀ hP0]
    rw [div_lt_iff₀ (by linarith)] at hP
    linarith
  have hex : ∃ L, P ≤ L ∧ sprod P L < b := exists_sprod_lt P hb0
  let L := Nat.find hex
  have hLspec : P ≤ L ∧ sprod P L < b := Nat.find_spec hex
  have hLP : P < L := by
    rcases Nat.lt_or_eq_of_le hLspec.1 with h | h
    · exact h
    · exfalso
      have := hLspec.2
      rw [← h, sprod_self] at this
      linarith
  obtain ⟨L', hL'⟩ : ∃ L', L = L' + 1 := ⟨L - 1, by omega⟩
  have hprev : ¬ (P ≤ L' ∧ sprod P L' < b) := Nat.find_min hex (by omega)
  have hPL' : P ≤ L' := by omega
  have hge : b ≤ sprod P L' := by
    by_contra h; push_neg at h; exact hprev ⟨hPL', h⟩
  have hlow := sprod_succ_ge P L' hP1 hPL'
  rw [← hL'] at hlow
  refine ⟨∏ p ∈ primesIco P L, p, Finset.prod_pos fun p hp => (Finset.mem_filter.mp hp).2.pos, ?_, ?_⟩
  · rw [← sprod_eq_totient]; linarith
  · rw [← sprod_eq_totient]; exact hLspec.2

/-! ### 4. Baire -/

/-- The open sets `U_M`. -/
def U (f : ℝ → ℝ) (M : ℕ) : Set ℝ := interior (good f M) ∪ (Icc (0 : ℝ) 1)ᶜ

lemma isOpen_U (f : ℝ → ℝ) (M : ℕ) : IsOpen (U f M) :=
  isOpen_interior.union isClosed_Icc.isOpen_compl

lemma dense_U (f : ℝ → ℝ) (hf : IsDistributionOfPhiRatio f) (M : ℕ) : Dense (U f M) := by
  rw [dense_iff_inter_open]
  rintro V hV ⟨x0, hx0⟩
  by_cases hx0I : x0 ∈ Icc (0 : ℝ) 1
  swap
  · exact ⟨x0, hx0, Or.inr hx0I⟩
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hV x0 hx0
  set a := max 0 (x0 - r / 2)
  set b := min 1 (x0 + r / 2)
  have ha0 : 0 ≤ a := le_max_left _ _
  have hb1 : b ≤ 1 := min_le_left _ _
  have hab : a < b := by
    simp only [a, b]
    rcases hx0I with ⟨h0, h1⟩
    rcases le_total 0 (x0 - r / 2) with h | h
    · rw [max_eq_right h]
      rcases le_total 1 (x0 + r / 2) with h' | h'
      · rw [min_eq_left h']; linarith
      · rw [min_eq_right h']; linarith
    · rw [max_eq_left h]
      rcases le_total 1 (x0 + r / 2) with h' | h'
      · rw [min_eq_left h']; norm_num
      · rw [min_eq_right h']; linarith
  have hax : x0 - r / 2 ≤ a := le_max_right _ _
  have hbx : b ≤ x0 + r / 2 := min_le_right _ _
  obtain ⟨m, hm, hat, htb⟩ := totient_ratio_dense ha0 hab hb1
  set t : ℝ := (φ m : ℝ) / m
  obtain ⟨r', hr', hsub⟩ := exists_left_interval f hf hm M
  have hint : Ioo (t - r') t ⊆ interior (good f M) := interior_maximal hsub isOpen_Ioo
  set x := max (t - r' / 2) ((a + t) / 2)
  have hx1 : t - r' < x := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hx2 : x < t := max_lt (by linarith) (by linarith)
  have hx3 : a < x := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  refine ⟨x, hball ?_, Or.inl (hint ⟨hx1, hx2⟩)⟩
  rw [Metric.mem_ball, Real.dist_eq, abs_lt]
  constructor <;> linarith

/-! ### 5. The results -/

/-- **R3 (Dini form).** Residually many `x` satisfy: if `x ∈ [0,1]`, then for every `M` some `t ∈ [0,1]` with
`x < t < x + 1/(M+1)` has `(f t − f x)/(t − x) > M`; i.e. the upper right Dini derivative of `f` at `x` is `+∞`. -/
theorem residual_dini (f : ℝ → ℝ) (hf : IsDistributionOfPhiRatio f) :
    ∀ᶠ x in residual ℝ, x ∈ Icc (0 : ℝ) 1 → ∀ M : ℕ, ∃ t ∈ Icc (0 : ℝ) 1,
      x < t ∧ t < x + 1 / ((M : ℝ) + 1) ∧ (M : ℝ) < (f t - f x) / (t - x) := by
  have hall : ∀ᶠ x in residual ℝ, ∀ M : ℕ, x ∈ U f M :=
    eventually_countable_forall.mpr fun M => residual_of_dense_open (isOpen_U f M) (dense_U f hf M)
  filter_upwards [hall] with x hx hxI M
  rcases hx M with h | h
  · exact (interior_subset h : x ∈ good f M)
  · exact absurd hxI h

/-- **R3 (no derivative).** Residually many `x` satisfy: if `x ∈ [0,1]`, `f` has no derivative at `x` within
`Icc 0 1` (of any value). -/
theorem residual_no_deriv (f : ℝ → ℝ) (hf : IsDistributionOfPhiRatio f) :
    ∀ᶠ x in residual ℝ, x ∈ Icc (0 : ℝ) 1 → ¬ ∃ y : ℝ, HasDerivWithinAt f y (Icc 0 1) x := by
  filter_upwards [residual_dini f hf] with x hx hxI
  rintro ⟨y, hy⟩
  have ho := (hasDerivWithinAt_iff_isLittleO.mp hy).def (zero_lt_one' ℝ)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.mp ho
  obtain ⟨M, hM⟩ := exists_nat_gt (max (|y| + 1) (1 / δ))
  have hM1 : |y| + 1 < M := lt_of_le_of_lt (le_max_left _ _) hM
  have hMd : 1 / δ < M := lt_of_le_of_lt (le_max_right _ _) hM
  obtain ⟨t, htI, hxt, htx, hq⟩ := hx hxI M
  have hM0 : (0 : ℝ) < (M : ℝ) + 1 := by positivity
  have hsmall : t - x < δ := by
    have : 1 / ((M : ℝ) + 1) < δ := by
      rw [div_lt_iff₀ hM0]
      rw [div_lt_iff₀ hδ] at hMd
      nlinarith
    linarith
  have hmem : t ∈ Metric.ball x δ ∩ Icc 0 1 := by
    refine ⟨?_, htI⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith
  have h := hball hmem
  simp only [Set.mem_setOf_eq, one_mul, Real.norm_eq_abs, smul_eq_mul] at h
  have htx0 : 0 < t - x := by linarith
  rw [abs_of_pos htx0] at h
  have h1 := (abs_le.mp h).2
  rw [lt_div_iff₀ htx0] at hq
  have : y * (t - x) ≤ |y| * (t - x) := mul_le_mul_of_nonneg_right (le_abs_self y) htx0.le
  nlinarith

/-- **R3, in the shape of formal-conjectures' `erdos_50`**: residually many `x` are not a point of `[0,1]` where `f`
has a positive derivative within `Icc 0 1`. -/
theorem erdos_50_residual : ∀ᵉ (f : ℝ → ℝ) (hf : IsDistributionOfPhiRatio f),
    ∀ᶠ x in residual ℝ, ¬ (x ∈ Icc (0 : ℝ) 1 ∧ ∃ y > 0, HasDerivWithinAt f y (Icc 0 1) x) := by
  intro f hf
  filter_upwards [residual_no_deriv f hf] with x hx
  rintro ⟨hxI, y, -, hy⟩
  exact hx hxI ⟨y, hy⟩

/-- **Density corollary**: every open subinterval of `[0,1]` contains a point where `f` has no derivative within
`Icc 0 1`. -/
theorem exists_no_deriv_in (f : ℝ → ℝ) (hf : IsDistributionOfPhiRatio f) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (hb : b ≤ 1) : ∃ x ∈ Ioo a b, ¬ ∃ y : ℝ, HasDerivWithinAt f y (Icc 0 1) x := by
  have hd : Dense {x : ℝ | x ∈ Icc (0 : ℝ) 1 → ¬ ∃ y : ℝ, HasDerivWithinAt f y (Icc 0 1) x} :=
    dense_of_mem_residual (residual_no_deriv f hf)
  obtain ⟨x, hx, hP⟩ := hd.inter_open_nonempty (Ioo a b) isOpen_Ioo ⟨(a + b) / 2, by constructor <;> linarith⟩
  exact ⟨x, hx, hP ⟨by linarith [hx.1], by linarith [hx.2]⟩⟩

end Residual
end Erdos50

end
