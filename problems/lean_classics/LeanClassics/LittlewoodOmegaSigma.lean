/-
# Littlewood's Ω-results on the 1-line, part 2: large and small values right of the 1-line

For `σ > 1`, `M ≥ 1`, a sign `w = ±1`, `η > 0` and the primes `S = {p ≤ y}`, `core_sigma` gives a
`t ∈ [T, 2T]` with

`w log |ζ(σ + it)| > ∑_{p ≤ y} w·(−log(1 − w p^{−σ})) − 4(1 + log y)/M − 2η`

as soon as `(4/(σ−1) + η) · 4 M^{π(y)} ∏_{p ≤ y} p^M < η T`. With `w = 1` this makes `|ζ(σ+it)|`
nearly `∏_{p ≤ y} (1 − p^{−σ})⁻¹`, with `w = −1` nearly `∏_{p ≤ y} (1 + p^{−σ})⁻¹`.

Proof. `log |ζ(s)| = Re ∑_p −log(1 − p^{−s})` (Mathlib's Euler product), truncated uniformly in `t`
to a finite sum `Re ∑_{p<N} ∑_{k ≤ K} p^{−ks}/k` (`approx`). Average it against the Fejér product
kernel of `LittlewoodOmegaKernel` over `[T, 2T]`: each `p^{−kit}` averages to `(M−k)/M · w^k` for
`p ≤ y` and to `0` otherwise, up to a fixed error. The weighted average exceeds the stated bound, so
some point does (`exists_ge_of_weight`).
-/
import LeanClassics.LittlewoodOmegaKernel
import LeanClassics.LittlewoodSharpEuler

open Complex Real Finset MeasureTheory intervalIntegral Filter Topology

noncomputable section

namespace LeanClassics.LittlewoodOmega

/-! ### Dirichlet terms -/

/-- `(p^{−(σ+it)})^k = (p^{−σ})^k · e^{−it log p^k}`. -/
lemma cpow_term {p : ℕ} (hp : p ≠ 0) (σ t : ℝ) (k : ℕ) :
    ((p : ℂ) ^ (-((σ : ℂ) + t * I))) ^ k =
      ((((p : ℝ) ^ (-σ)) ^ k : ℝ) : ℂ) * ee (-(t * Real.log (p ^ k : ℕ))) := by
  have hp' : (p : ℂ) ≠ 0 := by exact_mod_cast hp
  have hp0 : (0 : ℝ) < p := by exact_mod_cast Nat.pos_of_ne_zero hp
  rw [Complex.cpow_def_of_ne_zero hp', ← Complex.natCast_log]
  have e1 : (Real.log p : ℂ) * (-((σ : ℂ) + t * I)) =
      ((Real.log p * -σ : ℝ) : ℂ) + ((-(t * Real.log p) : ℝ) : ℂ) * I := by
    push_cast; ring
  rw [e1, Complex.exp_add, mul_pow, Real.rpow_def_of_pos hp0, ← Complex.ofReal_exp]
  push_cast
  congr 1
  simp only [ee]
  rw [← Complex.exp_nat_mul]
  congr 1
  rw [Real.log_pow]
  push_cast
  ring

lemma norm_natCast_cpow_neg {n : ℕ} (hn : n ≠ 0) (s : ℂ) :
    ‖(n : ℂ) ^ (-s)‖ = ((n : ℝ) ^ s.re)⁻¹ := by
  rw [Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn), Complex.neg_re,
    Real.rpow_neg (Nat.cast_nonneg n)]

lemma rpow_inv_le_half {n : ℕ} (hn : 2 ≤ n) {σ : ℝ} (hσ : 1 ≤ σ) :
    ((n : ℝ) ^ σ)⁻¹ ≤ 1 / 2 := by
  have h2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have : (2 : ℝ) ≤ (n : ℝ) ^ σ :=
    h2.trans (by simpa using Real.rpow_le_rpow_of_exponent_le (by linarith) hσ)
  rw [one_div]; exact inv_anti₀ (by norm_num) this

/-! ### `log |ζ|` as a uniformly truncated prime sum -/

/-- `Lf s n = −log(1 − n^{−s})` on primes, `0` elsewhere. -/
def Lf (s : ℂ) (n : ℕ) : ℂ := if n.Prime then -Complex.log (1 - (n : ℂ) ^ (-s)) else 0

lemma norm_Lf_le {s : ℂ} (hs : 1 < s.re) (n : ℕ) : ‖Lf s n‖ ≤ 2 * ((n : ℝ) ^ s.re)⁻¹ := by
  unfold Lf
  split_ifs with hp
  · have hz : ‖(n : ℂ) ^ (-s)‖ ≤ 1 / 2 := by
      rw [norm_natCast_cpow_neg hp.ne_zero]; exact rpow_inv_le_half hp.two_le hs.le
    have h := LittlewoodSharp.norm_sum_add_log_le hz 0
    simp only [zero_add, pow_one] at h
    rw [show Finset.Icc 1 0 = (∅ : Finset ℕ) by rfl, Finset.sum_empty, zero_add] at h
    rw [norm_neg, ← norm_natCast_cpow_neg hp.ne_zero]; exact h
  · rw [norm_zero]; positivity

lemma summable_bound {σ : ℝ} (hσ : 1 < σ) : Summable fun n : ℕ => 2 * ((n : ℝ) ^ σ)⁻¹ :=
  (Real.summable_nat_rpow_inv.mpr hσ).mul_left 2

lemma summable_Lf {s : ℂ} (hs : 1 < s.re) : Summable (Lf s) :=
  (summable_bound hs).of_norm_bounded (norm_Lf_le hs)

lemma log_norm_zeta_eq {s : ℂ} (hs : 1 < s.re) :
    Real.log ‖riemannZeta s‖ = ∑' n, (Lf s n).re := by
  rw [← riemannZeta_eulerProduct_exp_log hs, Complex.norm_exp, Real.log_exp,
    ← Complex.re_tsum (summable_Lf hs)]
  congr 1
  have h := tsum_subtype ({p : ℕ | p.Prime} : Set ℕ)
    (fun n : ℕ => -Complex.log (1 - (n : ℂ) ^ (-s)))
  refine h.trans ?_
  congr 1
  funext n
  simp only [Set.indicator, Set.mem_ofPred_eq, Lf]

/-- The truncated prime sum `G = ∑_{p<N} ∑_{k=1}^K p^{−ks}/k` at `s = σ + it`. -/
def G (N K : ℕ) (σ t : ℝ) : ℂ :=
  ∑ p ∈ Nat.primesBelow N, ∑ k ∈ Icc 1 K, (1 / (k : ℂ)) * ((p : ℂ) ^ (-((σ : ℂ) + t * I))) ^ k

lemma continuous_G (N K : ℕ) (σ : ℝ) : Continuous (G N K σ) := by
  unfold G
  refine continuous_finsetSum _ fun p hp => continuous_finsetSum _ fun k _ => ?_
  have hp0 : p ≠ 0 := (Nat.prime_of_mem_primesBelow hp).ne_zero
  simp_rw [cpow_term hp0]
  have := continuous_ee
  fun_prop

/-- Uniform truncation: `|log|ζ(σ+it)| − Re G(t)| ≤ ε` for all `t`, some `N ≥ N₀`, `K ≥ K₀`. -/
lemma approx {σ : ℝ} (hσ : 1 < σ) {ε : ℝ} (hε : 0 < ε) (N₀ K₀ : ℕ) :
    ∃ N K : ℕ, N₀ ≤ N ∧ K₀ ≤ K ∧ ∀ t : ℝ,
      |Real.log ‖riemannZeta ((σ : ℂ) + t * I)‖ - (G N K σ t).re| ≤ ε := by
  set b : ℕ → ℝ := fun n => 2 * ((n : ℝ) ^ σ)⁻¹
  have htail := _root_.tendsto_sum_nat_add b
  obtain ⟨N, hN⟩ := (eventually_atTop.mp ((htail.eventually (gt_mem_nhds (half_pos hε))).and
    (eventually_ge_atTop N₀)))
  obtain ⟨hN1, hN0⟩ := hN N le_rfl
  have hgeo : Tendsto (fun K : ℕ => (N : ℝ) * (1 / 2) ^ K) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)).const_mul (N : ℝ)
  obtain ⟨K, hK⟩ := (eventually_atTop.mp ((hgeo.eventually (gt_mem_nhds (half_pos hε))).and
    (eventually_ge_atTop K₀)))
  obtain ⟨hK1, hK0⟩ := hK K le_rfl
  refine ⟨N, K, hN0, hK0, fun t => ?_⟩
  set s : ℂ := (σ : ℂ) + t * I
  have hs : 1 < s.re := by simp [s, hσ]
  have hsumre : Summable fun n => (Lf s n).re := Complex.reCLM.summable (summable_Lf hs)
  rw [log_norm_zeta_eq hs, ← hsumre.sum_add_tsum_nat_add N]
  -- tail
  have hb : Summable b := summable_bound hσ
  have htl : |∑' n, (Lf s (n + N)).re| ≤ ∑' n, b (n + N) := by
    have h := tsum_of_norm_bounded (f := fun n => (Lf s (n + N)).re)
      ((summable_nat_add_iff (f := b) N).mpr hb).hasSum fun n => ?_
    · simpa [Real.norm_eq_abs] using h
    rw [Real.norm_eq_abs]
    refine (Complex.abs_re_le_norm _).trans ?_
    have := norm_Lf_le hs (n + N)
    simpa [s, b] using this
  -- finite part
  have hfin : ∑ n ∈ range N, (Lf s n).re =
      ∑ p ∈ Nat.primesBelow N, (-Complex.log (1 - (p : ℂ) ^ (-s))).re := by
    rw [Nat.primesBelow, Finset.sum_filter]
    refine Finset.sum_congr rfl fun n _ => ?_
    unfold Lf; split_ifs <;> simp
  have hdiff : |∑ p ∈ Nat.primesBelow N, (-Complex.log (1 - (p : ℂ) ^ (-s))).re - (G N K σ t).re|
      ≤ N * (1 / 2) ^ K := by
    unfold G
    rw [Complex.re_sum, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hcard : ((Nat.primesBelow N).card : ℝ) ≤ N := by
      exact_mod_cast (Finset.card_filter_le _ _).trans (by simp)
    refine (Finset.sum_le_sum (g := fun _ => ((1 : ℝ) / 2) ^ K) fun p hp => ?_).trans ?_
    · have hp' := Nat.prime_of_mem_primesBelow hp
      have hz : ‖(p : ℂ) ^ (-s)‖ ≤ 1 / 2 := by
        rw [norm_natCast_cpow_neg hp'.ne_zero]; exact rpow_inv_le_half hp'.two_le hs.le
      have h := LittlewoodSharp.norm_sum_add_log_le hz K
      rw [← Complex.sub_re]
      change |(-Complex.log (1 - (p : ℂ) ^ (-s)) -
        ∑ k ∈ Icc 1 K, 1 / (k : ℂ) * ((p : ℂ) ^ (-s)) ^ k).re| ≤ _
      refine (Complex.abs_re_le_norm _).trans ?_
      rw [show -Complex.log (1 - (p : ℂ) ^ (-s)) - ∑ k ∈ Icc 1 K, 1 / (k : ℂ) * ((p : ℂ) ^ (-s)) ^ k
        = -((∑ k ∈ Icc 1 K, 1 / (k : ℂ) * ((p : ℂ) ^ (-s)) ^ k) +
        Complex.log (1 - (p : ℂ) ^ (-s))) by ring, norm_neg]
      refine h.trans ?_
      calc 2 * ‖(p : ℂ) ^ (-s)‖ ^ (K + 1) ≤ 2 * (1 / 2) ^ (K + 1) := by
            gcongr
        _ = (1 / 2) ^ K := by ring
    · rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hcard (by positivity)
  rw [hfin]
  calc |∑ p ∈ Nat.primesBelow N, (-Complex.log (1 - (p : ℂ) ^ (-s))).re +
        ∑' n, (Lf s (n + N)).re - (G N K σ t).re|
      ≤ |∑ p ∈ Nat.primesBelow N, (-Complex.log (1 - (p : ℂ) ^ (-s))).re - (G N K σ t).re| +
        |∑' n, (Lf s (n + N)).re| := by
        rw [show ∀ a b c : ℝ, a + b - c = (a - c) + b by intros; ring]
        exact abs_add_le _ _
    _ ≤ N * (1 / 2) ^ K + ∑' n, b (n + N) := add_le_add hdiff htl
    _ ≤ ε := by linarith

/-! ### Elementary bounds -/

/-- `∑_{p<N} p^{−σ} ≤ 1/(σ−1)`. -/
lemma sum_prime_rpow_le {σ : ℝ} (hσ : 1 < σ) (N : ℕ) :
    ∑ p ∈ Nat.primesBelow N, ((p : ℝ) ^ σ)⁻¹ ≤ 1 / (σ - 1) := by
  set f : ℝ → ℝ := fun x => x ^ (-σ)
  have hsub : ∑ p ∈ Nat.primesBelow N, ((p : ℝ) ^ σ)⁻¹ ≤
      ∑ i ∈ Finset.Ico 1 (N + 1), f ((i + 1 : ℕ) : ℝ) := by
    have himg : ∑ p ∈ Nat.primesBelow N, ((p : ℝ) ^ σ)⁻¹ =
        ∑ i ∈ (Nat.primesBelow N).image (fun p => p - 1), f ((i + 1 : ℕ) : ℝ) := by
      rw [Finset.sum_image]
      · refine Finset.sum_congr rfl fun p hp => ?_
        have h2 := (Nat.prime_of_mem_primesBelow hp).two_le
        simp only [f]
        rw [show p - 1 + 1 = p by omega, Real.rpow_neg (Nat.cast_nonneg _)]
      · intro a ha b hb h
        have := (Nat.prime_of_mem_primesBelow ha).two_le
        have := (Nat.prime_of_mem_primesBelow hb).two_le
        simp only at h; omega
    rw [himg]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun i hi => ?_) (fun _ _ _ => by
      simp only [f]; positivity)
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hi
    have h2 := (Nat.prime_of_mem_primesBelow hp).two_le
    have hlt := Nat.lt_of_mem_primesBelow hp
    simp only [Finset.mem_Ico]; omega
  refine hsub.trans ?_
  have hanti : AntitoneOn f (Set.Icc ((1 : ℕ) : ℝ) ((N + 1 : ℕ) : ℝ)) := by
    intro x hx y hy hxy
    simp only [Set.mem_Icc, Nat.cast_one] at hx hy
    exact Real.rpow_le_rpow_of_nonpos (by linarith) hxy (by linarith)
  have hint := AntitoneOn.sum_le_integral_Ico (by omega : 1 ≤ N + 1) hanti
  refine hint.trans ?_
  have hN1 : (1 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ N + 1)
  rw [integral_rpow (Or.inr ⟨by linarith, by
    rw [Set.uIcc_of_le (by exact_mod_cast (by omega : 1 ≤ N + 1))]
    simp only [Set.mem_Icc, Nat.cast_one, not_and, not_le]; intro h; linarith⟩)]
  have h1 : (((N + 1 : ℕ) : ℝ)) ^ (-σ + 1) ≥ 0 := by positivity
  rw [Nat.cast_one, Real.one_rpow]
  have hs : 0 < σ - 1 := by linarith
  have hs' : -σ + 1 ≠ 0 := by linarith
  have e : ((((N + 1 : ℕ) : ℝ)) ^ (-σ + 1) - 1) / (-σ + 1) =
      (1 - (((N + 1 : ℕ) : ℝ)) ^ (-σ + 1)) / (σ - 1) := by
    field_simp; ring
  rw [e]
  exact div_le_div_of_nonneg_right (by linarith) hs.le

/-- `∑_{k=1}^K z^k ≤ 2z` for `0 ≤ z ≤ 1/2`. -/
lemma geom_le {z : ℝ} (hz0 : 0 ≤ z) (hz : z ≤ 1 / 2) (K : ℕ) :
    ∑ k ∈ Icc 1 K, z ^ k ≤ 2 * z := by
  have h := geom_sum_Ico_le_of_lt_one (m := 1) (n := K + 1) hz0 (by linarith)
  rw [show Finset.Ico 1 (K + 1) = Icc 1 K by ext; simp] at h
  refine h.trans ?_
  rw [pow_one, div_le_iff₀ (by linarith)]; nlinarith

/-- One prime: the Fejér-weighted Taylor sum against `−log(1 − wz)`. -/
lemma main_prime {z : ℝ} (hz0 : 0 ≤ z) (hz : z ≤ 1 / 2) {M K : ℕ} (hM : 1 ≤ M) (hMK : M ≤ K)
    {w : ℝ} (hw : w ^ 2 = 1) :
    |w * ∑ k ∈ Icc 1 K, (1 / (k : ℝ)) * z ^ k * (((M - k : ℕ) : ℝ) / M) * w ^ k -
        w * (-Real.log (1 - w * z))| ≤ 4 * z / M := by
  have habs : |w| = 1 := by
    have := sq_abs w; rw [hw] at this
    nlinarith [abs_nonneg w, sq_nonneg (|w| - 1), sq_nonneg (|w| + 1)]
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hM
  rw [← mul_sub, abs_mul, habs, one_mul]
  -- step 1: drop the Fejér weights
  have h1 : |∑ k ∈ Icc 1 K, (1 / (k : ℝ)) * z ^ k * (((M - k : ℕ) : ℝ) / M) * w ^ k -
      ∑ k ∈ Icc 1 K, (1 / (k : ℝ)) * (w * z) ^ k| ≤ 2 * z / M := by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hterm : ∀ k ∈ Icc 1 K, |(1 / (k : ℝ)) * z ^ k * (((M - k : ℕ) : ℝ) / M) * w ^ k -
        (1 / (k : ℝ)) * (w * z) ^ k| ≤ z ^ k / M := by
      intro k hk
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      have hkpos : (0 : ℝ) < k := by exact_mod_cast hk1
      rw [mul_pow, show (1 / (k : ℝ)) * z ^ k * (((M - k : ℕ) : ℝ) / M) * w ^ k -
        (1 / (k : ℝ)) * (w ^ k * z ^ k) = (1 / (k : ℝ)) * z ^ k * w ^ k *
          ((((M - k : ℕ) : ℝ) / M) - 1) by ring]
      rw [abs_mul, abs_mul, abs_mul, abs_pow, abs_pow, habs, one_pow, mul_one,
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / k), abs_of_nonneg hz0]
      have hw' : |(((M - k : ℕ) : ℝ) / M) - 1| ≤ k / M := by
        rcases le_or_gt k M with hkM | hkM
        · rw [Nat.cast_sub hkM, show ((M : ℝ) - k) / M - 1 = -(k / M) by field_simp; ring,
            abs_neg, abs_of_nonneg (by positivity)]
        · rw [Nat.sub_eq_zero_of_le hkM.le, Nat.cast_zero, zero_div, zero_sub, abs_neg, abs_one,
            le_div_iff₀ hMpos, one_mul]
          exact_mod_cast hkM.le
      calc 1 / (k : ℝ) * z ^ k * |(((M - k : ℕ) : ℝ) / M) - 1| ≤ 1 / (k : ℝ) * z ^ k * (k / M) :=
            mul_le_mul_of_nonneg_left hw' (by positivity)
        _ = z ^ k / M := by field_simp
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [← Finset.sum_div]
    exact div_le_div_of_nonneg_right (geom_le hz0 hz K) hMpos.le
  -- step 2: Taylor
  have h2 : |∑ k ∈ Icc 1 K, (1 / (k : ℝ)) * (w * z) ^ k - (-Real.log (1 - w * z))| ≤ 2 * z / M := by
    have hwz : |w * z| = z := by rw [abs_mul, habs, one_mul, abs_of_nonneg hz0]
    have hzc : ‖((w * z : ℝ) : ℂ)‖ ≤ 1 / 2 := by rw [Complex.norm_real, Real.norm_eq_abs, hwz]; exact hz
    have h := LittlewoodSharp.norm_sum_add_log_le hzc K
    have hpos : 0 < 1 - w * z := by
      have := le_abs_self (w * z); rw [hwz] at this; linarith
    have e : (∑ k ∈ Icc 1 K, (1 / (k : ℂ)) * ((w * z : ℝ) : ℂ) ^ k) +
        Complex.log (1 - ((w * z : ℝ) : ℂ)) =
        ((∑ k ∈ Icc 1 K, (1 / (k : ℝ)) * (w * z) ^ k + Real.log (1 - w * z) : ℝ) : ℂ) := by
      rw [Complex.ofReal_add, Complex.ofReal_log hpos.le]; push_cast; ring_nf
    rw [e, Complex.norm_real, Real.norm_eq_abs, Complex.norm_real, Real.norm_eq_abs, hwz] at h
    rw [sub_neg_eq_add]
    refine h.trans ?_
    have hK : (1 / 2 : ℝ) ^ K ≤ 1 / M := by
      have h2M : (M : ℝ) < 2 ^ M := by exact_mod_cast Nat.lt_two_pow_self
      calc (1 / 2 : ℝ) ^ K ≤ (1 / 2) ^ M := pow_le_pow_of_le_one (by norm_num) (by norm_num) hMK
        _ = 1 / 2 ^ M := by rw [div_pow, one_pow]
        _ ≤ 1 / M := one_div_le_one_div_of_le hMpos h2M.le
    calc 2 * z ^ (K + 1) = 2 * z * z ^ K := by ring
      _ ≤ 2 * z * (1 / 2) ^ K := by gcongr
      _ ≤ 2 * z * (1 / M) := by gcongr
      _ = 2 * z / M := by ring
  calc _ ≤ |∑ k ∈ Icc 1 K, (1 / (k : ℝ)) * z ^ k * (((M - k : ℕ) : ℝ) / M) * w ^ k -
        ∑ k ∈ Icc 1 K, (1 / (k : ℝ)) * (w * z) ^ k| +
        |∑ k ∈ Icc 1 K, (1 / (k : ℝ)) * (w * z) ^ k - (-Real.log (1 - w * z))| := abs_sub_le _ _ _
    _ ≤ 2 * z / M + 2 * z / M := add_le_add h1 h2
    _ = 4 * z / M := by ring

/-! ### The averaged statement -/

/-- The Fejér-weighted main term `∑_{p ∈ S} ∑_{k ≤ K} (1/k) p^{−kσ} (M−k)/M · w^k`. -/
def mainR (S : Finset ℕ) (M : ℕ) (w σ : ℝ) (K : ℕ) : ℝ :=
  ∑ p ∈ S, ∑ k ∈ Icc 1 K, (1 / (k : ℝ)) * ((p : ℝ) ^ (-σ)) ^ k * (((M - k : ℕ) : ℝ) / M) * w ^ k

/-- **Large or small values of `ζ` right of the 1-line.** For `σ > 1`, `M ≥ 1`, `w = ±1`,
`η > 0` and `T` large in terms of `y, M, σ, η` only, some `t ∈ [T, 2T]` has
`w log|ζ(σ+it)| > ∑_{p ≤ y} w·(−log(1 − w p^{−σ})) − 4(1 + log y)/M − 2η`. -/
theorem core_sigma {y M : ℕ} (hM : 1 ≤ M) {w : ℝ} (hw : w ^ 2 = 1) {σ : ℝ} (hσ : 1 < σ)
    {η : ℝ} (hη : 0 < η) {T : ℝ}
    (hT : (4 / (σ - 1) + η) * (4 * (M : ℝ) ^ (Nat.primesBelow (y + 1)).card *
      Ybd M (Nat.primesBelow (y + 1))) < η * T) :
    ∃ t ∈ Set.Icc T (2 * T),
      ∑ p ∈ Nat.primesBelow (y + 1), w * (-Real.log (1 - w * (p : ℝ) ^ (-σ))) -
        4 * (1 + Real.log y) / M - 2 * η < w * Real.log ‖riemannZeta ((σ : ℂ) + t * I)‖ := by
  set S := Nat.primesBelow (y + 1) with hSdef
  have hS : ∀ p ∈ S, p.Prime := fun p hp => Nat.prime_of_mem_primesBelow hp
  have habs : |w| = 1 := by
    have := sq_abs w; rw [hw] at this
    nlinarith [abs_nonneg w, sq_nonneg (|w| - 1), sq_nonneg (|w| + 1)]
  have hσ1 : 0 < σ - 1 := sub_pos.mpr hσ
  set E := 4 * (M : ℝ) ^ S.card * Ybd M S with hEdef
  have hE : 0 ≤ E := by
    have : 0 ≤ Ybd M S := Finset.prod_nonneg fun _ _ => by positivity
    positivity
  have hT0 : 0 ≤ T := by
    have : 0 ≤ (4 / (σ - 1) + η) * E := mul_nonneg (by positivity) hE
    by_contra h; push_neg at h; nlinarith
  obtain ⟨N, K, hN, hK, happrox⟩ := approx hσ hη (y + 1) M
  have hsub : S ⊆ Nat.primesBelow N := fun p hp => by
    have := Nat.lt_of_mem_primesBelow hp
    exact Nat.mem_primesBelow.mpr ⟨by omega, hS p hp⟩
  set a : ℕ → ℕ → ℝ := fun p k => (1 / (k : ℝ)) * ((p : ℝ) ^ (-σ)) ^ k with hadef
  have hG : ∀ t, G N K σ t = ∑ p ∈ Nat.primesBelow N, ∑ k ∈ Icc 1 K,
      (a p k : ℂ) * ee (-(t * Real.log (p ^ k : ℕ))) := by
    intro t; unfold G
    refine sum_congr rfl fun p hp => sum_congr rfl fun k _ => ?_
    rw [cpow_term (Nat.prime_of_mem_primesBelow hp).ne_zero]
    simp only [a]; push_cast; ring
  set c : ℕ → ℕ → ℂ := fun p k => if p ∈ S then (((M - k : ℕ) : ℂ) / M) * (w : ℂ) ^ k else 0
    with hcdef
  have hmean : ∀ p ∈ Nat.primesBelow N, ∀ k ∈ Icc 1 K,
      ‖(∫ t in T..2 * T, (Phi S M w t : ℂ) * ee (-(t * Real.log (p ^ k : ℕ)))) - T * c p k‖ ≤ E := by
    intro p hp k hk
    by_cases hpS : p ∈ S
    · simp only [c, if_pos hpS]; exact mean_pow_mem M w hS hw hM hT0 hpS k
    · simp only [c, if_neg hpS, mul_zero, sub_zero]
      exact mean_pow_not_mem M w hS hw hM hT0 (Nat.prime_of_mem_primesBelow hp) hpS
        (Finset.mem_Icc.mp hk).1
  have hcont : ∀ p k : ℕ, Continuous fun t : ℝ =>
      (Phi S M w t : ℂ) * ee (-(t * Real.log (p ^ k : ℕ))) := by
    intro p k
    have := continuous_Phi S M w
    have := continuous_ee
    fun_prop
  have hint : (∫ t in T..2 * T, (Phi S M w t : ℂ) * G N K σ t) =
      ∑ p ∈ Nat.primesBelow N, ∑ k ∈ Icc 1 K, (a p k : ℂ) *
        ∫ t in T..2 * T, (Phi S M w t : ℂ) * ee (-(t * Real.log (p ^ k : ℕ))) := by
    have e1 : (fun t => (Phi S M w t : ℂ) * G N K σ t) = fun t => ∑ p ∈ Nat.primesBelow N,
        ∑ k ∈ Icc 1 K, (a p k : ℂ) * ((Phi S M w t : ℂ) * ee (-(t * Real.log (p ^ k : ℕ)))) := by
      funext t; rw [hG, Finset.mul_sum]
      refine sum_congr rfl fun p _ => ?_
      rw [Finset.mul_sum]; refine sum_congr rfl fun k _ => by ring
    rw [e1, intervalIntegral.integral_finsetSum (fun p _ => by
      apply Continuous.intervalIntegrable
      exact continuous_finsetSum _ fun k _ => (hcont p k).const_smul (a p k : ℂ))]
    refine sum_congr rfl fun p _ => ?_
    rw [intervalIntegral.integral_finsetSum (fun k _ => by
      apply Continuous.intervalIntegrable; exact (hcont p k).const_smul (a p k : ℂ))]
    refine sum_congr rfl fun k _ => ?_
    rw [intervalIntegral.integral_const_mul]
  have ha0 : ∀ p k, 0 ≤ a p k := fun p k => by simp only [a]; positivity
  have hmass : ∑ p ∈ Nat.primesBelow N, ∑ k ∈ Icc 1 K, a p k ≤ 2 / (σ - 1) := by
    calc _ ≤ ∑ p ∈ Nat.primesBelow N, 2 * ((p : ℝ) ^ σ)⁻¹ := sum_le_sum fun p hp => by
          have hp' := Nat.prime_of_mem_primesBelow hp
          have hz : (p : ℝ) ^ (-σ) = ((p : ℝ) ^ σ)⁻¹ := Real.rpow_neg (Nat.cast_nonneg _) σ
          calc ∑ k ∈ Icc 1 K, a p k ≤ ∑ k ∈ Icc 1 K, ((p : ℝ) ^ (-σ)) ^ k :=
                sum_le_sum fun k hk => by
                  simp only [a]
                  have : (1 : ℝ) ≤ k := by exact_mod_cast (Finset.mem_Icc.mp hk).1
                  rw [div_mul_eq_mul_div, one_mul]; exact div_le_self (by positivity) this
            _ ≤ 2 * (p : ℝ) ^ (-σ) := geom_le (by positivity)
                (by rw [hz]; exact rpow_inv_le_half hp'.two_le hσ.le) K
            _ = _ := by rw [hz]
      _ = 2 * ∑ p ∈ Nat.primesBelow N, ((p : ℝ) ^ σ)⁻¹ := by rw [Finset.mul_sum]
      _ ≤ 2 * (1 / (σ - 1)) := by gcongr; exact sum_prime_rpow_le hσ N
      _ = 2 / (σ - 1) := by ring
  have hmainC : (mainR S M w σ K : ℂ) =
      ∑ p ∈ Nat.primesBelow N, ∑ k ∈ Icc 1 K, (a p k : ℂ) * c p k := by
    unfold mainR
    rw [← Finset.sum_subset hsub (fun p _ hpS => by simp [c, hpS])]
    push_cast
    refine sum_congr rfl fun p hp => sum_congr rfl fun k _ => ?_
    simp only [c, if_pos hp, a]; push_cast; ring
  have hJc : ‖(∫ t in T..2 * T, (Phi S M w t : ℂ) * G N K σ t) - T * (mainR S M w σ K : ℂ)‖ ≤
      (2 / (σ - 1)) * E := by
    rw [hint, hmainC, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    calc _ ≤ ∑ p ∈ Nat.primesBelow N, ∑ k ∈ Icc 1 K, a p k * E := sum_le_sum fun p hp => by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine (norm_sum_le _ _).trans (sum_le_sum fun k hk => ?_)
          rw [show (a p k : ℂ) * (∫ t in T..2 * T, (Phi S M w t : ℂ) *
              ee (-(t * Real.log (p ^ k : ℕ)))) - T * ((a p k : ℂ) * c p k) =
              (a p k : ℂ) * ((∫ t in T..2 * T, (Phi S M w t : ℂ) *
              ee (-(t * Real.log (p ^ k : ℕ)))) - T * c p k) by ring,
            norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (ha0 p k)]
          exact mul_le_mul_of_nonneg_left (hmean p hp k hk) (ha0 p k)
      _ = (∑ p ∈ Nat.primesBelow N, ∑ k ∈ Icc 1 K, a p k) * E := by
          rw [Finset.sum_mul]; refine sum_congr rfl fun p _ => by rw [Finset.sum_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right hmass hE
  -- real forms
  set g : ℝ → ℝ := fun t => w * (G N K σ t).re
  have hgc : Continuous g := by
    have := continuous_G N K σ
    simp only [g]; fun_prop
  have hJ : (∫ t in T..2 * T, Phi S M w t * g t) =
      w * (∫ t in T..2 * T, (Phi S M w t : ℂ) * G N K σ t).re := by
    have e : (fun t => Phi S M w t * g t) =
        fun t => w * Complex.reCLM ((Phi S M w t : ℂ) * G N K σ t) := by
      funext t; simp only [g, Complex.reCLM_apply, Complex.re_ofReal_mul]; ring
    rw [e, intervalIntegral.integral_const_mul]
    congr 1
    refine Complex.reCLM.intervalIntegral_comp_comm ?_
    apply Continuous.intervalIntegrable
    have := continuous_Phi S M w
    have := continuous_G N K σ
    fun_prop
  have hI : |(∫ t in T..2 * T, Phi S M w t) - T| ≤ E := by
    have h := mean_one M w hS hw hM hT0
    rw [intervalIntegral.integral_ofReal, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs] at h
    exact h
  set A := w * mainR S M w σ K
  have hmainabs : |mainR S M w σ K| ≤ 2 / (σ - 1) := by
    refine le_trans ?_ hmass
    unfold mainR
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun p _ => Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun p _ _ => Finset.sum_nonneg fun k _ => ha0 p k))
    refine Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun k _ => ?_
    rw [abs_mul, abs_mul, abs_pow, habs, one_pow, mul_one]
    have h1 : |(((M - k : ℕ) : ℝ) / M)| ≤ 1 := by
      rw [abs_of_nonneg (by positivity), div_le_one (by exact_mod_cast hM)]
      exact_mod_cast Nat.sub_le M k
    calc |1 / (k : ℝ) * ((p : ℝ) ^ (-σ)) ^ k| * |(((M - k : ℕ) : ℝ) / M)| ≤
        |1 / (k : ℝ) * ((p : ℝ) ^ (-σ)) ^ k| * 1 := mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
      _ = a p k := by rw [mul_one, abs_of_nonneg (ha0 p k)]
  have hAabs : |A| ≤ 2 / (σ - 1) := by simp only [A]; rw [abs_mul, habs, one_mul]; exact hmainabs
  have hJbd : T * A - (2 / (σ - 1)) * E ≤ ∫ t in T..2 * T, Phi S M w t * g t := by
    rw [hJ]
    have h1 : |(∫ t in T..2 * T, (Phi S M w t : ℂ) * G N K σ t).re - T * mainR S M w σ K| ≤
        (2 / (σ - 1)) * E := by
      refine le_trans ?_ hJc
      rw [show T * mainR S M w σ K = ((T : ℂ) * (mainR S M w σ K : ℂ)).re by
        rw [← Complex.ofReal_mul, Complex.ofReal_re], ← Complex.sub_re]
      exact Complex.abs_re_le_norm _
    have h2 : |w * (∫ t in T..2 * T, (Phi S M w t : ℂ) * G N K σ t).re - T * A| ≤
        (2 / (σ - 1)) * E := by
      simp only [A]
      rw [show w * (∫ t in T..2 * T, (Phi S M w t : ℂ) * G N K σ t).re -
        T * (w * mainR S M w σ K) = w * ((∫ t in T..2 * T, (Phi S M w t : ℂ) * G N K σ t).re -
          T * mainR S M w σ K) by ring, abs_mul, habs, one_mul]
      exact h1
    linarith [(abs_le.mp h2).1]
  -- choose the point
  obtain ⟨t, ht, hgt⟩ := exists_ge_of_weight (by linarith : T ≤ 2 * T) (continuous_Phi S M w)
    hgc (Phi_nonneg S M w) (c := A - η) (by
      have hcI : (A - η) * (∫ t in T..2 * T, Phi S M w t) ≤ (A - η) * T + |A - η| * E := by
        have := abs_le.mp hI
        have h' : (A - η) * ((∫ t in T..2 * T, Phi S M w t) - T) ≤ |A - η| * E := by
          calc _ ≤ |(A - η) * ((∫ t in T..2 * T, Phi S M w t) - T)| := le_abs_self _
            _ = |A - η| * |(∫ t in T..2 * T, Phi S M w t) - T| := abs_mul _ _
            _ ≤ |A - η| * E := mul_le_mul_of_nonneg_left hI (abs_nonneg _)
        linarith
      have hcabs : |A - η| ≤ 2 / (σ - 1) + η := by
        refine (abs_sub _ _).trans ?_; rw [abs_of_pos hη]; linarith
      have : |A - η| * E ≤ (2 / (σ - 1) + η) * E := mul_le_mul_of_nonneg_right hcabs hE
      have hT' : (4 / (σ - 1) + η) * E < η * T := hT
      have h4 : 4 / (σ - 1) = 2 / (σ - 1) + 2 / (σ - 1) := by ring
      nlinarith)
  refine ⟨t, ht, ?_⟩
  -- compare with the main term
  have hlow : ∑ p ∈ S, w * (-Real.log (1 - w * (p : ℝ) ^ (-σ))) - 4 * (1 + Real.log y) / M ≤ A := by
    simp only [A, mainR]
    rw [Finset.mul_sum]
    have hsum : ∑ p ∈ S, 4 * (p : ℝ) ^ (-σ) / M ≤ 4 * (1 + Real.log y) / M := by
      rw [← Finset.sum_div, ← Finset.mul_sum]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      refine mul_le_mul_of_nonneg_left ((Finset.sum_le_sum fun p hp => ?_).trans
        (LittlewoodSharp.sum_inv_primes_le y)) (by norm_num)
      have hp' := hS p hp
      rw [Real.rpow_neg (Nat.cast_nonneg _), one_div]
      refine inv_anti₀ (by exact_mod_cast hp'.pos) ?_
      simpa using Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hp'.one_lt.le) hσ.le
    have hper : ∀ p ∈ S, w * (-Real.log (1 - w * (p : ℝ) ^ (-σ))) - 4 * (p : ℝ) ^ (-σ) / M ≤
        w * ∑ k ∈ Icc 1 K, (1 / (k : ℝ)) * ((p : ℝ) ^ (-σ)) ^ k * (((M - k : ℕ) : ℝ) / M) * w ^ k := by
      intro p hp
      have hp' := hS p hp
      have hz : (p : ℝ) ^ (-σ) = ((p : ℝ) ^ σ)⁻¹ := Real.rpow_neg (Nat.cast_nonneg _) σ
      have h := main_prime (z := (p : ℝ) ^ (-σ)) (by positivity)
        (by rw [hz]; exact rpow_inv_le_half hp'.two_le hσ.le) hM hK hw
      linarith [(abs_le.mp h).1]
    have := Finset.sum_le_sum hper
    rw [Finset.sum_sub_distrib] at this
    linarith
  have hap := happrox t
  have hwz : w * (G N K σ t).re - η ≤ w * Real.log ‖riemannZeta ((σ : ℂ) + t * I)‖ := by
    have : |w * Real.log ‖riemannZeta ((σ : ℂ) + t * I)‖ - w * (G N K σ t).re| ≤ η := by
      rw [← mul_sub, abs_mul, habs, one_mul]; exact hap
    linarith [(abs_le.mp this).1]
  simp only [g] at hgt
  linarith

end LeanClassics.LittlewoodOmega
