import LeanClassics.IharaZeta
import LeanClassics.IharaPrime

/-!
# Ihara's Euler product over prime cycles

A *prime cycle class* of length `d` in a graph `G` is a shift orbit of a closed non-backtracking
tailless dart cycle of length `d` that is not a power of a shorter one (`IharaPrime.primeCount`
for the relation `IharaZeta.NB G`); `primeCount G d` counts them. Ihara's zeta function is
defined as the Euler product `Z(u) = ∏_{[P]} (1 − u^{ν(P)})⁻¹` over those classes (Ihara 1966,
Sunada 1986, Terras, *Zeta functions of graphs*, Def. 2.2 and §2.3); `IharaZeta.iharaZeta` is its
logarithmic form `exp(∑ N_m u^m / m)`.

* `cycleCount_eq_sum`: `N_n = ∑_{d ∣ n} d · π_d` for `n ≥ 1`.
* `hasProd_iharaZeta`: for `‖u‖ < 1` and `‖u‖ · #darts < 1`,
  `∏_{d ≥ 1} ((1 − u^d)⁻¹)^{π_d}` converges (`HasProd`) to `iharaZeta G u`.
* `ihara_euler_product`: under the same bound the Euler product equals `det(I − uB)⁻¹`, and for a
  `(q+1)`-regular graph, `q ≥ 1`, the zeros of `det(I − uB)` in `1/q < ‖u‖ < 1` lie on
  `‖u‖ = 1/√q` iff `G` is Ramanujan: Ihara's theorem for the zeta function defined by its
  Euler product.
* `primeCount_triangle`, `primeCount_K4_three`: kernel-evaluated class counts (`2` and `8`).
-/

open Matrix Finset Complex

set_option linter.unusedSectionVars false

noncomputable section

namespace LeanClassics.IharaEuler

open IharaBass IharaRamanujan IharaZeta

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The number of prime cycle classes of length `d`. -/
def primeCount (d : ℕ) : ℕ := IharaPrime.primeCount (NB G) d

lemma cycleCount_eq_card_cyc (n : ℕ) : cycleCount G n = #(IharaPrime.cyc (NB G) n) := rfl

/-- `N_n = ∑_{d ∣ n} d · π_d`. -/
theorem cycleCount_eq_sum {n : ℕ} (hn : 0 < n) :
    cycleCount G n = ∑ d ∈ n.divisors, d * primeCount G d :=
  IharaPrime.card_cyc_eq_sum_mul (NB G) hn

lemma primeCount_le (d : ℕ) : primeCount G d ≤ Fintype.card G.Dart ^ d := by
  rcases Nat.eq_zero_or_pos d with h0 | hd
  · simp [primeCount, IharaPrime.primeCount, h0]
  have h1 : primeCount G d ≤ d * primeCount G d := Nat.le_mul_of_pos_left _ hd
  have h2 : d * primeCount G d ≤ cycleCount G d := by
    rw [cycleCount_eq_sum G hd]
    exact Finset.single_le_sum (f := fun d => d * primeCount G d) (fun _ _ => Nat.zero_le _)
      (Nat.mem_divisors_self d hd.ne')
  have h3 : cycleCount G d ≤ Fintype.card G.Dart ^ d := by
    rw [cycleCount_eq_card_cyc]
    exact (card_le_univ _).trans (by simp)
  omega

/-- The double family `π_d u^{dk} / k`. -/
def term (u : ℂ) (c : ℕ+ × ℕ+) : ℂ := (primeCount G c.1 : ℂ) * (u ^ ((c.1 : ℕ) * c.2) / (c.2 : ℕ))

lemma norm_term_le {u : ℂ} (hu1 : ‖u‖ < 1) (c : ℕ+ × ℕ+) :
    ‖term G u c‖ ≤ (Fintype.card G.Dart * ‖u‖) ^ (c.1.natPred + 1) * ‖u‖ ^ c.2.natPred := by
  obtain ⟨⟨d, hd⟩, ⟨k, hk⟩⟩ := c
  obtain ⟨d, rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  simp only [term, PNat.natPred, PNat.mk_coe, Nat.add_sub_cancel, norm_mul, norm_div, norm_pow,
    Complex.norm_natCast]
  have hk1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 1 k
  have hpc : (primeCount G (d + 1) : ℝ) ≤ (Fintype.card G.Dart : ℝ) ^ (d + 1) := by
    exact_mod_cast primeCount_le G (d + 1)
  have hpow : ‖u‖ ^ ((d + 1) * (k + 1)) ≤ ‖u‖ ^ (d + 1) * ‖u‖ ^ k := by
    rw [← pow_add]
    exact pow_le_pow_of_le_one (norm_nonneg _) hu1.le (by nlinarith)
  calc (primeCount G (d + 1) : ℝ) * (‖u‖ ^ ((d + 1) * (k + 1)) / ((k + 1 : ℕ) : ℝ))
      ≤ (Fintype.card G.Dart : ℝ) ^ (d + 1) * (‖u‖ ^ (d + 1) * ‖u‖ ^ k) := by
        gcongr
        exact (div_le_self (by positivity) hk1).trans hpow
    _ = _ := by rw [mul_pow, mul_assoc]

lemma summable_term {u : ℂ} (hu1 : ‖u‖ < 1) (hu : ‖u‖ * Fintype.card G.Dart < 1) :
    Summable (term G u) := by
  let e : ℕ+ × ℕ+ ≃ ℕ × ℕ := Equiv.prodCongr Equiv.pnatEquivNat Equiv.pnatEquivNat
  have hg : Summable fun p : ℕ × ℕ =>
      (Fintype.card G.Dart * ‖u‖) ^ (p.1 + 1) * ‖u‖ ^ p.2 := by
    have hD : (0 : ℝ) ≤ Fintype.card G.Dart * ‖u‖ := by positivity
    have h1 : Summable fun n : ℕ => (Fintype.card G.Dart * ‖u‖) ^ (n + 1) :=
      (summable_geometric_of_lt_one hD (by linarith)).comp_injective (add_left_injective 1)
    exact Summable.mul_of_nonneg (f := fun n : ℕ => (Fintype.card G.Dart * ‖u‖) ^ (n + 1))
      (g := fun n : ℕ => ‖u‖ ^ n) h1 (summable_geometric_of_lt_one (norm_nonneg _) hu1)
      (fun n => pow_nonneg hD _) (fun n => pow_nonneg (norm_nonneg _) _)
  have hg' : Summable ((fun p : ℕ × ℕ =>
      (Fintype.card G.Dart * ‖u‖) ^ (p.1 + 1) * ‖u‖ ^ p.2) ∘ e) := e.summable_iff.mpr hg
  exact Summable.of_norm_bounded hg' (norm_term_le G hu1)

/-- `∑_{k ≥ 1} u^{dk} / k = −log(1 − u^d)`. -/
lemma hasSum_inner {u : ℂ} (hu1 : ‖u‖ < 1) (d : ℕ+) :
    HasSum (fun k : ℕ+ => term G u (d, k)) ((primeCount G d : ℂ) * -log (1 - u ^ (d : ℕ))) := by
  have hz : ‖u ^ (d : ℕ)‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hu1 d.ne_zero
  have h := hasSum_taylorSeries_neg_log hz
  have h' : HasSum (fun k : ℕ+ => (u ^ (d : ℕ)) ^ (k : ℕ) / (k : ℕ)) (-log (1 - u ^ (d : ℕ))) := by
    refine (Function.Injective.hasSum_iff PNat.coe_injective (fun x hx => ?_)).mpr h
    have : x = 0 := by
      by_contra h0; exact hx ⟨⟨x, Nat.pos_of_ne_zero h0⟩, rfl⟩
    simp [this]
  simpa only [term, pow_mul] using h'.mul_left (primeCount G d : ℂ)

/-- Regrouping the double family by `m = d k` gives `N_m u^m / m`. -/
lemma hasSum_regroup {u : ℂ} (hu1 : ‖u‖ < 1) (hu : ‖u‖ * Fintype.card G.Dart < 1) :
    HasSum (fun m : ℕ+ => (cycleCount G m : ℂ) * u ^ (m : ℕ) / (m : ℕ)) (∑' c, term G u c) := by
  have hs := (summable_term G hu1 hu).hasSum
  rw [← sigmaAntidiagonalEquivProd.hasSum_iff] at hs
  refine hs.sigma fun m => ?_
  convert hasSum_fintype _ using 1
  rw [Finset.univ_eq_attach]
  refine Eq.trans ?_ (Finset.sum_attach (m : ℕ).divisorsAntidiagonal
      (fun x : ℕ × ℕ => (primeCount G x.1 : ℂ) * (u ^ (x.1 * x.2) / (x.2 : ℕ)))).symm
  rw [Nat.sum_divisorsAntidiagonal (fun x y => (primeCount G x : ℂ) * (u ^ (x * y) / (y : ℕ))),
    cycleCount_eq_sum G m.pos]
  push_cast
  rw [Finset.sum_mul, Finset.sum_div]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hdm := Nat.dvd_of_mem_divisors hd
  have hd0 : (d : ℂ) ≠ 0 := by exact_mod_cast (Nat.pos_of_mem_divisors hd).ne'
  have hq0 : ((m / d : ℕ) : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.div_pos (Nat.le_of_dvd m.pos hdm) (Nat.pos_of_mem_divisors hd)).ne'
  have hm : (m : ℂ) = (d : ℂ) * ((m / d : ℕ) : ℂ) := by
    exact_mod_cast (Nat.mul_div_cancel' hdm).symm
  rw [Nat.mul_div_cancel' hdm, hm]
  field_simp

/-- **Ihara's Euler product**: `∏_{d ≥ 1} ((1 − u^d)⁻¹)^{π_d} = Z(u)` for `‖u‖ < 1` and
`‖u‖ · #darts < 1`. -/
theorem hasProd_iharaZeta {u : ℂ} (hu1 : ‖u‖ < 1) (hu : ‖u‖ * Fintype.card G.Dart < 1) :
    HasProd (fun d : ℕ+ => ((1 - u ^ (d : ℕ))⁻¹) ^ primeCount G d) (iharaZeta G u) := by
  have h1 := (summable_term G hu1 hu).hasSum.prod_fiberwise (hasSum_inner G hu1)
  have h2 := hasSum_regroup G hu1 hu
  rw [← Equiv.pnatEquivNat.symm.hasSum_iff] at h2
  have h3 : ∑' m : ℕ, (cycleCount G (m + 1) : ℂ) * u ^ (m + 1) / (m + 1) = ∑' c, term G u c := by
    refine Eq.trans ?_ h2.tsum_eq
    refine tsum_congr fun m => ?_
    simp [Equiv.pnatEquivNat]
  have h4 := h1.cexp
  rw [← h3] at h4
  have h5 : iharaZeta G u =
      cexp (∑' m : ℕ, (cycleCount G (m + 1) : ℂ) * u ^ (m + 1) / (m + 1)) := rfl
  rw [h5]
  convert h4 using 1
  funext d
  have hz : (1 - u ^ (d : ℕ)) ≠ 0 := by
    intro h
    have : ‖u‖ ^ (d : ℕ) = 1 := by rw [← norm_pow, ← (sub_eq_zero.mp h)]; simp
    exact (pow_lt_one₀ (norm_nonneg _) hu1 d.ne_zero).ne this
  simp only [Function.comp_apply]
  rw [mul_neg, Complex.exp_neg, Complex.exp_nat_mul, Complex.exp_log hz, inv_pow]

lemma row_sum_hashimoto_le_card (d : G.Dart) :
    ∑ e, ‖hashimoto G d e‖ ≤ Fintype.card G.Dart := by
  refine (row_sum_hashimoto_le G d).trans ?_
  rw [← G.dart_fst_fiber_card_eq_degree]
  exact_mod_cast card_le_univ _

/-- **Ihara's theorem, Euler-product form.** For `‖u‖ < 1` and `‖u‖ · #darts < 1` the Euler
product over prime cycle classes converges to `Z(u) = det(I − uB)⁻¹`; for a `(q+1)`-regular
graph, `q ≥ 1`, the Riemann hypothesis for the zeros of `det(I − uB)` holds iff `G` is
Ramanujan. -/
theorem ihara_euler_product {u : ℂ} (hu1 : ‖u‖ < 1) (hu : ‖u‖ * Fintype.card G.Dart < 1) :
    HasProd (fun d : ℕ+ => ((1 - u ^ (d : ℕ))⁻¹) ^ primeCount G d)
      (det (1 - u • hashimoto G))⁻¹ := by
  rw [← eq_inv_of_mul_eq_one_left (iharaZeta_mul_det G (row_sum_hashimoto_le_card G) hu)]
  exact hasProd_iharaZeta G hu1 hu

theorem ihara_euler_rh_iff_ramanujan {q : ℕ} (hq : 1 ≤ q) (hreg : G.IsRegularOfDegree (q + 1)) :
    (∀ u : ℂ, ‖u‖ < 1 → ‖u‖ * Fintype.card G.Dart < 1 →
      HasProd (fun d : ℕ+ => ((1 - u ^ (d : ℕ))⁻¹) ^ primeCount G d)
        (det (1 - u • hashimoto G))⁻¹) ∧ (IharaRH G q ↔ IsRamanujan G q) :=
  ⟨fun _ hu1 hu => ihara_euler_product G hu1 hu, ihara_rh_iff_ramanujan G hq hreg⟩

/-! ### Small checks of the class count, by kernel evaluation -/

/-- `N_3 = 6 = 3 · π_3` for the triangle, and `π_1 = 0`: so `π_3 = 2`, the two orientations. -/
theorem primeCount_triangle : primeCount (⊤ : SimpleGraph (Fin 3)) 3 = 2 := by
  have h := cycleCount_eq_sum (⊤ : SimpleGraph (Fin 3)) (n := 3) (by norm_num)
  have h1 := cycleCount_eq_sum (⊤ : SimpleGraph (Fin 3)) (n := 1) (by norm_num)
  rw [cycleCount_triangle] at h
  have hc1 : cycleCount (⊤ : SimpleGraph (Fin 3)) 1 = 0 := by decide
  rw [hc1] at h1
  rw [show (3 : ℕ).divisors = {1, 3} by decide, Finset.sum_pair (by norm_num)] at h
  simp at h1
  omega

/-- `N_3 = 24 = 3 · π_3` for `K₄`, and `π_1 = 0`: so `π_3 = 8`, the four triangles in two
orientations. -/
theorem primeCount_K4_three : primeCount (⊤ : SimpleGraph (Fin 4)) 3 = 8 := by
  have h := cycleCount_eq_sum (⊤ : SimpleGraph (Fin 4)) (n := 3) (by norm_num)
  have h1 := cycleCount_eq_sum (⊤ : SimpleGraph (Fin 4)) (n := 1) (by norm_num)
  rw [cycleCount_K4_three] at h
  have hc1 : cycleCount (⊤ : SimpleGraph (Fin 4)) 1 = 0 := by decide
  rw [hc1] at h1
  rw [show (3 : ℕ).divisors = {1, 3} by decide, Finset.sum_pair (by norm_num)] at h
  simp at h1
  omega

end LeanClassics.IharaEuler
