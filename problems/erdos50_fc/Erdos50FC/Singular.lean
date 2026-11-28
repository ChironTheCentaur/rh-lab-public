import Erdos50FC.Continuous
import Erdos50FC.SingularAnalysis
import LeanClassics.RobinMertensExplicit

/-!
# Erdős #50, rung R4b: `f' = 0` a.e. on `[0,1]` (Erdős 1939), hence FC's `erdos_50_singular`

The analysis half is
`Erdos50FC/SingularAnalysis.lean`; this file supplies the number theory and assembles.

For `N = y⁸`, R4a's decomposition `f(c) = ∑_{T ⊆ P_N} G_N(c/h_T)/w_T` is fed to `cover_ineq` with
`good = {T ⊆ P_y : ∑_{p∈T} log p ≤ 4 log y}`, `η_T = e^{-L_T}/y²`:
* good mass `∑_good 1/w_T ≥ (1/64)/ρ_N` (Markov on `L_T` with Mertens' first theorem, and
  `ρ_N/ρ_y ≥ 1/32` from Mertens' third);
* tail `G_N(1-η) ≤ 2/(Nη)` (Markov on `∑_{p ∣ n} 1/p`, all `p > N`);
* error and cover length `≪ log y / y`.
-/

open Filter Finset Real Topology MeasureTheory
open scoped Nat

namespace Erdos50
namespace Sing

open AtE Cont

/-! ### 1. Sums over subsets of a set of primes -/

/-- `L_T = ∑_{p ∈ T} log p`. -/
noncomputable def L (T : Finset ℕ) : ℝ := ∑ p ∈ T, Real.log p

/-- `Q_P = ∏_{p ∈ P} (1 - 1/p)`. -/
noncomputable def Q (P : Finset ℕ) : ℝ := ∏ p ∈ P, (1 - 1 / (p : ℝ))

lemma Q_pos {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) : 0 < Q P :=
  Finset.prod_pos fun p hp => one_sub_inv_pos (hP p hp)

lemma w_pos {T : Finset ℕ} (hT : ∀ p ∈ T, p.Prime) : 0 < w T :=
  lt_of_lt_of_le one_pos (w_ge_one hT)

lemma w_insert {q : ℕ} {T : Finset ℕ} (hq : q ∉ T) : w (insert q T) = ((q : ℝ) - 1) * w T := by
  rw [w, Finset.prod_insert hq, ← w]

lemma L_insert {q : ℕ} {T : Finset ℕ} (hq : q ∉ T) : L (insert q T) = Real.log q + L T := by
  rw [L, Finset.sum_insert hq, ← L]

lemma inv_Q_insert {q : ℕ} {P : Finset ℕ} (hq : q ∉ P) (hqp : q.Prime) :
    1 / Q (insert q P) = (1 + 1 / ((q : ℝ) - 1)) * (1 / Q P) := by
  have hq1 : (1 : ℝ) < q := by exact_mod_cast hqp.one_lt
  rw [Q, Finset.prod_insert hq, ← Q]
  have : (1 : ℝ) - 1 / q ≠ 0 := (one_sub_inv_pos hqp).ne'
  field_simp
  ring

/-- `∑_{T ⊆ P} 1/w_T = 1/Q_P`. -/
lemma sum_inv_w (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) :
    ∑ T ∈ P.powerset, 1 / w T = 1 / Q P := by
  induction P using Finset.induction_on with
  | empty => simp [w, Q]
  | insert q P hq ih =>
    have hP' : ∀ p ∈ P, p.Prime := fun p hp => hP p (mem_insert_of_mem hp)
    have hqp := hP q (mem_insert_self q P)
    have hq1 : (1 : ℝ) < q := by exact_mod_cast hqp.one_lt
    rw [Finset.sum_powerset_insert hq, inv_Q_insert hq hqp, ← ih hP', add_mul, one_mul, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun T hT => ?_
    have hqT : q ∉ T := fun h => hq (Finset.mem_powerset.mp hT h)
    rw [w_insert hqT]
    have := w_pos (fun p hp => hP' p (Finset.mem_powerset.mp hT hp))
    have : (q : ℝ) - 1 ≠ 0 := by linarith
    field_simp

/-- `∑_{T ⊆ P} L_T/w_T = (1/Q_P) ∑_{p ∈ P} log p / p`. -/
lemma sum_L_div_w (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) :
    ∑ T ∈ P.powerset, L T / w T = (1 / Q P) * ∑ p ∈ P, Real.log p / p := by
  induction P using Finset.induction_on with
  | empty => simp [L]
  | insert q P hq ih =>
    have hP' : ∀ p ∈ P, p.Prime := fun p hp => hP p (mem_insert_of_mem hp)
    have hqp := hP q (mem_insert_self q P)
    have hq1 : (1 : ℝ) < q := by exact_mod_cast hqp.one_lt
    have hq0 : (q : ℝ) - 1 ≠ 0 := by linarith
    rw [Finset.sum_powerset_insert hq, inv_Q_insert hq hqp, Finset.sum_insert hq]
    have h2 : ∑ T ∈ P.powerset, L (insert q T) / w (insert q T) =
        (1 / ((q : ℝ) - 1)) * (∑ T ∈ P.powerset, L T / w T) +
          (Real.log q / ((q : ℝ) - 1)) * ∑ T ∈ P.powerset, 1 / w T := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun T hT => ?_
      have hqT : q ∉ T := fun h => hq (Finset.mem_powerset.mp hT h)
      have := w_pos (fun p hp => hP' p (Finset.mem_powerset.mp hT hp))
      rw [w_insert hqT, L_insert hqT]
      field_simp
      ring
    rw [h2, ih hP', sum_inv_w P hP']
    have hq0' : (q : ℝ) ≠ 0 := by linarith
    field_simp
    ring

/-- Markov on `L_T`: the subsets with `L_T > t` carry `1/w`-mass at most `(1/Q_P)(∑ log p/p)/t`. -/
lemma sum_bad_le (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) {t : ℝ} (ht : 0 < t) :
    ∑ T ∈ P.powerset.filter (fun T => t < L T), 1 / w T ≤
      (1 / Q P) * (∑ p ∈ P, Real.log p / p) / t := by
  rw [le_div_iff₀ ht, ← sum_L_div_w P hP, Finset.sum_mul]
  calc ∑ T ∈ P.powerset.filter (fun T => t < L T), 1 / w T * t
      ≤ ∑ T ∈ P.powerset.filter (fun T => t < L T), L T / w T := by
        refine Finset.sum_le_sum fun T hT => ?_
        obtain ⟨hT1, hT2⟩ := Finset.mem_filter.mp hT
        have := w_pos (fun p hp => hP p (Finset.mem_powerset.mp hT1 hp))
        rw [div_mul_eq_mul_div, one_mul]
        exact div_le_div_of_nonneg_right hT2.le this.le
    _ ≤ ∑ T ∈ P.powerset, L T / w T := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun T hT _ => ?_
        have := w_pos (fun p hp => hP p (Finset.mem_powerset.mp hT hp))
        refine div_nonneg (Finset.sum_nonneg fun p hp => Real.log_natCast_nonneg p) this.le

/-! ### 2. The tail law: `G_N(1-η) ≤ 2/(Nη)` -/

lemma totient_ge_of_Tn_empty {N n : ℕ} (hn : Tn N n = ∅) : (n : ℝ) * (1 - sY N n) ≤ φ n := by
  rw [totient_eq_mul_prod]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg n)
  have hfil : n.primeFactors.filter (fun p => ¬ p ≤ N) = n.primeFactors := by
    refine Finset.filter_true_of_mem fun p hp hpN => ?_
    have : p ∈ Tn N n := mem_Tn.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le _, hpN⟩, Nat.prime_of_mem_primeFactors hp⟩,
      Nat.dvd_of_mem_primeFactors hp⟩
    rw [hn] at this; exact Finset.notMem_empty _ this
  rw [sY, hfil]
  apply one_sub_sum_le_prod
  · intro p _; positivity
  · intro p hp
    have := (Nat.prime_of_mem_primeFactors hp).one_lt
    rw [div_le_one (by positivity)]; exact_mod_cast this.le

section Tail

variable {N : ℕ} (hN : 2 ≤ N) (hS : ∀ c : ℝ, ∃ v, (S c).HasDensity v)
include hN hS

lemma G_tail {η : ℝ} (hη : 0 < η) : G N (1 - η) ≤ 2 / (N * η) := by
  classical
  have hv := hd_G hN hS (1 - η)
  rw [hasDensity_iff] at hv
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  apply le_of_tendsto hv
  filter_upwards [eventually_gt_atTop 0] with b hb
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  rw [div_le_iff₀ hb', cnt_eq_card]
  set B := (Finset.Ioc 0 b).filter (fun n => η ≤ sY N n)
  have hsub : (Finset.range b).filter (· ∈ Z N ∅ (1 - η)) ⊆ B := by
    intro n hn
    obtain ⟨hnb, hnZ⟩ := Finset.mem_filter.mp hn
    have hn0 : n ≠ 0 := fun h => not_mem_Z_zero N ∅ (1 - η) (h ▸ hnZ)
    obtain ⟨hT, hlt⟩ := hnZ
    have hn0' : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn0
    refine Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨Nat.pos_of_ne_zero hn0,
      (Finset.mem_range.mp hnb).le⟩, ?_⟩
    by_contra hcon
    push Not at hcon
    have := totient_ge_of_Tn_empty hT
    have : (n : ℝ) * (1 - η) < n * (1 - sY N n) := mul_lt_mul_of_pos_left (by linarith) hn0'
    linarith
  have hcard : η * B.card ≤ 2 * b / N := by
    calc η * B.card = ∑ n ∈ B, η := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ n ∈ B, sY N n := Finset.sum_le_sum fun n hn => (Finset.mem_filter.mp hn).2
      _ ≤ ∑ n ∈ Finset.Ioc 0 b, sY N n :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun n _ _ => Finset.sum_nonneg fun p _ => by positivity
      _ ≤ 2 * b / N := sum_sY_le N b (by omega)
  have h1 : (((Finset.range b).filter (· ∈ Z N ∅ (1 - η))).card : ℝ) ≤ B.card := by
    exact_mod_cast Finset.card_le_card hsub
  have h2 : (B.card : ℝ) ≤ 2 / (N * η) * b := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    nlinarith [div_mul_cancel₀ (2 * (b : ℝ)) hN0.ne']
  exact h1.trans h2

lemma G_nonneg (c : ℝ) : 0 ≤ G N c := hd_nonneg (hd_G hN hS c)

lemma G_const {x y : ℝ} (hx : 1 < x) (hy : 1 < y) : G N x = G N y := by
  have h1 := hd_G hN hS x
  have h2 := hd_G hN hS y
  rw [Z_empty_eq_C0 hN hx] at h1
  rw [Z_empty_eq_C0 hN hy] at h2
  exact (hd_unique h1 (hd_C0 N)).trans (hd_unique h2 (hd_C0 N)).symm

lemma G_monotone : Monotone (G N) := fun _ _ h => G_mono hN hS h

end Tail

/-! ### 3. Mertens -/

lemma primesLE_eq (n : ℕ) : Nat.primesLE n = primesTo n := by
  ext p
  simp only [Nat.primesLE, Nat.primesBelow, primesTo, Finset.mem_filter, Finset.mem_range,
    Finset.mem_Icc]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨⟨Nat.zero_le _, by omega⟩, h2⟩
  · rintro ⟨⟨-, h1⟩, h2⟩; exact ⟨by omega, h2⟩

/-- Two-sided Mertens: eventually `(L/2) log x ≤ 1/ρ(⌊x⌋) ≤ 2 L log x`, `L = e^γ`. -/
lemma eventually_inv_rho :
    ∀ᶠ x : ℝ in atTop,
      Real.exp Real.eulerMascheroniConstant / 2 * Real.log x ≤ 1 / rho ⌊x⌋₊ ∧
      1 / rho ⌊x⌋₊ ≤ 2 * Real.exp Real.eulerMascheroniConstant * Real.log x := by
  have hM := LeanClassics.MertensThird.tendsto_prod_div_log
  set E := Real.exp Real.eulerMascheroniConstant
  have hE : 0 < E := Real.exp_pos _
  have h1 := hM.eventually (lt_mem_nhds (show E / 2 < E by linarith))
  have h2 := hM.eventually (gt_mem_nhds (show E < 2 * E by linarith))
  filter_upwards [h1, h2, eventually_gt_atTop (Real.exp 1)] with x hx1 hx2 hxe
  have hlog : 0 < Real.log x := Real.log_pos (by linarith [Real.add_one_le_exp (1 : ℝ)])
  have hrho : 1 / rho ⌊x⌋₊ = ∏ p ∈ Finset.Icc 0 ⌊x⌋₊ with p.Prime, (1 - 1 / (p : ℝ))⁻¹ := by
    rw [rho, primesTo, Finset.prod_inv_distrib, one_div]
  rw [hrho]
  rw [lt_div_iff₀ hlog] at hx1
  rw [div_lt_iff₀ hlog] at hx2
  constructor <;> linarith

/-! ### 4. Good mass, and `e^{±L_T}` -/

lemma one_le_log_of_ge {y : ℕ} (hy : 1000 ≤ y) : 1 ≤ Real.log y := by
  rw [Real.le_log_iff_exp_le (by positivity)]
  have : (1000 : ℝ) ≤ y := by exact_mod_cast hy
  linarith [Real.exp_one_lt_d9]

/-- For `y ≥ 1000`: `∑_{T ⊆ P_y, L_T ≤ 4 log y} 1/w_T ≥ (1/2)/ρ_y`. -/
lemma good_mass {y : ℕ} (hy : 1000 ≤ y) :
    (1 / 2) * (1 / rho y) ≤
      ∑ T ∈ (primesTo y).powerset.filter (fun T => L T ≤ 4 * Real.log y), 1 / w T := by
  have hP : ∀ p ∈ primesTo y, p.Prime := fun p hp => prime_of_mem_primesTo hp
  have hQ : Q (primesTo y) = rho y := rfl
  have hly := one_le_log_of_ge hy
  have ht : 0 < 4 * Real.log y := by linarith
  have hbad := sum_bad_le (primesTo y) hP ht
  have hm := LeanClassics.RobinMertensExplicit.sum_log_div_prime_le hy
  rw [primesLE_eq] at hm
  have htot := sum_inv_w (primesTo y) hP
  rw [← Finset.sum_filter_add_sum_filter_not (primesTo y).powerset
    (fun T => L T ≤ 4 * Real.log y)] at htot
  simp only [not_le] at htot
  rw [hQ] at hbad htot
  have hr : 0 < 1 / rho y := by have := rho_pos y; positivity
  have hS0 : 0 ≤ ∑ p ∈ primesTo y, Real.log p / p :=
    Finset.sum_nonneg fun p _ => div_nonneg (Real.log_natCast_nonneg p) (Nat.cast_nonneg p)
  have hb2 : (1 / rho y) * (∑ p ∈ primesTo y, Real.log p / p) / (4 * Real.log y) ≤
      (1 / 2) * (1 / rho y) := by
    rw [div_le_iff₀ ht]
    nlinarith
  linarith

lemma exp_L {T : Finset ℕ} (hT : ∀ p ∈ T, p.Prime) : Real.exp (L T) = ∏ p ∈ T, (p : ℝ) := by
  rw [L, Real.exp_sum]
  exact Finset.prod_congr rfl fun p hp => Real.exp_log (by exact_mod_cast (hT p hp).pos)

lemma exp_neg_L_le {T : Finset ℕ} (hT : ∀ p ∈ T, p.Prime) : Real.exp (-L T) ≤ 1 / w T := by
  rw [Real.exp_neg, exp_L hT, w, one_div, ← Finset.prod_inv_distrib, ← Finset.prod_inv_distrib]
  apply Finset.prod_le_prod₀
  · intro p hp
    have := (hT p hp).pos; positivity
  · intro p hp
    have h1 : (1 : ℝ) < p := by exact_mod_cast (hT p hp).one_lt
    exact inv_anti₀ (by linarith) (by linarith)

lemma h_le_one {T : Finset ℕ} (hT : ∀ p ∈ T, p.Prime) : h T ≤ 1 := by
  have := prod_anti (Finset.empty_subset T) hT
  simpa [h] using this

/-! ### 5. Assembly -/

lemma monotoneOn_f (f : ℝ → ℝ) (hf : IsDistributionOfPhiRatio f) : MonotoneOn f (Set.Icc 0 1) :=
  fun c hc c' hc' hcc => hd_le (hf c hc) (hf c' hc') fun n (hn : (φ n : ℝ) < c * n) =>
    show (φ n : ℝ) < c' * n from lt_of_lt_of_le hn (mul_le_mul_of_nonneg_right hcc (Nat.cast_nonneg n))

lemma f_eq_F (f : ℝ → ℝ) (hf : IsDistributionOfPhiRatio f) {N : ℕ} (hN : 2 ≤ N) :
    Set.EqOn f (fun x => ∑ T ∈ (primesTo N).powerset, 1 / w T * G N (x / h T)) (Set.Icc 0 1) := by
  intro c hc
  have h1 : (S c).HasDensity (f c) := hf c hc
  rw [hd_unique h1 (hd_S_sum hN (hS_of_hf hf) c)]
  exact Finset.sum_congr rfl fun T _ => by rw [div_eq_inv_mul, one_div]

/-- **R4b.** `f' = 0` almost everywhere on `[0,1]` (Erdős 1939). -/
theorem ae_derivWithin_eq_zero (f : ℝ → ℝ) (hf : IsDistributionOfPhiRatio f) :
    ∀ᵐ x ∂(volume.restrict (Set.Icc (0 : ℝ) 1)), derivWithin f (Set.Icc 0 1) x = 0 := by
  have hS := hS_of_hf hf
  set E := Real.exp Real.eulerMascheroniConstant with hE_def
  have hE : 0 < E := Real.exp_pos _
  refine ae_zero_of_covers (monotoneOn_f f hf) (c := 1 / 64) (by norm_num) ?_
  intro ε hε
  have hev := eventually_inv_rho
  have h1 := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually hev
  have h2 := ((tendsto_natCast_atTop_atTop (R := ℝ)).comp
    (tendsto_pow_atTop (by norm_num : (8 : ℕ) ≠ 0))).eventually hev
  obtain ⟨y, ⟨hy1a, -⟩, ⟨-, hy2b⟩, hy3, hy4⟩ :=
    (h1.and (h2.and ((eventually_ge_atTop 1000).and (eventually_ge_atTop ⌈64 * E / ε⌉₊)))).exists
  simp only [Function.comp_apply, Nat.floor_natCast] at hy1a hy2b
  set N := y ^ 8 with hN_def
  have hy0 : (1000 : ℝ) ≤ y := by exact_mod_cast hy3
  have hypos : (0 : ℝ) < y := by linarith
  have hN : 2 ≤ N := le_trans (by omega) (Nat.le_self_pow (by norm_num) y)
  have hNr : (N : ℝ) = (y : ℝ) ^ 8 := by simp [hN_def]
  have hlogN : Real.log (N : ℝ) = 8 * Real.log y := by rw [hNr, Real.log_pow]; norm_num
  have hlogy : Real.log y ≤ y := by linarith [Real.log_le_sub_one_of_pos hypos]
  have hlog1 := one_le_log_of_ge hy3
  have hyε : 64 * E / ε ≤ y := (Nat.le_ceil _).trans (by exact_mod_cast hy4)
  have hyε' : 64 * E ≤ ε * y := by rw [div_le_iff₀ hε] at hyε; linarith
  -- Mertens consequences
  set R := 1 / rho N with hR
  have hR0 : 0 < R := by have := rho_pos N; positivity
  have hRle : R ≤ 16 * E * y := by
    have := hy2b; rw [hlogN] at this; nlinarith
  have hry : (1 / 32) * R ≤ 1 / rho y := by
    have := hy2b; rw [hlogN] at this; nlinarith
  -- the data
  set I := (primesTo N).powerset with hI
  set good := (primesTo y).powerset.filter (fun T => L T ≤ 4 * Real.log y) with hgood_def
  set K : ℝ := (y : ℝ) ^ 2 with hK
  have hK1 : 1 < K := by rw [hK]; nlinarith
  set η : Finset ℕ → ℝ := fun T => Real.exp (-L T) / K with hη
  set F := fun x => ∑ T ∈ I, 1 / w T * G N (x / h T) with hF
  have hprI : ∀ T ∈ I, ∀ p ∈ T, p.Prime := fun T hT p hp =>
    prime_of_mem_primesTo (Finset.mem_powerset.mp hT hp)
  have hyN : primesTo y ⊆ primesTo N := by
    intro p hp
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hp
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le _, ?_⟩, h2⟩
    exact (Finset.mem_Icc.mp h1).2.trans (Nat.le_self_pow (by norm_num) y)
  have hgood : good ⊆ I := fun T hT =>
    Finset.mem_powerset.mpr ((Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1).trans hyN)
  have hhpos : ∀ T ∈ I, 0 < h T := fun T hT => h_pos (hprI T hT)
  have hh1 : ∀ T ∈ I, h T ≤ 1 := fun T hT => h_le_one (hprI T hT)
  have ha : ∀ T ∈ I, 0 ≤ 1 / w T := fun T hT => (one_div_pos.mpr (w_pos (hprI T hT))).le
  have hη0 : ∀ T ∈ good, 0 ≤ η T := fun T _ => by positivity
  have hη1 : ∀ T ∈ good, η T < 1 := fun T _ => by
    rw [hη, div_lt_one (by linarith)]
    calc Real.exp (-L T) ≤ 1 := Real.exp_le_one_iff.mpr (by
            simp only [neg_nonpos, L]
            exact Finset.sum_nonneg fun p _ => Real.log_natCast_nonneg p)
      _ < K := hK1
  have hGm := G_monotone hN hS
  have hGc : ∀ x y : ℝ, 1 < x → 1 < y → G N x = G N y := fun x y hx hy => G_const hN hS hx hy
  -- f = F on Ioo 0 1, so their derivatives agree there
  have hEq : Set.EqOn (deriv f) (deriv F) (Set.Ioo 0 1) :=
    ((f_eq_F f hf hN).mono Set.Ioo_subset_Icc_self).deriv isOpen_Ioo
  have hUsub := U_subset h good η (fun T hT => hhpos T (hgood hT)) (fun T hT => hh1 T (hgood hT)) hη1
  have hUm := measurableSet_U good h η
  refine ⟨U good h η, hUsub, hUm, ?_, ?_⟩
  · -- length of the cover
    refine (volume_U h good η).trans ?_
    rw [← ENNReal.ofReal_sum_of_nonneg fun T hT =>
      mul_nonneg (hhpos T (hgood hT)).le (hη0 T hT)]
    apply ENNReal.ofReal_le_ofReal
    calc ∑ T ∈ good, h T * η T ≤ ∑ T ∈ good, 1 / w T / K := by
          refine Finset.sum_le_sum fun T hT => ?_
          have hTI := hgood hT
          calc h T * η T ≤ η T := mul_le_of_le_one_left (hη0 T hT) (hh1 T hTI)
            _ ≤ 1 / w T / K := div_le_div_of_nonneg_right (exp_neg_L_le (hprI T hTI)) (by linarith)
      _ ≤ ∑ T ∈ I, 1 / w T / K :=
          Finset.sum_le_sum_of_subset_of_nonneg hgood fun T hT _ => div_nonneg (ha T hT) (by linarith)
      _ = R / K := by
          rw [← Finset.sum_div, hI, sum_inv_w _ fun p hp => prime_of_mem_primesTo hp]; rfl
      _ ≤ ε := by
          rw [div_le_iff₀ (by linarith), hK]
          nlinarith
  · -- the cover inequality
    have hci := cover_ineq I (fun T => 1 / w T) h hGm hhpos hh1 ha good hgood η hη0 hη1
    have hiF := integral_F I (fun T => 1 / w T) h hGm hGc hhpos hh1
    set B := ∫ x in (0 : ℝ)..1, deriv (G N) x with hB
    have hB0 : 0 ≤ B := by
      have hmem := (hGm.monotoneOn (Set.uIcc 0 1)).intervalIntegral_deriv_mem_uIcc
      have : G N 0 ≤ G N 1 := hGm zero_le_one
      rw [Set.uIcc_of_le (by linarith)] at hmem
      exact hmem.1
    have hsumI : ∑ T ∈ I, 1 / w T = R := by
      rw [hI, sum_inv_w _ fun p hp => prime_of_mem_primesTo hp]; rfl
    have hA : ∫ x in Set.Ioo (0 : ℝ) 1, deriv f x = R * B := by
      rw [setIntegral_congr_fun measurableSet_Ioo hEq, ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le zero_le_one, hiF, hsumI]
    have hU : ∫ x in U good h η, deriv f x = ∫ x in U good h η, deriv F x :=
      setIntegral_congr_fun hUm fun x hx => hEq (hUsub hx)
    rw [hA, hU]
    refine le_trans ?_ hci
    -- per-T tail
    have htail : ∀ T ∈ good, G N (1 - η T) - G N 0 ≤ 2 / K := by
      intro T hT
      have hTI := hgood hT
      have hLT := (Finset.mem_filter.mp hT).2
      have hηpos : 0 < η T := by positivity
      have h0 := G_nonneg hN hS 0
      have ht := G_tail hN hS hηpos
      have hexp : 1 / (y : ℝ) ^ 4 ≤ Real.exp (-L T) := by
        rw [Real.exp_neg, one_div]
        apply inv_anti₀ (Real.exp_pos _)
        calc Real.exp (L T) ≤ Real.exp (4 * Real.log y) := Real.exp_le_exp.mpr hLT
          _ = (y : ℝ) ^ 4 := by
              rw [show 4 * Real.log (y : ℝ) = Real.log ((y : ℝ) ^ 4) by rw [Real.log_pow]; norm_num,
                Real.exp_log (by positivity)]
      have hNη : K ≤ N * η T := by
        rw [hNr, hη, hK, mul_div_assoc']
        rw [le_div_iff₀ (by positivity)]
        have : (y : ℝ) ^ 8 * (1 / (y : ℝ) ^ 4) = (y : ℝ) ^ 4 := by field_simp
        nlinarith [mul_le_mul_of_nonneg_left hexp (by positivity : (0 : ℝ) ≤ (y : ℝ) ^ 8)]
      have : 2 / (N * η T) ≤ 2 / K := div_le_div_of_nonneg_left (by norm_num) (by linarith) hNη
      linarith
    have hgm := good_mass hy3
    have hgood_mass : (1 / 64) * R ≤ ∑ T ∈ good, 1 / w T := by linarith
    have herr : ∑ T ∈ good, 1 / w T * (G N (1 - η T) - G N 0) ≤ R * (2 / K) := by
      calc ∑ T ∈ good, 1 / w T * (G N (1 - η T) - G N 0) ≤ ∑ T ∈ good, 1 / w T * (2 / K) :=
            Finset.sum_le_sum fun T hT => mul_le_mul_of_nonneg_left (htail T hT) (ha T (hgood hT))
        _ = (∑ T ∈ good, 1 / w T) * (2 / K) := by rw [Finset.sum_mul]
        _ ≤ (∑ T ∈ I, 1 / w T) * (2 / K) := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            exact Finset.sum_le_sum_of_subset_of_nonneg hgood fun T hT _ => ha T hT
        _ = R * (2 / K) := by rw [hsumI]
    have hRK : R * (2 / K) ≤ ε := by
      rw [hK, mul_div_assoc', div_le_iff₀ (by positivity)]
      nlinarith
    have hsplit : ∑ T ∈ good, 1 / w T * (B - (G N (1 - η T) - G N 0)) =
        B * ∑ T ∈ good, 1 / w T - ∑ T ∈ good, 1 / w T * (G N (1 - η T) - G N 0) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun T _ => by ring
    rw [hsplit]
    nlinarith [mul_le_mul_of_nonneg_left hgood_mass hB0]

open Set in
/-- **FC's `erdos_50_singular`** (Erdős 1939), in FC's exact wording, for every `f` with
`IsDistributionOfPhiRatio f`. -/
theorem erdos_50_singular (f : ℝ → ℝ) (hf : IsDistributionOfPhiRatio f) :
    IsPurelySingularOn f (Icc 0 1) :=
  (singular_iff_ae f hf).mpr (ae_derivWithin_eq_zero f hf)

end Sing
end Erdos50
