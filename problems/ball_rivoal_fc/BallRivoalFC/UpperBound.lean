import BallRivoalFC.SprangL15
import BallRivoalFC.DnGrowth

/-!
# Rung R6: the upper bound `d_n^s · r_n^{(D,j)} → 0` for `s` large (Sprang §3; crude form of Lemma 2.1's limit)

Sprang, arXiv:1802.09410v1, §2 Lemma 2.1 (for odd `s ≥ 3D + 1`: `lim (r_n^{(D,j)})^{1/n} = g_D(x₀(s), s)` and the
ratio limit, following Zudilin arXiv:1801.09895 Lemma 4, the case `D = 2`) and §3 (choice of `s`). We prove no bound
in terms of `g_D`: a crude geometric bound replaces the upper half of Lemma 2.1, which is all §3 needs. No Stirling,
no saddle point. Hypotheses `1 ≤ D`, `j ≤ D`, `3D + 1 ≤ s` and an explicit inequality between `s` and `D`
(`UpperRate D s`); no oddness or parity needed here.

With `r_n^{(D,j)} = ∑_{m ≥ 0} R_n^{(D)}(m + 1 + j/D)` (`sprangRn`, the series of `sprang_lemma15`):

* `sprangR_eq_zero_lattice`: the terms with `m + 2 ≤ n` vanish (a numerator factor `t − n + i/D` is zero);
* `factorial_div_piN_le`: `n! / ∏_{j=0}^{n} (n+j) ≤ 3/4ⁿ` (from `4ⁿ ≤ (2n+1)·binom(2n,n)`);
* `sprangR_nonneg`, `sprangR_le` (termwise, `t ≥ n ≥ 1`, `k = s − (3D+1)`):
  `0 ≤ R_n^{(D)}(t) ≤ D^{6(D−1)n} · (3/4ⁿ)^k · 3^{3Dn+1} / t^{3D+1}`;
* `sprangRn_le`: `0 ≤ r_n ≤ D^{6(D−1)n} (3/4ⁿ)^k 3^{3Dn+1} · ∑_{m≥0} 1/(m+1)²`;
* `tendsto_dn_pow_mul_sprangRn` (**the R6 goal**): if `3D + 1 ≤ s` and `3^s · D^{6(D−1)} · 27^D < 4^{s−(3D+1)}` then
  `d_n^s · r_n^{(D,j)} → 0`, using `d_n ≤ 3ⁿ` eventually (R5, `e < 3`);
* `eventually_upperRate`: that inequality holds for all large `s` (any fixed `D ≥ 1`), so
  `eventually_tendsto_dn_pow_mul_sprangRn`: for all large `s`, every `j ≤ D` has `d_n^s r_n^{(D,j)} → 0`.

The rate: with `k = s − (3D+1)`, the `s`-dependent factor is `(n!/∏_{j=0}^{n}(t+j))^k ≤ (3/4ⁿ)^k`; against
`d_n^s ≤ 3^{ns}` this leaves `3^{k+1} · (3^{3D+1} D^{6(D−1)} 27^D · (3/4)^k)ⁿ`, and the bracket is `< 1` for large `s`
because `D^{6(D−1)} 27^D 3^{3D+1}` does not depend on `s`.
-/

namespace BallRivoalFC

open Finset Filter Topology
open scoped Nat

/-- Sprang's series `r_n^{(D,j)} = ∑_{m ≥ 0} R_n^{(D)}(m + 1 + j/D)` (the left side of `sprang_lemma15`). -/
noncomputable def sprangRn (D n s j : ℕ) : ℝ := ∑' m : ℕ, sprangR D n s ((m : ℝ) + 1 + j / D)

/-- The explicit condition on `s` (for fixed `D`) under which the upper bound closes. -/
def UpperRate (D s : ℕ) : Prop :=
  (3 : ℝ) ^ s * (D : ℝ) ^ (6 * (D - 1)) * 27 ^ D < 4 ^ (s - (3 * D + 1))

/-! ## Vanishing below `n` -/

/-- The terms of `r_n^{(D,j)}` with `m + 2 ≤ n` vanish: the numerator factor with index `D(n−m−1) − j` is `0`. -/
theorem sprangR_eq_zero_lattice {D n s j m : ℕ} (hD : 1 ≤ D) (hj : j ≤ D) (hm : m + 2 ≤ n) :
    sprangR D n s ((m : ℝ) + 1 + j / D) = 0 := by
  have hjle : j ≤ D * (n - m - 1) := hj.trans (Nat.le_mul_of_pos_right D (by omega))
  have hle : D * (n - m - 1) ≤ 3 * D * n := by
    calc D * (n - m - 1) ≤ D * n := Nat.mul_le_mul_left _ (by omega)
      _ ≤ 3 * D * n := by nlinarith
  have hDne : (D : ℝ) ≠ 0 := by positivity
  have h0 : ∏ i ∈ range (3 * D * n + 1), ((m : ℝ) + 1 + j / D - n + (i : ℝ) / D) = 0 := by
    apply prod_eq_zero (i := D * (n - m - 1) - j)
    · exact mem_range.2 (by omega)
    · rw [Nat.cast_sub hjle, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ n - m),
        Nat.cast_sub (by omega : m ≤ n)]
      field_simp
      ring
  unfold sprangR
  rw [h0]
  simp

/-! ## `n! / ∏_{j=0}^{n} (n+j) ≤ 3/4ⁿ` -/

/-- `∏_{j=0}^{n} (n + j) = n · binom(2n, n) · n!`. -/
lemma prod_range_add_eq (n : ℕ) :
    ∏ j ∈ range (n + 1), (n + j) = n * (n.centralBinom * n !) := by
  rw [prod_range_succ', add_zero, mul_comm]
  congr 1
  have hasc : ∏ j ∈ range n, (n + (j + 1)) = (n + 1).ascFactorial n := by
    rw [Nat.ascFactorial_eq_prod_range]
    exact prod_congr rfl fun j _ => by ring
  rw [hasc]
  have h1 : n ! * (n + 1).ascFactorial n = (n + n)! := Nat.factorial_mul_ascFactorial n n
  have h2 : n.centralBinom * n ! * n ! = (2 * n)! := by
    have := Nat.choose_mul_factorial_mul_factorial (n := 2 * n) (k := n) (by omega)
    rw [show 2 * n - n = n by omega] at this
    rw [Nat.centralBinom]; exact this
  rw [show n + n = 2 * n by ring, ← h2] at h1
  have hf : 0 < n ! := Nat.factorial_pos n
  nlinarith [h1]

/-- `n! / ∏_{j=0}^{n} (n + j) ≤ 3/4ⁿ` for `n ≥ 1`. -/
theorem factorial_div_piN_le {n : ℕ} (hn : 1 ≤ n) :
    (n ! : ℝ) / ∏ j ∈ range (n + 1), ((n : ℝ) + j) ≤ 3 / 4 ^ n := by
  have hP : ∏ j ∈ range (n + 1), ((n : ℝ) + j) = (n : ℝ) * (n.centralBinom * n !) := by
    have := congrArg (fun x : ℕ => (x : ℝ)) (prod_range_add_eq n)
    push_cast at this
    exact this
  have h4 : (4 : ℝ) ^ n ≤ (2 * n + 1) * n.centralBinom := by
    exact_mod_cast Nat.four_pow_le_two_mul_add_one_mul_centralBinom n
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hcb : (0 : ℝ) < n.centralBinom := by exact_mod_cast Nat.centralBinom_pos n
  have hf : (0 : ℝ) < n ! := by exact_mod_cast Nat.factorial_pos n
  rw [hP, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_pos hcb hf]

/-! ## Termwise bound -/

theorem sprangR_nonneg {D n s : ℕ} (hn : 1 ≤ n) {t : ℝ} (ht : (n : ℝ) ≤ t) : 0 ≤ sprangR D n s t := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  unfold sprangR
  refine div_nonneg (mul_nonneg (by positivity) (prod_nonneg fun i _ => ?_))
    (prod_nonneg fun j _ => pow_nonneg (by linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]) _)
  have : (0 : ℝ) ≤ (i : ℝ) / D := by positivity
  linarith

/-- **Termwise bound** (`t ≥ n ≥ 1`, `s ≥ 3D + 1`, `k = s − (3D+1)`):
`R_n^{(D)}(t) ≤ D^{6(D−1)n} · (3/4ⁿ)^k · (3^{3Dn+1} / t^{3D+1})`. -/
theorem sprangR_le {D n s : ℕ} (hD : 1 ≤ D) (hn : 1 ≤ n) (hs : 3 * D + 1 ≤ s) {t : ℝ} (ht : (n : ℝ) ≤ t) :
    sprangR D n s t ≤
      (D : ℝ) ^ (6 * (D - 1) * n) * (3 / 4 ^ n) ^ (s - (3 * D + 1)) * (3 ^ (3 * D * n + 1) / t ^ (3 * D + 1)) := by
  set k := s - (3 * D + 1) with hk
  set N : ℝ := ∏ i ∈ range (3 * D * n + 1), (t - n + i / D) with hN
  set P : ℝ := ∏ j ∈ range (n + 1), (t + j) with hP
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have ht0 : 0 < t := by linarith
  have hDpos : (0 : ℝ) < D := by exact_mod_cast hD
  -- the pieces
  have hPt : t ^ (n + 1) ≤ P := by
    calc t ^ (n + 1) = ∏ _j ∈ range (n + 1), t := by rw [prod_const, card_range]
      _ ≤ P := prod_le_prod₀ (fun _ _ => ht0.le) fun j _ => by
          have : (0 : ℝ) ≤ j := by positivity
          linarith
  have hP0 : 0 < P := lt_of_lt_of_le (by positivity) hPt
  have hPn : ∏ j ∈ range (n + 1), ((n : ℝ) + j) ≤ P :=
    prod_le_prod₀ (fun j _ => by positivity) fun j _ => by linarith
  have hA : (n ! : ℝ) / P ≤ 3 / 4 ^ n :=
    (div_le_div_of_nonneg_left (by positivity) (prod_pos fun j _ => by positivity) hPn).trans
      (factorial_div_piN_le hn)
  have hA0 : 0 ≤ (n ! : ℝ) / P := by positivity
  have hN0 : 0 ≤ N := prod_nonneg fun i _ => by
    have : (0 : ℝ) ≤ (i : ℝ) / D := by positivity
    linarith
  have hNle : N ≤ (3 * t) ^ (3 * D * n + 1) := by
    calc N ≤ ∏ _i ∈ range (3 * D * n + 1), (3 * t) :=
          prod_le_prod₀ (fun i _ => by
            have : (0 : ℝ) ≤ (i : ℝ) / D := by positivity
            linarith) fun i hi => by
            have hi' : (i : ℝ) ≤ 3 * D * n := by exact_mod_cast Nat.lt_succ_iff.mp (mem_range.mp hi)
            have : (i : ℝ) / D ≤ 3 * n := by
              rw [div_le_iff₀ hDpos]; linarith
            linarith
      _ = (3 * t) ^ (3 * D * n + 1) := by rw [prod_const, card_range]
  have hfac : (n ! : ℝ) ≤ t ^ n := by
    have : (n ! : ℝ) ≤ (n : ℝ) ^ n := by exact_mod_cast Nat.factorial_le_pow n
    exact this.trans (pow_le_pow_left₀ (by positivity) ht n)
  have hM : (n ! : ℝ) ^ 2 * N / P ^ (3 * D + 2) ≤ 3 ^ (3 * D * n + 1) / t ^ (3 * D + 1) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    calc (n ! : ℝ) ^ 2 * N * t ^ (3 * D + 1) ≤ (t ^ n) ^ 2 * (3 * t) ^ (3 * D * n + 1) * t ^ (3 * D + 1) := by
          gcongr
      _ = 3 ^ (3 * D * n + 1) * (t ^ (n + 1)) ^ (3 * D + 2) := by ring
      _ ≤ 3 ^ (3 * D * n + 1) * P ^ (3 * D + 2) := by gcongr
  have hM0 : 0 ≤ (n ! : ℝ) ^ 2 * N / P ^ (3 * D + 2) := by positivity
  -- the factorisation
  have hR : sprangR D n s t =
      (D : ℝ) ^ (6 * (D - 1) * n) * ((n ! : ℝ) / P) ^ k * ((n ! : ℝ) ^ 2 * N / P ^ (3 * D + 2)) := by
    unfold sprangR
    rw [prod_pow, ← hN, ← hP, show s - (3 * D - 1) = k + 2 by omega, show s + 1 = k + (3 * D + 2) by omega,
      pow_add, pow_add, div_pow]
    field_simp
  rw [hR]
  gcongr

/-! ## The series -/

lemma summable_inv_succ_sq : Summable (fun m : ℕ => 1 / ((m : ℝ) + 1) ^ 2) := by
  have := (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)
  refine this.congr fun m => ?_
  push_cast; rfl

/-- The `n`-dependent factor of the bound. -/
noncomputable def upperE (D n s : ℕ) : ℝ :=
  (D : ℝ) ^ (6 * (D - 1) * n) * (3 / 4 ^ n) ^ (s - (3 * D + 1)) * 3 ^ (3 * D * n + 1)

lemma upperE_nonneg (D n s : ℕ) : 0 ≤ upperE D n s := by unfold upperE; positivity

/-- Every term of `r_n^{(D,j)}` is in `[0, E_n/(m+1)²]`. -/
theorem sprangR_term_bound {D n s j : ℕ} (hD : 1 ≤ D) (hj : j ≤ D) (hn : 1 ≤ n) (hs : 3 * D + 1 ≤ s) (m : ℕ) :
    0 ≤ sprangR D n s ((m : ℝ) + 1 + j / D) ∧
      sprangR D n s ((m : ℝ) + 1 + j / D) ≤ upperE D n s * (1 / ((m : ℝ) + 1) ^ 2) := by
  by_cases hm : m + 2 ≤ n
  · rw [sprangR_eq_zero_lattice hD hj hm]
    exact ⟨le_rfl, mul_nonneg (upperE_nonneg _ _ _) (by positivity)⟩
  · set t : ℝ := (m : ℝ) + 1 + j / D with htdef
    have hjD : (0 : ℝ) ≤ (j : ℝ) / D := by positivity
    have hmt : (m : ℝ) + 1 ≤ t := by linarith
    have hnt : (n : ℝ) ≤ t := by
      have : (n : ℝ) ≤ m + 1 := by exact_mod_cast (by omega : n ≤ m + 1)
      linarith
    refine ⟨sprangR_nonneg hn hnt, (sprangR_le hD hn hs hnt).trans ?_⟩
    have h1 : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
    have hpow : ((m : ℝ) + 1) ^ 2 ≤ t ^ (3 * D + 1) :=
      calc ((m : ℝ) + 1) ^ 2 ≤ t ^ 2 := by gcongr
        _ ≤ t ^ (3 * D + 1) := pow_le_pow_right₀ (h1.trans hmt) (by omega)
    rw [upperE, mul_div_assoc', mul_one_div, mul_assoc, mul_assoc]
    gcongr

/-- `0 ≤ r_n^{(D,j)} ≤ E_n · ∑_{m ≥ 0} 1/(m+1)²`. -/
theorem sprangRn_le {D n s j : ℕ} (hD : 1 ≤ D) (hj : j ≤ D) (hn : 1 ≤ n) (hs : 3 * D + 1 ≤ s) :
    0 ≤ sprangRn D n s j ∧
      sprangRn D n s j ≤ upperE D n s * ∑' m : ℕ, 1 / ((m : ℝ) + 1) ^ 2 := by
  have hb := sprangR_term_bound hD hj hn hs
  have hsum : Summable (fun m : ℕ => upperE D n s * (1 / ((m : ℝ) + 1) ^ 2)) :=
    summable_inv_succ_sq.mul_left _
  refine ⟨tsum_nonneg fun m => (hb m).1, ?_⟩
  rw [← tsum_mul_left]
  exact Summable.tsum_le_tsum (fun m => (hb m).2)
    (Summable.of_nonneg_of_le (fun m => (hb m).1) (fun m => (hb m).2) hsum) hsum

/-! ## The limit -/

/-- `(3ⁿ)^s · E_n = 3^{k+1} · qⁿ` with `q = 3^s D^{6(D−1)} 27^D / 4^k`. -/
lemma pow_mul_upperE (D n s : ℕ) :
    ((3 : ℝ) ^ n) ^ s * upperE D n s =
      3 ^ (s - (3 * D + 1) + 1) *
        ((3 : ℝ) ^ s * (D : ℝ) ^ (6 * (D - 1)) * 27 ^ D / 4 ^ (s - (3 * D + 1))) ^ n := by
  unfold upperE
  rw [show (27 : ℝ) = 3 ^ 3 by norm_num]
  rw [div_pow, div_pow, mul_pow, mul_pow]
  simp only [← pow_mul]
  field_simp
  ring

/-- **R6.** Under `UpperRate D s`, `d_n^s · r_n^{(D,j)} → 0` for every `j ≤ D`. -/
theorem tendsto_dn_pow_mul_sprangRn {D s j : ℕ} (hD : 1 ≤ D) (hj : j ≤ D) (hs : 3 * D + 1 ≤ s)
    (hq : UpperRate D s) :
    Tendsto (fun n => (dn n : ℝ) ^ s * sprangRn D n s j) atTop (𝓝 0) := by
  set q : ℝ := (3 : ℝ) ^ s * (D : ℝ) ^ (6 * (D - 1)) * 27 ^ D / 4 ^ (s - (3 * D + 1)) with hqdef
  set Z : ℝ := ∑' m : ℕ, 1 / ((m : ℝ) + 1) ^ 2 with hZ
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q < 1 := by
    rw [hqdef, div_lt_one (by positivity)]
    exact hq
  have hZ0 : 0 ≤ Z := tsum_nonneg fun m => by positivity
  have hlim : Tendsto (fun n : ℕ => Z * 3 ^ (s - (3 * D + 1) + 1) * q ^ n) atTop (𝓝 0) := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).const_mul (Z * 3 ^ (s - (3 * D + 1) + 1))
    simpa using this
  have he : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn
    exact mul_nonneg (by positivity) (sprangRn_le hD hj hn hs).1
  · filter_upwards [eventually_ge_atTop 1, eventually_dn_le_pow he] with n hn hdn
    have hr := sprangRn_le (j := j) hD hj hn hs
    calc (dn n : ℝ) ^ s * sprangRn D n s j ≤ ((3 : ℝ) ^ n) ^ s * (upperE D n s * Z) := by
          gcongr
          · exact hr.1
          · exact hr.2
      _ = Z * (((3 : ℝ) ^ n) ^ s * upperE D n s) := by ring
      _ = Z * 3 ^ (s - (3 * D + 1) + 1) * q ^ n := by rw [pow_mul_upperE]; ring

/-- `UpperRate D s` holds for every large `s`. -/
theorem eventually_upperRate (D : ℕ) : ∀ᶠ s in atTop, UpperRate D s := by
  set c : ℝ := (D : ℝ) ^ (6 * (D - 1)) * 27 ^ D * 4 ^ (3 * D + 1) with hc
  have hgrow := tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 4 / 3)
  filter_upwards [hgrow.eventually_gt_atTop c, eventually_ge_atTop (3 * D + 1)] with s hs hs0
  unfold UpperRate
  have h4 : (4 : ℝ) ^ s = 4 ^ (s - (3 * D + 1)) * 4 ^ (3 * D + 1) := by
    rw [← pow_add, Nat.sub_add_cancel hs0]
  have h3 : (0 : ℝ) < 3 ^ s := by positivity
  have hs' : c * 3 ^ s < 4 ^ s := by
    rw [div_pow] at hs
    rwa [lt_div_iff₀ h3] at hs
  rw [h4, hc] at hs'
  have h44 : (0 : ℝ) < 4 ^ (3 * D + 1) := by positivity
  refine lt_of_mul_lt_mul_right ?_ h44.le
  calc (3 : ℝ) ^ s * (D : ℝ) ^ (6 * (D - 1)) * 27 ^ D * 4 ^ (3 * D + 1)
      = (D : ℝ) ^ (6 * (D - 1)) * 27 ^ D * 4 ^ (3 * D + 1) * 3 ^ s := by ring
    _ < 4 ^ (s - (3 * D + 1)) * 4 ^ (3 * D + 1) := hs'

/-- **R6, the form R8 uses.** For every `D ≥ 1`, all large `s` have `d_n^s · r_n^{(D,j)} → 0` for every `j ≤ D`. -/
theorem eventually_tendsto_dn_pow_mul_sprangRn {D : ℕ} (hD : 1 ≤ D) :
    ∀ᶠ s in atTop, ∀ j ≤ D, Tendsto (fun n => (dn n : ℝ) ^ s * sprangRn D n s j) atTop (𝓝 0) := by
  filter_upwards [eventually_upperRate D, eventually_ge_atTop (3 * D + 1)] with s hq hs j hj
  exact tendsto_dn_pow_mul_sprangRn hD hj hs hq

end BallRivoalFC
