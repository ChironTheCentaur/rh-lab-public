import BallRivoalFC.UpperBound

/-!
# Rung R7a: the unimodal sandwich `|r_n^{(D,j)} − r_n^{(D,D)}| ≤ max R` (first third of Sprang Lemma 2.1's ratio)

Sprang, arXiv:1802.09410v1, §2 Lemma 2.1 proves `r_n^{(D,j)} / r_n^{(D,j̃)} → 1` by de Bruijn's saddle-point analysis of
series (§3.4 of *Asymptotic Methods in Analysis*). We replace it by a sandwich. Mathlib only; no hypotheses beyond
those stated (in particular, unimodality of `R_n^{(D)}` on `[n, ∞)` is an explicit hypothesis here, to be proved in R7b).

* `sum_shift_le_add`, `tsum_shift_le_add`: for `g` monotone on `(−∞, p]`, antitone on `[p, ∞)`, `g ≤ M` and
  `α ≤ β ≤ α + 1`, `∑_{k ≤ N} g(k+α) ≤ ∑_{k < N} g(k+β) + M`, hence `∑' g(k+α) ≤ ∑' g(k+β) + M`.
* `abs_tsum_shift_sub_le`: with `g ≥ 0` as well, `|∑' g(k+α) − ∑' g(k+β)| ≤ M`.
* `sprangR_le_peak`, `abs_sprangRn_sub_le` (**R7a goal**): if `R = R_n^{(D)}` is monotone on `[n, p]` and antitone
  on `[p, ∞)` (`n ≤ p`), then for every `j ≤ D`, `|r_n^{(D,j)} − r_n^{(D,D)}| ≤ R(p)`.
* `sprangRn_pos`: `0 < r_n^{(D,D)}` for `n ≥ 1` (the term `R(n+1) > 0`; R8 needs it for `ρ_n`).
* `tendsto_sprangRn_ratio_of_peak`: if eventually `R` is unimodal with peak `p_n` and `R(p_n) / r_n^{(D,D)} → 0`,
  then `r_n^{(D,j)} / r_n^{(D,D)} → 1`. The peak width is to be supplied by R7c.
* Sprang's range is `1 ≤ j ≤ D`; the statements allow `j ≤ D`, and `j = 0` duplicates `j = D` (the extra term is
  `R(1) = 0`). The comparison index is fixed to `j̃ = D`, which is what R8 uses.
-/

namespace BallRivoalFC

open Finset Filter Topology

/-! ## The abstract sandwich -/

/-- Partial sums: `∑_{k ≤ N} g(k+α) ≤ ∑_{k < N} g(k+β) + M`, and while `N + β ≤ p` even `≤ ∑_{k ≤ N} g(k+β)`. -/
theorem sum_shift_le_add {g : ℝ → ℝ} {p M α β : ℝ} (hM : ∀ t, g t ≤ M)
    (hinc : MonotoneOn g (Set.Iic p)) (hdec : AntitoneOn g (Set.Ici p)) (hab : α ≤ β) (hba : β ≤ α + 1)
    (N : ℕ) :
    (∑ k ∈ range (N + 1), g (k + α) ≤ ∑ k ∈ range N, g (k + β) + M) ∧
      ((N : ℝ) + β ≤ p → ∑ k ∈ range (N + 1), g (k + α) ≤ ∑ k ∈ range (N + 1), g (k + β)) := by
  induction N with
  | zero =>
    simp only [zero_add, range_one, sum_singleton, Nat.cast_zero, range_zero, sum_empty]
    refine ⟨hM _, fun hp => ?_⟩
    exact hinc (Set.mem_Iic.2 (by linarith)) (Set.mem_Iic.2 (by linarith)) (by linarith)
  | succ N ih =>
    obtain ⟨ih1, ih2⟩ := ih
    have hc : ((N + 1 : ℕ) : ℝ) = (N : ℝ) + 1 := by push_cast; ring
    by_cases hN1 : ((N + 1 : ℕ) : ℝ) + β ≤ p
    · have hN : (N : ℝ) + β ≤ p := by rw [hc] at hN1; linarith
      have hstep : g (((N + 1 : ℕ) : ℝ) + α) ≤ g (((N + 1 : ℕ) : ℝ) + β) :=
        hinc (Set.mem_Iic.2 (by linarith)) (Set.mem_Iic.2 hN1) (by linarith)
      have h2 : ∑ k ∈ range (N + 1 + 1), g (k + α) ≤ ∑ k ∈ range (N + 1 + 1), g (k + β) := by
        rw [sum_range_succ, sum_range_succ (fun k : ℕ => g (k + β))]
        linarith [ih2 hN]
      refine ⟨?_, fun _ => h2⟩
      rw [sum_range_succ (fun k : ℕ => g (k + β))] at h2
      linarith [hM (((N + 1 : ℕ) : ℝ) + β)]
    · refine ⟨?_, fun h => absurd h hN1⟩
      rw [sum_range_succ, sum_range_succ (fun k : ℕ => g (k + β))]
      by_cases hN : (N : ℝ) + β ≤ p
      · have h3 := ih2 hN
        rw [sum_range_succ (fun k : ℕ => g (k + β))] at h3
        linarith [hM (((N + 1 : ℕ) : ℝ) + α)]
      · have hstep : g (((N + 1 : ℕ) : ℝ) + α) ≤ g ((N : ℝ) + β) :=
          hdec (Set.mem_Ici.2 (by linarith)) (Set.mem_Ici.2 (by rw [hc]; linarith)) (by rw [hc]; linarith)
        linarith

/-- Series: `∑' g(k+α) ≤ ∑' g(k+β) + M`. -/
theorem tsum_shift_le_add {g : ℝ → ℝ} {p M α β : ℝ} (hM : ∀ t, g t ≤ M)
    (hinc : MonotoneOn g (Set.Iic p)) (hdec : AntitoneOn g (Set.Ici p)) (hab : α ≤ β) (hba : β ≤ α + 1)
    (hu : Summable fun k : ℕ => g (k + α)) (hv : Summable fun k : ℕ => g (k + β)) :
    ∑' k : ℕ, g (k + α) ≤ ∑' k : ℕ, g (k + β) + M := by
  have h1 : Tendsto (fun N : ℕ => ∑ k ∈ range (N + 1), g (k + α)) atTop (𝓝 (∑' k : ℕ, g (k + α))) :=
    hu.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  have h2 : Tendsto (fun N : ℕ => ∑ k ∈ range N, g (k + β) + M) atTop (𝓝 (∑' k : ℕ, g (k + β) + M)) :=
    hv.hasSum.tendsto_sum_nat.add_const M
  exact le_of_tendsto_of_tendsto' h1 h2 fun N => (sum_shift_le_add hM hinc hdec hab hba N).1

/-- Two-sided sandwich for `g ≥ 0`: `|∑' g(k+α) − ∑' g(k+β)| ≤ M` when `α ≤ β ≤ α + 1`. -/
theorem abs_tsum_shift_sub_le {g : ℝ → ℝ} {p M α β : ℝ} (h0 : ∀ t, 0 ≤ g t) (hM : ∀ t, g t ≤ M)
    (hinc : MonotoneOn g (Set.Iic p)) (hdec : AntitoneOn g (Set.Ici p)) (hab : α ≤ β) (hba : β ≤ α + 1)
    (hu : Summable fun k : ℕ => g (k + α)) (hv : Summable fun k : ℕ => g (k + β)) :
    |∑' k : ℕ, g (k + α) - ∑' k : ℕ, g (k + β)| ≤ M := by
  have hA := tsum_shift_le_add hM hinc hdec hab hba hu hv
  have hu1 : Summable fun k : ℕ => g (k + (α + 1)) := by
    have := (summable_nat_add_iff 1).mpr hu
    refine this.congr fun k => ?_
    simp only [Nat.cast_add, Nat.cast_one]; ring_nf
  have hB := tsum_shift_le_add hM hinc hdec hba (by linarith) hv hu1
  have hC : ∑' k : ℕ, g (k + (α + 1)) ≤ ∑' k : ℕ, g (k + α) := by
    rw [hu.tsum_eq_zero_add]
    have : ∑' k : ℕ, g (k + (α + 1)) = ∑' k : ℕ, g (((k + 1 : ℕ) : ℝ) + α) :=
      tsum_congr fun k => by push_cast; ring_nf
    rw [this]
    linarith [h0 (((0 : ℕ) : ℝ) + α)]
  rw [abs_le]; constructor <;> linarith

/-! ## Application to `r_n^{(D,j)}` -/

/-- `R_n^{(D)}` on `[n, ∞)`, extended by `0` below `n`. -/
noncomputable def sprangRcut (D n s : ℕ) (t : ℝ) : ℝ := if (n : ℝ) ≤ t then sprangR D n s t else 0

/-- Under unimodality, `R(p)` is the maximum of `R` on `[n, ∞)`. -/
theorem sprangR_le_peak {D n s : ℕ} {p : ℝ}
    (hinc : MonotoneOn (sprangR D n s) (Set.Icc (n : ℝ) p)) (hdec : AntitoneOn (sprangR D n s) (Set.Ici p))
    (hnp : (n : ℝ) ≤ p) {t : ℝ} (ht : (n : ℝ) ≤ t) : sprangR D n s t ≤ sprangR D n s p := by
  rcases le_total t p with h | h
  · exact hinc ⟨ht, h⟩ ⟨hnp, le_rfl⟩ h
  · exact hdec (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 h) h

lemma sprangRcut_props {D n s : ℕ} (hn : 1 ≤ n) {p : ℝ}
    (hinc : MonotoneOn (sprangR D n s) (Set.Icc (n : ℝ) p)) (hdec : AntitoneOn (sprangR D n s) (Set.Ici p))
    (hnp : (n : ℝ) ≤ p) :
    (∀ t, 0 ≤ sprangRcut D n s t) ∧ (∀ t, sprangRcut D n s t ≤ sprangR D n s p) ∧
      MonotoneOn (sprangRcut D n s) (Set.Iic p) ∧ AntitoneOn (sprangRcut D n s) (Set.Ici p) := by
  have hp0 : 0 ≤ sprangR D n s p := sprangR_nonneg hn hnp
  have h0 : ∀ t, 0 ≤ sprangRcut D n s t := fun t => by
    unfold sprangRcut; split_ifs with h
    · exact sprangR_nonneg hn h
    · exact le_rfl
  refine ⟨h0, fun t => ?_, fun a ha b hb hab => ?_, fun a ha b hb hab => ?_⟩
  · unfold sprangRcut; split_ifs with h
    · exact sprangR_le_peak hinc hdec hnp h
    · exact hp0
  · by_cases hna : (n : ℝ) ≤ a
    · have hnb : (n : ℝ) ≤ b := hna.trans hab
      simp only [sprangRcut, hna, hnb]
      exact hinc ⟨hna, ha⟩ ⟨hnb, hb⟩ hab
    · simp only [sprangRcut, hna]
      exact h0 b
  · have hna : (n : ℝ) ≤ a := hnp.trans ha
    have hnb : (n : ℝ) ≤ b := hna.trans hab
    simp only [sprangRcut, hna, hnb]
    exact hdec ha hb hab

/-- The series terms agree with the cut-off function (the terms below `n` vanish, R6). -/
lemma sprangR_lattice_eq_cut {D n s j : ℕ} (hD : 1 ≤ D) (hj : j ≤ D) (m : ℕ) :
    sprangR D n s ((m : ℝ) + 1 + j / D) = sprangRcut D n s ((m : ℝ) + (1 + j / D)) := by
  unfold sprangRcut
  split_ifs with h
  · ring_nf
  · have hjD : (0 : ℝ) ≤ (j : ℝ) / D := by positivity
    have hm : m + 2 ≤ n := by
      have : (m : ℝ) + 1 < n := by linarith
      have : m + 1 < n := by exact_mod_cast this
      omega
    exact sprangR_eq_zero_lattice hD hj hm

lemma sprangRn_eq_cut {D n s j : ℕ} (hD : 1 ≤ D) (hj : j ≤ D) :
    sprangRn D n s j = ∑' m : ℕ, sprangRcut D n s ((m : ℝ) + (1 + j / D)) :=
  tsum_congr fun m => sprangR_lattice_eq_cut hD hj m

lemma summable_sprangR_lattice {D n s j : ℕ} (hD : 1 ≤ D) (hj : j ≤ D) (hn : 1 ≤ n) (hs : 3 * D + 1 ≤ s) :
    Summable fun m : ℕ => sprangR D n s ((m : ℝ) + 1 + j / D) := by
  have hb := sprangR_term_bound hD hj hn hs
  exact Summable.of_nonneg_of_le (fun m => (hb m).1) (fun m => (hb m).2) (summable_inv_succ_sq.mul_left _)

/-- **R7a.** If `R_n^{(D)}` increases on `[n, p]` and decreases on `[p, ∞)`, then every `r_n^{(D,j)}` (`j ≤ D`) is
within `R(p) = max R` of `r_n^{(D,D)}`. -/
theorem abs_sprangRn_sub_le {D n s j : ℕ} (hD : 1 ≤ D) (hj : j ≤ D) (hn : 1 ≤ n) (hs : 3 * D + 1 ≤ s) {p : ℝ}
    (hnp : (n : ℝ) ≤ p) (hinc : MonotoneOn (sprangR D n s) (Set.Icc (n : ℝ) p))
    (hdec : AntitoneOn (sprangR D n s) (Set.Ici p)) :
    |sprangRn D n s j - sprangRn D n s D| ≤ sprangR D n s p := by
  obtain ⟨h0, hM, hi, hd⟩ := sprangRcut_props hn hinc hdec hnp
  have hDpos : (0 : ℝ) < D := by exact_mod_cast hD
  have hjD0 : (0 : ℝ) ≤ (j : ℝ) / D := by positivity
  have hjD1 : (j : ℝ) / D ≤ 1 := by
    rw [div_le_one hDpos]; exact_mod_cast hj
  have hDD : (D : ℝ) / D = 1 := div_self hDpos.ne'
  rw [sprangRn_eq_cut hD hj, sprangRn_eq_cut hD le_rfl]
  have hu : Summable fun m : ℕ => sprangRcut D n s ((m : ℝ) + (1 + j / D)) :=
    (summable_sprangR_lattice hD hj hn hs).congr fun m => sprangR_lattice_eq_cut hD hj m
  have hv : Summable fun m : ℕ => sprangRcut D n s ((m : ℝ) + (1 + D / D)) :=
    (summable_sprangR_lattice hD le_rfl hn hs).congr fun m => sprangR_lattice_eq_cut hD le_rfl m
  exact abs_tsum_shift_sub_le h0 hM hi hd (by linarith) (by linarith) hu hv

/-- `0 < r_n^{(D,D)}` for `n ≥ 1`: the term `m = n − 1` is `R(n+1) > 0` and all terms are `≥ 0`. -/
theorem sprangRn_pos {D n s : ℕ} (hD : 1 ≤ D) (hn : 1 ≤ n) (hs : 3 * D + 1 ≤ s) : 0 < sprangRn D n s D := by
  have hb := sprangR_term_bound hD le_rfl hn hs
  have hDpos : (0 : ℝ) < D := by exact_mod_cast hD
  have ht : ((n - 1 : ℕ) : ℝ) + 1 + D / D = (n : ℝ) + 1 := by
    rw [div_self hDpos.ne', Nat.cast_sub hn]; push_cast; ring
  have hpos : 0 < sprangR D n s (((n - 1 : ℕ) : ℝ) + 1 + D / D) := by
    rw [ht]
    unfold sprangR
    refine div_pos (mul_pos (by positivity) (prod_pos fun i _ => ?_)) (prod_pos fun j _ => by positivity)
    have : (0 : ℝ) ≤ (i : ℝ) / D := by positivity
    linarith
  exact (summable_sprangR_lattice hD le_rfl hn hs).tsum_pos (fun m => (hb m).1) (n - 1) hpos

/-- **R7a, limit form.** If eventually `R_n^{(D)}` is unimodal on `[n, ∞)` with peak `p n`, and the peak value is
`o(r_n^{(D,D)})`, then `r_n^{(D,j)} / r_n^{(D,D)} → 1` for every `j ≤ D`. -/
theorem tendsto_sprangRn_ratio_of_peak {D s j : ℕ} (hD : 1 ≤ D) (hj : j ≤ D) (hs : 3 * D + 1 ≤ s) (p : ℕ → ℝ)
    (huni : ∀ᶠ n : ℕ in atTop, (n : ℝ) ≤ p n ∧ MonotoneOn (sprangR D n s) (Set.Icc (n : ℝ) (p n)) ∧
      AntitoneOn (sprangR D n s) (Set.Ici (p n)))
    (hsmall : Tendsto (fun n => sprangR D n s (p n) / sprangRn D n s D) atTop (𝓝 0)) :
    Tendsto (fun n => sprangRn D n s j / sprangRn D n s D) atTop (𝓝 1) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun n => norm_nonneg _) ?_ hsmall
  filter_upwards [huni, eventually_ge_atTop 1] with n ⟨hnp, hinc, hdec⟩ hn
  have hpos := sprangRn_pos hD hn hs
  have hle := abs_sprangRn_sub_le hD hj hn hs hnp hinc hdec
  rw [Real.norm_eq_abs, show sprangRn D n s j / sprangRn D n s D - 1 =
      (sprangRn D n s j - sprangRn D n s D) / sprangRn D n s D by field_simp,
    abs_div, abs_of_pos hpos]
  exact div_le_div_of_nonneg_right hle hpos.le

end BallRivoalFC
