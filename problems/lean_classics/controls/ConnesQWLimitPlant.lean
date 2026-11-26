import LeanClassics.ConnesQWLimit
-- Control for LeanClassics.ConnesQWLimit: every example in part A MUST fail, with its (only) error on the line marked
-- `expect-error`; controls/plant_connes_qw_limit.sh compares the SET of error lines with the set of marked lines.
-- Every example in part B (the true statements, retyped) MUST be accepted.
open Complex Matrix Filter Topology Zeta23 Zeta23.EF LeanClassics.Weil LeanClassics.ConnesQW
open scoped ComplexConjugate ComplexOrder

-- A. Near misses (each is false, or not what is proved).
-- A1. PSD without RH.
example {L : ℝ} (hL : 0 < L) (N : ℕ) : (QW L N).PosSemidef :=
  QW_posSemidef_of_RH' (by assumption) hL N -- expect-error
-- A2. The window length only nonnegative.
example (hRH : RiemannHypothesis) {L : ℝ} (hL : 0 ≤ L) (N : ℕ) : (QW L N).PosSemidef :=
  QW_posSemidef_of_RH' hRH hL N -- expect-error
-- A3. Positive DEFINITE.
example (hRH : RiemannHypothesis) {L : ℝ} (hL : 0 < L) (N : ℕ) : (QW L N).PosDef :=
  QW_posSemidef_of_RH' hRH hL N -- expect-error
-- A4. The mollifier transform bounded by 1/2 (false at r = 0, where it is 1).
example (j : ℕ) (r : ℝ) : ‖paperFT (moll j) r‖ ≤ 1 / 2 := norm_paperFT_moll_le j r -- expect-error
-- A5. The mollifier transform tends to 0.
example (z : ℂ) : Tendsto (fun j => paperFT (moll j) z) atTop (𝓝 0) := tendsto_paperFT_moll z -- expect-error
-- A6. The mollified basis supported in the original window (false: it spreads by 1/(j+1)).
example (L : ℝ) (j : ℕ) (n : ℤ) {y : ℝ} (hy : L / 2 < |y|) : trigJ L j n y = 0 :=
  trigJ_eq_zero L j n hy -- expect-error
-- A7. Entrywise convergence with the indices of the limit swapped.
example (L : ℝ) (hL : 0 < L) (m n : ℤ) : Tendsto (fun j => weilForm (trigJ L j m) (trigJ L j n)) atTop
    (𝓝 (weilForm (trigBasis L n) (trigBasis L m))) := tendsto_weilForm_trigJ L hL m n -- expect-error

-- B. Positive controls: the true statements, retyped, are accepted.
example (hRH : RiemannHypothesis) {L : ℝ} (hL : 0 < L) (N : ℕ) : (QW L N).PosSemidef :=
  QW_posSemidef_of_RH' hRH hL N
example (j : ℕ) (r : ℝ) : ‖paperFT (moll j) r‖ ≤ 1 := norm_paperFT_moll_le j r
example (z : ℂ) : Tendsto (fun j => paperFT (moll j) z) atTop (𝓝 1) := tendsto_paperFT_moll z
example (L : ℝ) (j : ℕ) (n : ℤ) {y : ℝ} (hy : L / 2 + 1 < |y|) : trigJ L j n y = 0 := trigJ_eq_zero L j n hy
example (L : ℝ) (hL : 0 < L) (m n : ℤ) : Tendsto (fun j => weilForm (trigJ L j m) (trigJ L j n)) atTop
    (𝓝 (weilForm (trigBasis L m) (trigBasis L n))) := tendsto_weilForm_trigJ L hL m n
example (hRH : RiemannHypothesis) (L : ℝ) (N j : ℕ) : (QWJ L N j).PosSemidef := QWJ_posSemidef hRH L N j
