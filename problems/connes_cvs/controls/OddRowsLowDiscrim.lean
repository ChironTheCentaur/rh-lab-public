import ConnesCvS.OddRowsLow

/-! DISCRIMINATION CONTROL for the rational check `OddRowsLow.rowsLow_spec` (run by controls/oddrowslow_plant.sh; MUST
compile with 0 errors). The planted check variants in OddRowsLowPlant.lean go red with a `decide` diagnostic; this file
shows the kernel EVALUATES those variants to `false` (their negations are proved by `decide +kernel`), and evaluates a
nearby true variant (threshold 1/51) to `true`, so the red is falsity, not a reduction failure. -/

namespace OddRowsLowDiscrim
open ConnesCvS.OddRowsLow

-- threshold 1/20: false at row 1 (margin 0.026 < 0.03)
theorem neg_thr20 : ¬ ∀ j ∈ Finset.Icc (1 : ℤ) 20,
    (106 / 420 / 21 : ℚ) ≤ cx j - rq ∧
    (∑ k ∈ (Finset.Icc (1 : ℤ) 20).erase j, Uq j k) + 2 / 9 * (cx j + rq) * TQ j ≤
      (cy j - cx j - 2 * rq - 1 / 20) * wQ j := by
  decide +kernel

-- side condition at 106/420/10: false at row 20
theorem neg_cx10 : ¬ ∀ j ∈ Finset.Icc (1 : ℤ) 20,
    (106 / 420 / 10 : ℚ) ≤ cx j - rq ∧
    (∑ k ∈ (Finset.Icc (1 : ℤ) 20).erase j, Uq j k) + 2 / 9 * (cx j + rq) * TQ j ≤
      (cy j - cx j - 2 * rq - 1 / 50) * wQ j := by
  decide +kernel

-- row 1 alone with threshold 1/20 is false (pins the failing row)
theorem neg_row1_thr20 : ¬ ((∑ k ∈ (Finset.Icc (1 : ℤ) 20).erase 1, Uq 1 k) + 2 / 9 * (cx 1 + rq) * TQ 1 ≤
      (cy 1 - cx 1 - 2 * rq - 1 / 20) * wQ 1) := by
  decide +kernel

-- threshold 1/51: true
theorem pos_thr51 : ∀ j ∈ Finset.Icc (1 : ℤ) 20,
    (106 / 420 / 21 : ℚ) ≤ cx j - rq ∧
    (∑ k ∈ (Finset.Icc (1 : ℤ) 20).erase j, Uq j k) + 2 / 9 * (cx j + rq) * TQ j ≤
      (cy j - cx j - 2 * rq - 1 / 51) * wQ j := by
  decide +kernel

end OddRowsLowDiscrim
