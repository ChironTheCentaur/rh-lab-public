import DbnConverse
-- Control for HeatFlowDanskin: the lines marked FAIL must each fail; nothing else may.
open DbnConverse DbnConverse.HeatFlow DbnConverse.HeatFlow.Danskin DbnConverse.HeatFlow.Comparison DbnConverse.HeatFlow.Certificate DbnConverse.HeatFlow.Lambda DeBruijnNewman Real Set Filter Topology

-- 1. Danskin step with the bound at r = L (strict inequality dropped)
example {ι : Type} [Finite ι] {f : ℝ → ℝ} {x L : ℝ} (q : ι → ℝ → ℝ) (d : ι → ℝ) (hq : ∀ j, HasDerivWithinAt (q j) (d j) (Ioi x) x) (hqx : ∀ j, q j x ≤ f x) (hd : ∀ j, d j ≤ L) (hdom : ∀ᶠ s in 𝓝[>] x, ∃ j, f s ≤ q j s) : ∃ᶠ z in 𝓝[>] x, slope f x z < L := frequently_slope_lt_of_branches q d hq hqx hd hdom L -- FAIL
-- 2. Danskin step without the anchor q j x ≤ f x
example {ι : Type} [Finite ι] {f : ℝ → ℝ} {x L : ℝ} (q : ι → ℝ → ℝ) (d : ι → ℝ) (hq : ∀ j, HasDerivWithinAt (q j) (d j) (Ioi x) x) (hd : ∀ j, d j ≤ L) (hdom : ∀ᶠ s in 𝓝[>] x, ∃ j, f s ≤ q j s) : ∀ r, L < r → ∃ᶠ z in 𝓝[>] x, slope f x z < r := frequently_slope_lt_of_branches q d hq (fun j => le_rfl) hd hdom -- FAIL
-- 3. Danskin step for an infinite family (Finite dropped)
example {ι : Type} {f : ℝ → ℝ} {x L : ℝ} (q : ι → ℝ → ℝ) (d : ι → ℝ) (hq : ∀ j, HasDerivWithinAt (q j) (d j) (Ioi x) x) (hqx : ∀ j, q j x ≤ f x) (hd : ∀ j, d j ≤ L) (hdom : ∀ᶠ s in 𝓝[>] x, ∃ j, f s ≤ q j s) : ∀ r, L < r → ∃ᶠ z in 𝓝[>] x, slope f x z < r := frequently_slope_lt_of_branches q d hq hqx hd hdom -- FAIL
-- 4. kRow with C_i and G_i swapped
example : kRow 0 = stepRate p (qRow 0) (lamRow 0) (muRow 0) (GRow 0) (CRow 0) := kRow_eq (by norm_num) -- FAIL
-- 5. a kernel certificate at row 24 (there is none)
example : ∀ D r : ℝ, 0 ≤ D → 0 ≤ r → r ≤ qRow 24 → 0 ≤ kernelPoly (p ^ 2) (qRow 24) (lamRow 24) (muRow 24) D r := kernelPoly_row (by norm_num) -- FAIL
-- 6. RowDini for row 24 from the branch hypothesis
example (hb : TopBranchKernel 24) : RowDini topHeight 24 := rowDini_of_topBranchKernel (by norm_num) hb -- FAIL
-- 7. the bound claimed at 13962/100000
example (hq : OAIQuasiRH) (hbr : ∀ i < 24, TopBranchKernel i) : deBruijnNewmanConstant ≤ ((13962 / 100000 : ℝ) : EReal) := deBruijnNewmanConstant_le_heatFlow_of_branches_oai hq hbr -- FAIL
-- 8. the bound from only the first 23 rows
example (hq : OAIQuasiRH) (hbr : ∀ i < 23, TopBranchKernel i) : deBruijnNewmanConstant ≤ ((13963 / 100000 : ℝ) : EReal) := deBruijnNewmanConstant_le_heatFlow_of_branches_oai hq hbr -- FAIL
-- passing controls
example (hq : OAIQuasiRH) (hbr : ∀ i < 24, TopBranchKernel i) : deBruijnNewmanConstant ≤ ((13963 / 100000 : ℝ) : EReal) := deBruijnNewmanConstant_le_heatFlow_of_branches_oai hq hbr
example (hb : ∀ i < 24, TopBranchKernel i) : TopHeightDynamics := topHeightDynamics_of_topBranchKernel hb
