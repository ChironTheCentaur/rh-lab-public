import LeanClassics.PartialLiSums
-- Control for PartialLiSums (zero sums from a zero count): every line marked FAIL must fail (pinned in
-- controls/plant_partial_li_sums.sh); the positive controls after them must not.
open Real Set LeanClassics.PartialLi

-- 1. the γ⁻⁴ tail bound with 2π ≤ T weakened to 1 ≤ T
example {ι : Type*} (m h : ι → ℝ) (hfin : ∀ t : ℝ, {i | h i ≤ t}.Finite) (hm : ∀ i, 0 ≤ m i) {T : ℝ} (hT : 1 ≤ T) (hN : ∀ t, T ≤ t → Nf m h hfin t - Nf m h hfin T ≤ 2 * (Mf t - Mf T + Ef t + Ef T)) : ∑' i, (if T < h i then m i * (h i ^ 4)⁻¹ else 0) ≤ S4two T := (tsum_inv_pow_four_le m h hfin hm (by linarith) hN).2 -- FAIL
-- 2. the γ⁻⁴ bound halved
example {ι : Type*} (m h : ι → ℝ) (hfin : ∀ t : ℝ, {i | h i ≤ t}.Finite) (hm : ∀ i, 0 ≤ m i) {T : ℝ} (hT : 2 * π ≤ T) (hN : ∀ t, T ≤ t → Nf m h hfin t - Nf m h hfin T ≤ 2 * (Mf t - Mf T + Ef t + Ef T)) : ∑' i, (if T < h i then m i * (h i ^ 4)⁻¹ else 0) ≤ S4two T / 2 := by linarith [(tsum_inv_pow_four_le m h hfin hm hT hN).2] -- FAIL
-- 3. the finite γ⁻² lower bound with the R-tail dropped
example {ι : Type*} (s : Finset ι) (m h : ι → ℝ) {Y R : ℝ} (hY : 0 < Y) (hYR : Y ≤ R) (hs : ∀ i ∈ s, Y < h i ∧ h i ≤ R) (hC : ∀ t ∈ Icc Y R, 2 * (Mf t - Mf Y - Ef t - Ef Y) ≤ cnt s m h t) : S2two Y ≤ ∑ i ∈ s, m i * (h i ^ 2)⁻¹ := by linarith [sum_inv_sq_ge s m h hY hYR hs hC] -- FAIL
-- 4. the γ⁻² lower bound from the UPPER count bound
example {ι : Type*} (m h : ι → ℝ) (hfin : ∀ t : ℝ, {i | h i ≤ t}.Finite) (hm : ∀ i, 0 ≤ m i) {Y : ℝ} (hY : 0 < Y) (hN : ∀ t, Y ≤ t → Nf m h hfin t - Nf m h hfin Y ≤ 2 * (Mf t - Mf Y + Ef t + Ef Y)) (hsum : Summable (fun i => if Y < h i then m i * (h i ^ 2)⁻¹ else 0)) : S2two Y ≤ ∑' i, (if Y < h i then m i * (h i ^ 2)⁻¹ else 0) := tsum_inv_sq_ge m h hfin hm hY hN hsum -- FAIL
-- 5. summation by parts without G′ ≤ 0
example {ι : Type*} (s : Finset ι) (m h : ι → ℝ) {G g U P : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hs : ∀ i ∈ s, a < h i ∧ h i ≤ b) (hG : ∀ t ∈ Icc a b, HasDerivAt G (g t) t) (hg : ContinuousOn g (Icc a b)) (hGb : 0 ≤ G b) (hU : ContinuousOn U (Icc a b)) (hP : ∀ t ∈ Icc a b, HasDerivAt P (g t * U t) t) (hC : ∀ t ∈ Icc a b, cnt s m h t ≤ U t) : ∑ i ∈ s, m i * G (h i) ≤ G b * U b - (P b - P a) := abel_le s m h hab hs hG hg (fun t ht => by linarith) hGb hU hP hC -- FAIL

-- Positive controls: the true statements, retyped
example {ι : Type*} (m h : ι → ℝ) (hfin : ∀ t : ℝ, {i | h i ≤ t}.Finite) (hm : ∀ i, 0 ≤ m i) {T : ℝ} (hT : 2 * π ≤ T) (hN : ∀ t, T ≤ t → Nf m h hfin t - Nf m h hfin T ≤ 2 * (Mf t - Mf T + Ef t + Ef T)) : ∑' i, (if T < h i then m i * (h i ^ 4)⁻¹ else 0) ≤ S4two T := (tsum_inv_pow_four_le m h hfin hm hT hN).2
example {ι : Type*} (m h : ι → ℝ) (hfin : ∀ t : ℝ, {i | h i ≤ t}.Finite) (hm : ∀ i, 0 ≤ m i) {Y : ℝ} (hY : 0 < Y) (hN : ∀ t, Y ≤ t → 2 * (Mf t - Mf Y - Ef t - Ef Y) ≤ Nf m h hfin t - Nf m h hfin Y) (hsum : Summable (fun i => if Y < h i then m i * (h i ^ 2)⁻¹ else 0)) : S2two Y ≤ ∑' i, (if Y < h i then m i * (h i ^ 2)⁻¹ else 0) := tsum_inv_sq_ge m h hfin hm hY hN hsum
example {ι : Type*} (s : Finset ι) (m h : ι → ℝ) {Y R : ℝ} (hY : 0 < Y) (hYR : Y ≤ R) (hs : ∀ i ∈ s, Y < h i ∧ h i ≤ R) (hC : ∀ t ∈ Icc Y R, 2 * (Mf t - Mf Y - Ef t - Ef Y) ≤ cnt s m h t) : S2two Y + tail R ≤ ∑ i ∈ s, m i * (h i ^ 2)⁻¹ := sum_inv_sq_ge s m h hY hYR hs hC
example : S4two 100 = ((log 100 - log (2 * π)) / 3 + 1 / 9) / (π * 100 ^ 3) + (8 / 5 * log 100 + 221 / 5) / 100 ^ 4 := rfl
example : S2two 100 = (log 100 - log (2 * π) + 1) / (π * 100) - (8 / 5 * log 100 + 222 / 5) / 100 ^ 2 := rfl
