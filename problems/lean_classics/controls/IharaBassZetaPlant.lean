import LeanClassics.IharaBassZeta
-- Control for IharaBassZeta.lean: every example before "Positive controls" MUST fail
-- (lines pinned in controls/plant_ihara_bass_zeta.sh); the positive controls after it MUST NOT.
open Matrix Finset LeanClassics.IharaZeta LeanClassics.IharaBassZeta
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

-- 1. exponent |E| in place of |E| - |V|
example {q : ℕ} (hq : 1 ≤ q) (hreg : G.IsRegularOfDegree (q + 1)) {u : ℂ} (hu : ‖u‖ * ((q : ℝ) + 1) < 1) : iharaZeta G u = ((1 - u ^ 2) ^ (#G.edgeFinset) * det (1 - u • G.adjMatrix ℂ + ((q : ℂ) * u ^ 2) • (1 : Matrix V V ℂ)))⁻¹ := iharaZeta_eq_iharaBass G hq hreg hu
-- 2. (q + 1) u² in place of q u²
example {q : ℕ} (hq : 1 ≤ q) (hreg : G.IsRegularOfDegree (q + 1)) {u : ℂ} (hu : ‖u‖ * ((q : ℝ) + 1) < 1) : iharaZeta G u = ((1 - u ^ 2) ^ (#G.edgeFinset - Fintype.card V) * det (1 - u • G.adjMatrix ℂ + (((q : ℂ) + 1) * u ^ 2) • (1 : Matrix V V ℂ)))⁻¹ := iharaZeta_eq_iharaBass G hq hreg hu
-- 3. regularity dropped
example {q : ℕ} (hq : 1 ≤ q) {u : ℂ} (hu : ‖u‖ * ((q : ℝ) + 1) < 1) : iharaZeta G u = ((1 - u ^ 2) ^ (#G.edgeFinset - Fintype.card V) * det (1 - u • G.adjMatrix ℂ + ((q : ℂ) * u ^ 2) • (1 : Matrix V V ℂ)))⁻¹ := iharaZeta_eq_iharaBass G hq (by assumption) hu
-- 4. |V| <= |E| for a perfect matching (q = 0)
example (hreg : G.IsRegularOfDegree (0 + 1)) : Fintype.card V ≤ #G.edgeFinset := card_le_card_edgeFinset G (by norm_num) hreg

-- Positive controls: the true statements, retyped
example {q : ℕ} (hq : 1 ≤ q) (hreg : G.IsRegularOfDegree (q + 1)) {u : ℂ} (hu : ‖u‖ * ((q : ℝ) + 1) < 1) : iharaZeta G u = ((1 - u ^ 2) ^ (#G.edgeFinset - Fintype.card V) * det (1 - u • G.adjMatrix ℂ + ((q : ℂ) * u ^ 2) • (1 : Matrix V V ℂ)))⁻¹ := iharaZeta_eq_iharaBass G hq hreg hu
example {q : ℕ} (hq : 1 ≤ q) (hreg : G.IsRegularOfDegree (q + 1)) : Fintype.card V ≤ #G.edgeFinset := card_le_card_edgeFinset G hq hreg
