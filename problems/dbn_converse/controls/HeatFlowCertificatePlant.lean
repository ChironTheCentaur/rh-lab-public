import DbnConverse
-- Control for HeatFlowBernstein / HeatFlowCertificate: the lines marked FAIL must each fail; nothing else may.
open DbnConverse.HeatFlow DbnConverse.HeatFlow.Certificate Real Set

-- 1. row 21 certificate claimed on twice its range in r
example : ∀ D r : ℝ, 0 ≤ D → 0 ≤ r → r ≤ 2 * q21 → 0 ≤ kernelPoly (p ^ 2) q21 lam21 mu21 D r := kernelPoly_nonneg_21 -- FAIL
-- 2. row 0 step rate with C_0 halved
example : 0 < stepRate p q0 lam0 mu0 (C0 / 2) G0 := stepRate_pos_0 -- FAIL
-- 3. last gate landing at 1/26 instead of q_24 = 1/25
example : 2 + stepRate p q23 lam23 mu23 C23 G23 * q23 ≤ exp (stepRate p q23 lam23 mu23 C23 G23 * (463 / 100000 : ℝ)) * (2 + stepRate p q23 lam23 mu23 C23 G23 * (1 / 26 : ℝ)) := gate_23 -- FAIL
-- 4. final bound 13962/100000 in place of 13963/100000
example : q0 = (9 / 16 : ℝ) ∧ 23 * (1 / 200 : ℝ) + (463 / 100000 : ℝ) + (1 / 25 : ℝ) / 2 = (13962 / 100000 : ℝ) := table_final -- FAIL
-- 5. the piece cover with 7 pieces instead of 8
example {B A₂ lam mu : ℝ} (hB : 0 < B) (hA : 0 < A₂) (h : ∀ l : ℕ, l < 7 → ∀ u v : ℝ, u ∈ Icc (0 : ℝ) 1 → v ∈ Icc (0 : ℝ) 1 → 0 ≤ kernelPolyH B A₂ lam mu (B * (((l : ℝ) + u) / 8)) (1 - ((l : ℝ) + u) / 8) (A₂ * v)) : ∀ D r : ℝ, 0 ≤ D → 0 ≤ r → r ≤ A₂ → 0 ≤ kernelPoly B A₂ lam mu D r := kernelPoly_nonneg_of_pieces hB hA h -- FAIL
-- 6. Bernstein positivity from coefficients ≥ −1
example {β : Fin 5 → Fin 5 → ℝ} (hβ : ∀ a b, -1 ≤ β a b) {u v : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (hv : v ∈ Icc (0 : ℝ) 1) : 0 ≤ bsum β u v := bsum_nonneg hβ hu hv -- FAIL
-- 7. the exp lower bound at a negative argument
example : E20 (-1) ≤ exp (-1) := exp_lower_E20 (by norm_num) -- FAIL
-- 8. homogeneity of degree 3 in place of 4
example (B A₂ lam mu c D E r : ℝ) : kernelPolyH B A₂ lam mu (c * D) (c * E) r = c ^ 3 * kernelPolyH B A₂ lam mu D E r := kernelPolyH_smul B A₂ lam mu c D E r -- FAIL

-- Positive controls: the true statements, retyped
example : ∀ D r : ℝ, 0 ≤ D → 0 ≤ r → r ≤ q21 → 0 ≤ kernelPoly (p ^ 2) q21 lam21 mu21 D r := kernelPoly_nonneg_21
example : 2 + stepRate p q23 lam23 mu23 C23 G23 * q23 ≤ exp (stepRate p q23 lam23 mu23 C23 G23 * (463 / 100000 : ℝ)) * (2 + stepRate p q23 lam23 mu23 C23 G23 * (1 / 25 : ℝ)) := gate_23
example : q0 = (9 / 16 : ℝ) ∧ 23 * (1 / 200 : ℝ) + (463 / 100000 : ℝ) + (1 / 25 : ℝ) / 2 = (13963 / 100000 : ℝ) := table_final
