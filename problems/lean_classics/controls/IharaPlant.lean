import LeanClassics.IharaZeta
-- Control for IharaQuadratic, IharaBass, IharaRamanujan, IharaZeta: every example before "Positive controls" MUST
-- fail (lines are pinned in controls/plant_ihara.sh); the positive controls after it MUST NOT.
open Matrix Finset LeanClassics LeanClassics.IharaBass LeanClassics.IharaRamanujan LeanClassics.IharaZeta

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

-- 1. quadratic step with the Ramanujan bound √q in place of 2√q
example {lam q : ℝ} (hq : 1 ≤ q) (hlam : |lam| ≤ q + 1) :
    (∀ u : ℂ, 1 - lam * u + q * u ^ 2 = 0 → 1 / q < ‖u‖ → ‖u‖ < 1 → ‖u‖ = 1 / Real.sqrt q) ↔
      (|lam| ≠ q + 1 → |lam| ≤ Real.sqrt q) := IharaQuadratic.ihara_quad_iff hq hlam
-- 2. quadratic step without the bound |λ| ≤ q + 1
example {lam q : ℝ} (hq : 1 ≤ q) :
    (∀ u : ℂ, 1 - lam * u + q * u ^ 2 = 0 → 1 / q < ‖u‖ → ‖u‖ < 1 → ‖u‖ = 1 / Real.sqrt q) ↔
      (|lam| ≠ q + 1 → |lam| ≤ 2 * Real.sqrt q) := IharaQuadratic.ihara_quad_iff hq
-- 3. Ihara's theorem for degree q instead of q + 1
example {q : ℕ} (hq : 1 ≤ q) (hreg : G.IsRegularOfDegree q) : IharaRH G q ↔ IsRamanujan G q :=
  ihara_rh_iff_ramanujan G hq hreg
-- 4. Ihara's theorem without q ≥ 1
example {q : ℕ} (hreg : G.IsRegularOfDegree (q + 1)) : IharaRH G q ↔ IsRamanujan G q :=
  ihara_rh_iff_ramanujan G hreg
-- 5. Bass with exponent |E| instead of |E| − |V|
example (hVE : Fintype.card V ≤ #G.edgeFinset) (u : ℂ) : det (1 - u • hashimoto G) =
    (1 - u ^ 2) ^ #G.edgeFinset * det (1 - u • G.adjMatrix ℂ + u ^ 2 • (degMat G - 1)) := bass G hVE u
-- 6. Bass with D in place of D − I
example (hVE : Fintype.card V ≤ #G.edgeFinset) (u : ℂ) : det (1 - u • hashimoto G) =
    (1 - u ^ 2) ^ (#G.edgeFinset - Fintype.card V) * det (1 - u • G.adjMatrix ℂ + u ^ 2 • degMat G) := bass G hVE u
-- 7. multiplied Bass without u² ≠ 1
example (u : ℂ) : det (1 - u • hashimoto G) * (1 - u ^ 2) ^ Fintype.card V =
    det (1 + u • rev G) * det (1 - u • G.adjMatrix ℂ + u ^ 2 • (degMat G - 1)) := bass_mul G u
-- 8. det(I + uJ) with 1 + u²
example (u : ℂ) : det (1 + u • rev G) = (1 + u ^ 2) ^ #G.edgeFinset := det_one_add_smul_rev G u
-- 9. trace of B^m against cycles of length m + 1
example (m : ℕ) : trace (hashimoto G ^ m) = cycleCount G (m + 1) := trace_hashimoto_pow G m
-- 10. zeta identity on the closed disc ‖u‖ R ≤ 1
example {R : ℝ} (hR : ∀ d, ∑ e, ‖hashimoto G d e‖ ≤ R) {u : ℂ} (hu : ‖u‖ * R ≤ 1) :
    iharaZeta G u * det (1 - u • hashimoto G) = 1 := iharaZeta_mul_det G hR hu
-- 11. a wrong cycle count for the triangle
example : cycleCount (⊤ : SimpleGraph (Fin 3)) 3 = 7 := by decide
-- 12. trace of M^k against (k+1)-th powers of the roots
example {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n ℂ) (k : ℕ) :
    trace (M ^ k) = (M.charpoly.roots.map (· ^ (k + 1))).sum := trace_pow_eq_sum_roots M k

-- Positive controls
example {lam q : ℝ} (hq : 1 ≤ q) (hlam : |lam| ≤ q + 1) :
    (∀ u : ℂ, 1 - lam * u + q * u ^ 2 = 0 → 1 / q < ‖u‖ → ‖u‖ < 1 → ‖u‖ = 1 / Real.sqrt q) ↔
      (|lam| ≠ q + 1 → |lam| ≤ 2 * Real.sqrt q) := IharaQuadratic.ihara_quad_iff hq hlam
example {q : ℕ} (hq : 1 ≤ q) (hreg : G.IsRegularOfDegree (q + 1)) : IharaRH G q ↔ IsRamanujan G q :=
  ihara_rh_iff_ramanujan G hq hreg
example (hVE : Fintype.card V ≤ #G.edgeFinset) (u : ℂ) : det (1 - u • hashimoto G) =
    (1 - u ^ 2) ^ (#G.edgeFinset - Fintype.card V) *
      det (1 - u • G.adjMatrix ℂ + u ^ 2 • (degMat G - 1)) := bass G hVE u
example (u : ℂ) : det (1 + u • rev G) = (1 - u ^ 2) ^ #G.edgeFinset := det_one_add_smul_rev G u
example (m : ℕ) : trace (hashimoto G ^ (m + 1)) = cycleCount G (m + 1) := trace_hashimoto_pow G m
example {R : ℝ} (hR : ∀ d, ∑ e, ‖hashimoto G d e‖ ≤ R) {u : ℂ} (hu : ‖u‖ * R < 1) :
    iharaZeta G u * det (1 - u • hashimoto G) = 1 := iharaZeta_mul_det G hR hu
example : cycleCount (⊤ : SimpleGraph (Fin 3)) 3 = 6 := by decide
example {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n ℂ) (k : ℕ) :
    trace (M ^ k) = (M.charpoly.roots.map (· ^ k)).sum := trace_pow_eq_sum_roots M k
