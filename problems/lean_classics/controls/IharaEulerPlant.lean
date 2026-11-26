import LeanClassics.IharaEuler
-- Control for IharaPrime, IharaEuler: every example before "Positive controls" MUST fail (lines are
-- pinned in controls/plant_ihara_euler.sh); the positive controls after it MUST NOT.
open Matrix Finset LeanClassics LeanClassics.IharaBass LeanClassics.IharaZeta LeanClassics.IharaEuler

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

-- 1. N_n = ∑_{d ∣ n} d π_d without n > 0
example (n : ℕ) : cycleCount G n = ∑ d ∈ n.divisors, d * primeCount G d := cycleCount_eq_sum G
-- 2. N_n = ∑_{d ∣ n} π_d (factor d dropped)
example {n : ℕ} (hn : 0 < n) : cycleCount G n = ∑ d ∈ n.divisors, primeCount G d := cycleCount_eq_sum G hn
-- 3. primitive cycles counted over proper divisors
example {X : Type*} [Fintype X] [DecidableEq X] (r : X → X → Prop) [DecidableRel r] {n : ℕ} (hn : 0 < n) :
    #(IharaPrime.cyc r n) = ∑ d ∈ n.properDivisors, #(IharaPrime.prim r d) := IharaPrime.card_cyc_eq_sum r hn
-- 4. each prime class with d² members
example {X : Type*} [Fintype X] [DecidableEq X] (r : X → X → Prop) [DecidableRel r] (d : ℕ) :
    #(IharaPrime.prim r d) = d ^ 2 * IharaPrime.primeCount r d := IharaPrime.card_prim_eq_mul r d
-- 5. π_d ≤ #darts^(d-1)
example (d : ℕ) : primeCount G d ≤ Fintype.card G.Dart ^ (d - 1) := primeCount_le G d
-- 6. Euler factor (1 − u^d) instead of its inverse
example {u : ℂ} (hu1 : ‖u‖ < 1) (hu : ‖u‖ * Fintype.card G.Dart < 1) :
    HasProd (fun d : ℕ+ => (1 - u ^ (d : ℕ)) ^ primeCount G d) (iharaZeta G u) := hasProd_iharaZeta G hu1 hu
-- 7. Euler product without ‖u‖ < 1
example {u : ℂ} (hu : ‖u‖ * Fintype.card G.Dart < 1) :
    HasProd (fun d : ℕ+ => ((1 - u ^ (d : ℕ))⁻¹) ^ primeCount G d) (iharaZeta G u) := hasProd_iharaZeta G hu
-- 8. exponent d π_d instead of π_d
example {u : ℂ} (hu1 : ‖u‖ < 1) (hu : ‖u‖ * Fintype.card G.Dart < 1) :
    HasProd (fun d : ℕ+ => ((1 - u ^ (d : ℕ))⁻¹) ^ ((d : ℕ) * primeCount G d)) (iharaZeta G u) := hasProd_iharaZeta G hu1 hu
-- 9. Euler product under ‖u‖ · #vertices < 1 instead of ‖u‖ · #darts < 1
example {u : ℂ} (hu1 : ‖u‖ < 1) (hu : ‖u‖ * Fintype.card V < 1) :
    HasProd (fun d : ℕ+ => ((1 - u ^ (d : ℕ))⁻¹) ^ primeCount G d) (iharaZeta G u) := hasProd_iharaZeta G hu1 hu
-- 10. Euler product equal to det(I − uB) rather than its inverse
example {u : ℂ} (hu1 : ‖u‖ < 1) (hu : ‖u‖ * Fintype.card G.Dart < 1) :
    HasProd (fun d : ℕ+ => ((1 - u ^ (d : ℕ))⁻¹) ^ primeCount G d) (det (1 - u • hashimoto G)) := ihara_euler_product G hu1 hu
-- 11. the triangle with three prime classes of length 3 (one per starting dart pair)
example : primeCount (⊤ : SimpleGraph (Fin 3)) 3 = 3 := primeCount_triangle
-- 12. K₄ with 24 prime classes of length 3 (marked cycles, not classes)
example : primeCount (⊤ : SimpleGraph (Fin 4)) 3 = 24 := primeCount_K4_three

-- Positive controls
example {n : ℕ} (hn : 0 < n) : cycleCount G n = ∑ d ∈ n.divisors, d * primeCount G d := cycleCount_eq_sum G hn
example {X : Type*} [Fintype X] [DecidableEq X] (r : X → X → Prop) [DecidableRel r] {n : ℕ} (hn : 0 < n) :
    #(IharaPrime.cyc r n) = ∑ d ∈ n.divisors, #(IharaPrime.prim r d) := IharaPrime.card_cyc_eq_sum r hn
example {X : Type*} [Fintype X] [DecidableEq X] (r : X → X → Prop) [DecidableRel r] (d : ℕ) :
    #(IharaPrime.prim r d) = d * IharaPrime.primeCount r d := IharaPrime.card_prim_eq_mul r d
example (d : ℕ) : primeCount G d ≤ Fintype.card G.Dart ^ d := primeCount_le G d
example {u : ℂ} (hu1 : ‖u‖ < 1) (hu : ‖u‖ * Fintype.card G.Dart < 1) :
    HasProd (fun d : ℕ+ => ((1 - u ^ (d : ℕ))⁻¹) ^ primeCount G d) (iharaZeta G u) := hasProd_iharaZeta G hu1 hu
example {u : ℂ} (hu1 : ‖u‖ < 1) (hu : ‖u‖ * Fintype.card G.Dart < 1) :
    HasProd (fun d : ℕ+ => ((1 - u ^ (d : ℕ))⁻¹) ^ primeCount G d) (det (1 - u • hashimoto G))⁻¹ := ihara_euler_product G hu1 hu
example : primeCount (⊤ : SimpleGraph (Fin 3)) 3 = 2 := primeCount_triangle
example : primeCount (⊤ : SimpleGraph (Fin 4)) 3 = 8 := primeCount_K4_three
