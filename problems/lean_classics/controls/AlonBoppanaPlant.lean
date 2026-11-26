import LeanClassics.AlonBoppana
-- Control for AlonBoppanaNilli, AlonBoppanaSpectral, AlonBoppana: every example before "Positive controls"
-- MUST fail (lines are pinned in controls/plant_alon_boppana.sh); the positive controls after it MUST NOT.
open Matrix Finset LeanClassics LeanClassics.AlonBoppanaNilli LeanClassics.AlonBoppanaSpectral LeanClassics.AlonBoppana

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

-- 1. Nilli's bound without the (2√q − 1)/(k + 1) correction
example {L : V → ℕ} {k q : ℕ} (hq : 1 ≤ q) (hreg : G.IsRegularOfDegree (q + 1)) (hL : IsLayering G L k) :
    2 * Real.sqrt q * ∑ x, nilli L q k x ^ 2 ≤ nilli L q k ⬝ᵥ (G.adjMatrix ℝ *ᵥ nilli L q k) := nilli_bound hq hreg hL
-- 2. Nilli's bound with correction over k + 2
example {L : V → ℕ} {k q : ℕ} (hq : 1 ≤ q) (hreg : G.IsRegularOfDegree (q + 1)) (hL : IsLayering G L k) :
    (2 * Real.sqrt q - (2 * Real.sqrt q - 1) / (k + 2)) * ∑ x, nilli L q k x ^ 2 ≤ nilli L q k ⬝ᵥ (G.adjMatrix ℝ *ᵥ nilli L q k) := nilli_bound hq hreg hL
-- 3. Nilli's bound without q ≥ 1
example {L : V → ℕ} {k q : ℕ} (hreg : G.IsRegularOfDegree (q + 1)) (hL : IsLayering G L k) :
    (2 * Real.sqrt q - (2 * Real.sqrt q - 1) / (k + 1)) * ∑ x, nilli L q k x ^ 2 ≤ nilli L q k ⬝ᵥ (G.adjMatrix ℝ *ᵥ nilli L q k) := nilli_bound hreg hL
-- 4. at most q − 1 up-neighbours
example {L : V → ℕ} {k q : ℕ} (hreg : G.IsRegularOfDegree (q + 1)) (hL : IsLayering G L k) {x : V} (hx : L x ≤ k) :
    #({y | G.Adj x y ∧ L y = L x + 1} : Finset V) ≤ q - 1 := card_up_le hreg hL hx
-- 5. level growth at i = k
example {L : V → ℕ} {k q : ℕ} (hreg : G.IsRegularOfDegree (q + 1)) (hL : IsLayering G L k) {i : ℕ} (hi : i ≤ k) :
    #(level L (i + 1)) ≤ q * #(level L i) := card_level_succ_le hreg hL hi
-- 6. two eigenvalues without A-orthogonality
example {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℝ} (hA : A.IsHermitian) {θ : ℝ} {f g : n → ℝ} (hf : f ≠ 0) (hg : g ≠ 0) (hfg : f ⬝ᵥ g = 0) (hθf : θ * (f ⬝ᵥ f) ≤ f ⬝ᵥ (A *ᵥ f)) (hθg : θ * (g ⬝ᵥ g) ≤ g ⬝ᵥ (A *ᵥ g)) :
    ∃ i j, i ≠ j ∧ θ ≤ hA.eigenvalues i ∧ θ ≤ hA.eigenvalues j := two_eigenvalues_ge hA hf hg hfg hθf hθg
-- 7. two test vectors giving three eigenvalues
example {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℝ} (hA : A.IsHermitian) {θ : ℝ} {f g : n → ℝ} (hf : f ≠ 0) (hg : g ≠ 0) (hfg : f ⬝ᵥ g = 0) (hAfg : f ⬝ᵥ (A *ᵥ g) = 0) (hθf : θ * (f ⬝ᵥ f) ≤ f ⬝ᵥ (A *ᵥ f)) (hθg : θ * (g ⬝ᵥ g) ≤ g ⬝ᵥ (A *ᵥ g)) :
    ∃ i j l, i ≠ j ∧ j ≠ l ∧ i ≠ l ∧ θ ≤ hA.eigenvalues i ∧ θ ≤ hA.eigenvalues j ∧ θ ≤ hA.eigenvalues l := two_eigenvalues_ge hA hf hg hfg hAfg hθf hθg
-- 8. edges at distance 2k + 1 only
example {q k : ℕ} (hq : 1 ≤ q) (hreg : G.IsRegularOfDegree (q + 1)) {u v u' v' : V} (huv : G.Adj u v) (hu'v' : G.Adj u' v') (hfar : Far G u v u' v' (2 * k + 1)) :
    ∃ i j, i ≠ j ∧ 2 * Real.sqrt q - (2 * Real.sqrt q - 1) / (k + 1) ≤ (adjMatrix_isHermitian G).eigenvalues i ∧ 2 * Real.sqrt q - (2 * Real.sqrt q - 1) / (k + 1) ≤ (adjMatrix_isHermitian G).eigenvalues j := alon_boppana_nilli hq hreg huv hu'v' hfar
-- 9. vertex count 2 (q + 2)^(2k + 1)
example {q k : ℕ} (hq : 1 ≤ q) (hreg : G.IsRegularOfDegree (q + 1)) (hV : 2 * (q + 2) ^ (2 * k + 1) < Fintype.card V) :
    ∃ i j, i ≠ j ∧ 2 * Real.sqrt q - (2 * Real.sqrt q - 1) / (k + 1) ≤ (adjMatrix_isHermitian G).eigenvalues i ∧ 2 * Real.sqrt q - (2 * Real.sqrt q - 1) / (k + 1) ≤ (adjMatrix_isHermitian G).eigenvalues j := alon_boppana_of_card hq hreg hV
-- 10. Alon–Boppana with 2√q + ε
example {q : ℕ} (hq : 1 ≤ q) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ (W : Type) [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj], H.IsRegularOfDegree (q + 1) → N ≤ Fintype.card W → ∃ i j, i ≠ j ∧ 2 * Real.sqrt q + ε ≤ (adjMatrix_isHermitian H).eigenvalues i ∧ 2 * Real.sqrt q + ε ≤ (adjMatrix_isHermitian H).eigenvalues j := alon_boppana hq hε
-- 11. Alon–Boppana without ε > 0
example {q : ℕ} (hq : 1 ≤ q) {ε : ℝ} :
    ∃ N : ℕ, ∀ (W : Type) [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj], H.IsRegularOfDegree (q + 1) → N ≤ Fintype.card W → ∃ i j, i ≠ j ∧ 2 * Real.sqrt q - ε ≤ (adjMatrix_isHermitian H).eigenvalues i ∧ 2 * Real.sqrt q - ε ≤ (adjMatrix_isHermitian H).eigenvalues j := alon_boppana hq
-- 12. level characterization without j ≤ k
example {u v x : V} {k j : ℕ} : edgeLevel G u v k x ≤ j ↔ Near G u v x j := edgeLevel_le_iff

-- Positive controls
example {L : V → ℕ} {k q : ℕ} (hq : 1 ≤ q) (hreg : G.IsRegularOfDegree (q + 1)) (hL : IsLayering G L k) :
    (2 * Real.sqrt q - (2 * Real.sqrt q - 1) / (k + 1)) * ∑ x, nilli L q k x ^ 2 ≤ nilli L q k ⬝ᵥ (G.adjMatrix ℝ *ᵥ nilli L q k) := nilli_bound hq hreg hL
example {L : V → ℕ} {k q : ℕ} (hreg : G.IsRegularOfDegree (q + 1)) (hL : IsLayering G L k) {x : V} (hx : L x ≤ k) :
    #({y | G.Adj x y ∧ L y = L x + 1} : Finset V) ≤ q := card_up_le hreg hL hx
example {L : V → ℕ} {k q : ℕ} (hreg : G.IsRegularOfDegree (q + 1)) (hL : IsLayering G L k) {i : ℕ} (hi : i < k) :
    #(level L (i + 1)) ≤ q * #(level L i) := card_level_succ_le hreg hL hi
example {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℝ} (hA : A.IsHermitian) {θ : ℝ} {f g : n → ℝ} (hf : f ≠ 0) (hg : g ≠ 0) (hfg : f ⬝ᵥ g = 0) (hAfg : f ⬝ᵥ (A *ᵥ g) = 0) (hθf : θ * (f ⬝ᵥ f) ≤ f ⬝ᵥ (A *ᵥ f)) (hθg : θ * (g ⬝ᵥ g) ≤ g ⬝ᵥ (A *ᵥ g)) :
    ∃ i j, i ≠ j ∧ θ ≤ hA.eigenvalues i ∧ θ ≤ hA.eigenvalues j := two_eigenvalues_ge hA hf hg hfg hAfg hθf hθg
example {q k : ℕ} (hq : 1 ≤ q) (hreg : G.IsRegularOfDegree (q + 1)) {u v u' v' : V} (huv : G.Adj u v) (hu'v' : G.Adj u' v') (hfar : Far G u v u' v' (2 * k + 2)) :
    ∃ i j, i ≠ j ∧ 2 * Real.sqrt q - (2 * Real.sqrt q - 1) / (k + 1) ≤ (adjMatrix_isHermitian G).eigenvalues i ∧ 2 * Real.sqrt q - (2 * Real.sqrt q - 1) / (k + 1) ≤ (adjMatrix_isHermitian G).eigenvalues j := alon_boppana_nilli hq hreg huv hu'v' hfar
example {q k : ℕ} (hq : 1 ≤ q) (hreg : G.IsRegularOfDegree (q + 1)) (hV : 2 * (q + 2) ^ (2 * k + 2) < Fintype.card V) :
    ∃ i j, i ≠ j ∧ 2 * Real.sqrt q - (2 * Real.sqrt q - 1) / (k + 1) ≤ (adjMatrix_isHermitian G).eigenvalues i ∧ 2 * Real.sqrt q - (2 * Real.sqrt q - 1) / (k + 1) ≤ (adjMatrix_isHermitian G).eigenvalues j := alon_boppana_of_card hq hreg hV
example {q : ℕ} (hq : 1 ≤ q) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ (W : Type) [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj], H.IsRegularOfDegree (q + 1) → N ≤ Fintype.card W → ∃ i j, i ≠ j ∧ 2 * Real.sqrt q - ε ≤ (adjMatrix_isHermitian H).eigenvalues i ∧ 2 * Real.sqrt q - ε ≤ (adjMatrix_isHermitian H).eigenvalues j := alon_boppana hq hε
example {u v x : V} {k j : ℕ} (hj : j ≤ k) : edgeLevel G u v k x ≤ j ↔ Near G u v x j := edgeLevel_le_iff hj
