import DbnConverse
-- Control for RTIdentities/RTDynamics/RTReduction: the lines marked FAIL must each fail; nothing else may.
open DeBruijnNewman DbnConverse DbnConverse.RodgersTao Finset

-- 1. the triple sum of 1/((x''−x)(x''−x')) claimed to be 1, not 0
example {ι : Type} [DecidableEq ι] (K : Finset ι) (x : ι → ℝ) (hx : Set.InjOn x K) : ∑ k ∈ K, ∑ k' ∈ K.erase k, ∑ k'' ∈ (K.erase k).erase k', 1 / ((x k'' - x k) * (x k'' - x k')) = 1 := sum_triple_inv K x hx -- FAIL
-- 2. the virial triple sum with the sign flipped
example {ι : Type} [DecidableEq ι] (K : Finset ι) (x : ι → ℝ) (hx : Set.InjOn x K) : ∑ k ∈ K, ∑ k' ∈ K.erase k, ∑ k'' ∈ (K.erase k).erase k', (x k - x k') ^ 2 / ((x k'' - x k) * (x k'' - x k')) = (K.card : ℝ) * (K.card - 1) * (K.card - 2) := sum_triple_sq K x hx -- FAIL
-- 3. the Hamiltonian rate −2E in place of −4E
example {ι : Type} [DecidableEq ι] {x : ℝ → ι → ℝ} {K : Finset ι} {t : ℝ} {e : ι → ℝ} (h : ParticleLaw x K t e) (hx : Set.InjOn (x t) K) : HasDerivAt (fun s => ∑ k ∈ K, ∑ k' ∈ K.erase k, Real.log (1 / |x s k - x s k'|)) (-2 * ∑ k ∈ K, ∑ k' ∈ K.erase k, 1 / (x t k - x t k') ^ 2 - ∑ k ∈ K, ∑ k' ∈ K.erase k, (e k - e k') / (x t k - x t k')) t := hamiltonian_law h hx -- FAIL
-- 4. the virial constant 4n(n−1) in place of 4n²(n−1)
example {ι : Type} [DecidableEq ι] {x : ℝ → ι → ℝ} {K : Finset ι} {t : ℝ} {e : ι → ℝ} (h : ParticleLaw x K t e) (hx : Set.InjOn (x t) K) : HasDerivAt (fun s => ∑ k ∈ K, ∑ k' ∈ K.erase k, (x s k - x s k') ^ 2) (4 * (K.card : ℝ) * (K.card - 1) + 2 * ∑ k ∈ K, ∑ k' ∈ K.erase k, (x t k - x t k') * (e k - e k')) t := virial_law h hx -- FAIL
-- 5. the energy rate with +2 (energy increasing) in place of −2
example {ι : Type} [DecidableEq ι] {x : ℝ → ι → ℝ} {K : Finset ι} {t : ℝ} {e : ι → ℝ} (h : ParticleLaw x K t e) (hx : Set.InjOn (x t) K) : HasDerivAt (fun s => ∑ k ∈ K, ∑ k' ∈ K.erase k, 1 / (x s k - x s k') ^ 2) (2 * ∑ k ∈ K, ∑ k' ∈ K.erase k, (2 / (x t k - x t k') ^ 2 - ∑ k'' ∈ (K.erase k).erase k', 1 / ((x t k'' - x t k) * (x t k'' - x t k'))) ^ 2 - 2 * ∑ k ∈ K, ∑ k' ∈ K.erase k, (e k - e k') / (x t k - x t k') ^ 3) t := energy_law h hx -- FAIL
-- 6. the zero velocity inverted: H'/H'' in place of H''/H'
example {ξ : ℝ → ℝ} {t ξ' : ℝ} (hξ : HasDerivAt ξ ξ' t) (hz : ∀ᶠ s in nhds t, H s (ξ s) = 0) (hd : deriv (H t) (ξ t) ≠ 0) : (ξ' : ℂ) = deriv (H t) (ξ t) / deriv (deriv (H t)) (ξ t) := zero_velocity hξ hz hd -- FAIL
-- 7. the polynomial velocity without the factor 2
example {ι : Type} [DecidableEq ι] (K : Finset ι) (a : ι → ℝ) (hx : Set.InjOn a K) {k : ι} (hk : k ∈ K) : (Polynomial.derivative (Polynomial.derivative (∏ j ∈ K, (Polynomial.X - Polynomial.C (a j))))).eval (a k) = (Polynomial.derivative (∏ j ∈ K, (Polynomial.X - Polynomial.C (a j)))).eval (a k) * ∑ j ∈ K.erase k, 1 / (a k - a j) := (prod_root_deriv K a hx hk).2 -- FAIL
-- 8. the reduction with t ≤ 0 in place of t < 0 (would say H_0 has a non-real zero, i.e. ¬RH)
example : NewmanConjecture ↔ ∀ t : ℝ, t ≤ 0 → ∃ z : ℂ, H t z = 0 ∧ z.im ≠ 0 := zero_le_iff -- FAIL
-- 9. RH ↔ Λ = 0 without Newman's conjecture as a hypothesis
example : RiemannHypothesis ↔ deBruijnNewmanConstant = 0 := riemannHypothesis_iff_eq_zero_of_newman -- FAIL
-- 10. Newman's conjecture claimed outright from the reduction lemmas (it is not proved here)
example : NewmanConjecture := zero_le_iff.mpr -- FAIL

-- Positive controls: the true statements, retyped, are accepted.
example {ι : Type} [DecidableEq ι] (K : Finset ι) (x : ι → ℝ) (hx : Set.InjOn x K) : ∑ k ∈ K, ∑ k' ∈ K.erase k, ∑ k'' ∈ (K.erase k).erase k', (x k - x k') ^ 2 / ((x k'' - x k) * (x k'' - x k')) = -((K.card : ℝ) * (K.card - 1) * (K.card - 2)) := sum_triple_sq K x hx
example {ξ : ℝ → ℝ} {t ξ' : ℝ} (hξ : HasDerivAt ξ ξ' t) (hz : ∀ᶠ s in nhds t, H s (ξ s) = 0) (hd : deriv (H t) (ξ t) ≠ 0) : (ξ' : ℂ) = deriv (deriv (H t)) (ξ t) / deriv (H t) (ξ t) := zero_velocity hξ hz hd
example : NewmanConjecture ↔ ∀ t : ℝ, t < 0 → ∃ z : ℂ, H t z = 0 ∧ z.im ≠ 0 := zero_le_iff
-- the identities on a concrete configuration: x = (0, 1, 3) on Fin 3 gives −3·2·1 = −6
example : ∑ k ∈ (univ : Finset (Fin 3)), ∑ k' ∈ univ.erase k, ∑ k'' ∈ (univ.erase k).erase k', ((![0, 1, 3] : Fin 3 → ℝ) k - (![0, 1, 3] : Fin 3 → ℝ) k') ^ 2 / (((![0, 1, 3] : Fin 3 → ℝ) k'' - (![0, 1, 3] : Fin 3 → ℝ) k) * ((![0, 1, 3] : Fin 3 → ℝ) k'' - (![0, 1, 3] : Fin 3 → ℝ) k')) = -6 := by
  rw [sum_triple_sq _ _ (by intro a _ b _ h; fin_cases a <;> fin_cases b <;> simp_all)]; simp; norm_num
