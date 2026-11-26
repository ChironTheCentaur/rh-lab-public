import LeanClassics.BagchiSupport
-- Control for RandomSup/RandomEuler/BagchiSupport: every example before "Positive controls" MUST fail (lines pinned in
-- controls/plant_bagchi_support.sh); the positive controls after it MUST NOT.
open Filter Set MeasureTheory Complex LeanClassics.WeylPrimes LeanClassics.WeylDirichlet LeanClassics.RandomSup LeanClassics.RandomEuler LeanClassics.BagchiReduction LeanClassics.BagchiRecurrence LeanClassics.BagchiSupport

-- 1. EulerDense ⇒ strong recurrence on a strip left of the critical line (b = 0)
example (h : EulerDense 0) : StronglyRecurrent 0 := stronglyRecurrent_of_eulerDense (by norm_num) h
-- 2. EulerDense ⇒ ZetaSupport at b = 1/4
example (h : EulerDense (1 / 4)) : ZetaSupport (1 / 4) := zetaSupport_of_eulerDense (by norm_num) h
-- 3. the weighted sup bound on the critical line (σ₁ = 1/2, where ∑ n^{-1} diverges)
example {K : Set ℂ} (hK : IsCompact K) (hKσ : ∀ s ∈ K, (1 / 2 : ℝ) ≤ s.re) : True := by obtain ⟨C, -, -⟩ := weighted_sup_bound hK (by norm_num : (1 / 2 : ℝ) < 1 / 2) hKσ; trivial
-- 4. the arc around θ of radius 0 has positive measure (false: it is empty)
example {θ : ℂ} (hθ : ‖θ‖ = 1) : 0 < (AddCircle.haarAddCircle : Measure UnitAddCircle).real (arc θ 0) := arc_pos hθ (by norm_num)
-- 5. at most P primes ≤ P among the primes ≤ N (not what is proved: the bound is P + 1)
example (N P : ℕ) : (Finset.univ.filter fun q : primesLe N => (q : ℕ) ≤ P).card ≤ P := card_filter_le N P
-- 6. the pointwise assembly with 4e in place of 5e
example {N P k : ℕ} (hNk : N < k) (K : Set ℂ) {θ : ℕ → ℂ} (x : UnitAddTorus (primesLe N)) (s : ℂ) (hsK : s ∈ K) {e η M1 : ℝ} (h1 : ‖G (box (fun _ => True) k \ expSet N) 1 nOf x s‖ < e) (h2 : ‖G (box (fun q : primesLe N => ¬((q : ℕ) ≤ P)) k \ {0}) 1 nOf x s‖ < η) (h3 : ‖EA (fun q : primesLe N => (q : ℕ) ≤ P) x s - EK (fun q : primesLe N => (q : ℕ) ≤ P) k x s‖ ≤ e) (h4 : ‖EA (fun q : primesLe N => (q : ℕ) ≤ P) x s - Eθ (fun q : primesLe N => (q : ℕ) ≤ P) θ s‖ ≤ e) (h5 : ‖Eθ (fun q : primesLe N => (q : ℕ) ≤ P) θ s - riemannZeta s‖ ≤ e) (hM1 : ‖riemannZeta s‖ + 3 * e ≤ M1) (hη : M1 * η ≤ e) : ‖DT N K x ⟨s, hsK⟩ - riemannZeta s‖ ≤ 4 * e := key_pointwise hNk K x s hsK h1 h2 h3 h4 h5 hM1 hη
-- 7. the tail sum bound at σ = 1/2
example {N L : ℕ} (S : Finset (primesLe N → ℤ)) (hS : ∀ m ∈ S, ∀ q, 0 ≤ m q) (hL : ∀ m ∈ S, L + 1 ≤ nOf m) : ∑ m ∈ S, (nOf m : ℝ) ^ (-(2 * (1 / 2 : ℝ))) ≤ LeanClassics.BohrMean.tl (1 / 2) L := sum_nOf_le_tl (fun _ hp => prime_of_mem_primesLe hp) (by norm_num) S hS hL
-- 8. the truncation bound at σ₁ = 0 (r = 1: the geometric tail does not decay)
example {N : ℕ} (A : primesLe N → Prop) [DecidablePred A] {c : ℕ} (hc : (Finset.univ.filter A).card ≤ c) {s : ℂ} (hs : (0 : ℝ) ≤ s.re) (x : UnitAddTorus (primesLe N)) (k : ℕ) : ‖EA A x s - EK A k x s‖ ≤ c * (((2 : ℝ) ^ (-(0 : ℝ))) ^ k / (1 - (2 : ℝ) ^ (-(0 : ℝ)))) * (1 / (1 - (2 : ℝ) ^ (-(0 : ℝ)))) ^ c := norm_EA_sub_EK_le (fun _ hp => prime_of_mem_primesLe hp) A hc (by norm_num) hs x k

-- Positive controls: the true statements, retyped
example {b : ℝ} (hb : 1 / 2 ≤ b) (h : EulerDense b) : StronglyRecurrent b :=
  stronglyRecurrent_of_eulerDense hb h
example (h : EulerDense (1 / 2)) : ZetaSupport (1 / 2) := zetaSupport_of_eulerDense le_rfl h
example {K : Set ℂ} (hK : IsCompact K) (hKσ : ∀ s ∈ K, (3 / 4 : ℝ) ≤ s.re) : True := by
  obtain ⟨C, -, -⟩ := weighted_sup_bound hK (by norm_num : (1 / 2 : ℝ) < 3 / 4) hKσ; trivial
example {θ : ℂ} (hθ : ‖θ‖ = 1) :
    0 < (AddCircle.haarAddCircle : Measure UnitAddCircle).real (arc θ (1 / 10)) :=
  arc_pos hθ (by norm_num)
example (N P : ℕ) : (Finset.univ.filter fun q : primesLe N => (q : ℕ) ≤ P).card ≤ P + 1 :=
  card_filter_le N P
example {N L : ℕ} (S : Finset (primesLe N → ℤ)) (hS : ∀ m ∈ S, ∀ q, 0 ≤ m q)
    (hL : ∀ m ∈ S, L + 1 ≤ nOf m) :
    ∑ m ∈ S, (nOf m : ℝ) ^ (-(2 * (3 / 4 : ℝ))) ≤ LeanClassics.BohrMean.tl (3 / 4) L :=
  sum_nOf_le_tl (fun _ hp => prime_of_mem_primesLe hp) (by norm_num) S hS hL
