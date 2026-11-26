import LeanClassics.SharpLittlewood
-- Control for SharpLittlewood: every line marked FAIL must fail (pinned in controls/plant_sharp_littlewood.sh);
-- the positive controls after them must not.
open Filter LeanClassics.SharpLittlewood LeanClassics.LittlewoodELI LeanClassics.LittlewoodBigO

-- 1. the ELI2 limit 1/(4π max(A,2)²) exceeded: 1/(2π max(A,2)²) claimed
example {A : ℕ} (hE : ELI2At A) {c : ℝ} (hc0 : 0 ≤ c) (hc : c < 1 / (2 * Real.pi * ((max A 2 : ℕ) : ℝ) ^ 2)) : ∃ᶠ t : ℝ in atTop, t + c * lll t ^ 2 * √t < Chebyshev.psi t := psi_gt_rate_sq_sharp hE hc0 hc -- FAIL
-- 2. max(A,2) dropped to A (A = 1 would give 1/(4π))
example {A : ℕ} (hE : ELI2At A) {c : ℝ} (hc0 : 0 ≤ c) (hc : c < 1 / (4 * Real.pi * (A : ℝ) ^ 2)) : ∃ᶠ t : ℝ in atTop, t + c * lll t ^ 2 * √t < Chebyshev.psi t := psi_gt_rate_sq_sharp hE hc0 hc -- FAIL
-- 3. Lamzouri's sharp 1/(2π) claimed from ELI via this route
example (hE : ELI) {c : ℝ} (hc0 : 0 ≤ c) (hc : c < 1 / (2 * Real.pi)) : ∃ᶠ t : ℝ in atTop, t + c * lll t ^ 2 * √t < Chebyshev.psi t := psi_gt_rate_sq_sharp_of_ELI hE hc0 hc -- FAIL
-- 4. the weight bound with factor 2 (no η)
example {ι : Type} [Fintype ι] [DecidableEq ι] {g φ : ι → ℝ} {μ : ℝ} (hμ : 0 < μ) (hs : LeanClassics.TrigWeight.Sep g μ) {r : ι → ℝ} (hr : ∀ i, 0 ≤ r i) {L : ℝ} (hL : 0 ≤ L) {a X : ℝ} (hX : 16 * 2 ^ Fintype.card ι / μ ≤ X) (hpt : ∀ v ∈ Set.Icc a (a + X), -L ≤ ∑ i, r i * Real.cos (g i * v + φ i)) : ∑ i, r i ≤ 2 * L := LeanClassics.SharpWeight.sum_le_two_mul_of_forall_ge hμ hs hr hL one_pos le_rfl hX hpt -- FAIL
-- 5. the transfer with factor 1 (no η)
example {κ : ℝ → ℝ} (hκ0 : ∀ x, 0 ≤ κ x) (hκm : Monotone κ) (hθ : ∀ᶠ t : ℝ in atTop, Chebyshev.theta t - t ≤ κ t * √t) : ∀ᶠ n : ℕ in atTop, (Nat.primeCounting n : ℝ) ≤ LeanClassics.PiLiOmegaPM.Li n + (κ n + 1) * √(n : ℝ) / Real.log n := LeanClassics.SharpTransfer.theta_le_rate_transfer_sharp hκ0 hκm one_pos hθ -- FAIL
-- 6. the coefficient bound claimed on [1, ηT] (below 1/η)
example {T γ η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) (hγ1 : 1 ≤ γ) (hγT : γ ≤ η * T) : (1 - 4 * η) / γ ≤ ‖aa T (1 / (2 * T)) γ‖ := LeanClassics.SharpPair.norm_aa_ge_sharp hη hη1 hγ1 hγT -- FAIL
-- 7. the core without the η ≤ 1/4 restriction
example (hRH : RiemannHypothesis) {A : ℕ} {CE : ℝ} (hCE : 0 < CE) (hfreq : ∃ᶠ T in atTop, ∀ G : Finset ℝ, (∀ g ∈ G, IsOrd T g) → ∀ ℓ : G → ℤ, ℓ ≠ 0 → (∃ k, |ℓ k| ≤ 2 ∧ ∀ i, i ≠ k → |ℓ i| ≤ 1) → CE * Real.exp (-(T ^ A)) ≤ |∑ i, (ℓ i : ℝ) * (i : ℝ)|) {κ : ℝ → ℝ} (hκ0 : ∀ x, 0 ≤ κ x) (hκm : Monotone κ) (hπ : ∀ᶠ n : ℕ in atTop, (Nat.primeCounting n : ℝ) ≤ LeanClassics.PiLiOmegaPM.Li n + κ n * √(n : ℝ) / Real.log n) {η : ℝ} (hη : 0 < η) (hsmall : ∀ M c : ℝ, 0 < c → ∀ᶠ T : ℝ in atTop, M + 2 * (1 + η) ^ 3 * κ (Real.exp (Real.exp (c * T ^ (max A 2)))) < 2 * (1 - 4 * η) * (Real.log (η * T) - Real.log (2 * Real.pi)) ^ 2 / (4 * Real.pi)) : False := LeanClassics.SharpCore.false_of_rate_sharp hRH hCE hfreq hκ0 hκm hπ hη (by assumption) hsmall -- FAIL

-- Positive controls: the true statements, retyped
example {A : ℕ} (hE : ELI2At A) {c : ℝ} (hc0 : 0 ≤ c) (hc : c < 1 / (4 * Real.pi * ((max A 2 : ℕ) : ℝ) ^ 2)) : ∃ᶠ t : ℝ in atTop, t + c * lll t ^ 2 * √t < Chebyshev.psi t := psi_gt_rate_sq_sharp hE hc0 hc
example {A : ℕ} (hE : ELI2At A) {c : ℝ} (hc0 : 0 ≤ c) (hc : c < 1 / (4 * Real.pi * ((max A 2 : ℕ) : ℝ) ^ 2)) : ∃ᶠ t : ℝ in atTop, t + c * lll t ^ 2 * √t < Chebyshev.theta t := theta_gt_rate_sq_sharp hE hc0 hc
example (hE : ELI) {c : ℝ} (hc0 : 0 ≤ c) (hc : c < 1 / (16 * Real.pi)) : ∃ᶠ t : ℝ in atTop, t + c * lll t ^ 2 * √t < Chebyshev.psi t := psi_gt_rate_sq_sharp_of_ELI hE hc0 hc
example : ELI2 ↔ ∃ A, ELI2At A := eli2_iff
