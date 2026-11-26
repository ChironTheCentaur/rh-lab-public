import LeanClassics.ConnesQWNLimit
-- Control for LeanClassics.ConnesQWNLimit: every example in part A MUST fail, with its (only) error on the line marked
-- `expect-error`; controls/plant_connes_qw_nlimit.sh compares the SET of error lines with the set of marked lines.
-- Every example in part B (the true statements, retyped) MUST be accepted.
open Complex Matrix Filter Topology LeanClassics.ConnesQW
open scoped ComplexConjugate ComplexOrder

-- A. Near misses (each is false, or not what is proved).
-- A1. The bound without RH.
example {L : ℝ} (hL : 0 < L) (N : ℕ) : 0 ≤ eps L N :=
  eps_nonneg_of_RH (by assumption) hL N -- expect-error
-- A2. Monotonicity reversed (eps increasing in N).
example (L : ℝ) (N : ℕ) : eps L N ≤ eps L (N + 1) :=
  eps_le_of_le L (Nat.le_succ N) -- expect-error
-- A3. Strict positivity under RH.
example (hRH : RiemannHypothesis) {L : ℝ} (hL : 0 < L) (N : ℕ) : 0 < eps L N :=
  eps_nonneg_of_RH hRH hL N -- expect-error
-- A4. The window length only nonnegative.
example (hRH : RiemannHypothesis) {L : ℝ} (hL : 0 ≤ L) (N : ℕ) : 0 ≤ eps L N :=
  eps_nonneg_of_RH hRH hL N -- expect-error
-- A5. The limit claimed to be 0 (not proved: rung C-c).
example (hRH : RiemannHypothesis) {L : ℝ} (hL : 0 < L) : Tendsto (eps L) atTop (𝓝 0) :=
  tendsto_eps_of_RH hRH hL -- expect-error
-- A6. The limit exists without RH.
example {L : ℝ} (hL : 0 < L) : Tendsto (eps L) atTop (𝓝 (⨅ N, eps L N)) :=
  tendsto_eps_of_RH (by assumption) hL -- expect-error
-- A7. Padding doubles the norm.
example (h : 1 ≤ 2) (x : Idx 1 → ℂ) : star (pad h x) ⬝ᵥ pad h x = 2 * (star x ⬝ᵥ x) :=
  star_pad_dotProduct_pad h x -- expect-error
-- A8. eps at N = 0 with the conjugated (imaginary) part.
example (L : ℝ) : eps L 0 = (QW L 0 (idx0 0) (idx0 0)).im := eps_zero L -- expect-error

-- B. Positive controls: the true statements, retyped, are accepted.
example (hRH : RiemannHypothesis) {L : ℝ} (hL : 0 < L) (N : ℕ) : 0 ≤ eps L N := eps_nonneg_of_RH hRH hL N
example (L : ℝ) (N : ℕ) : eps L (N + 1) ≤ eps L N := eps_le_of_le L (Nat.le_succ N)
example (L : ℝ) : Antitone (eps L) := eps_antitone L
example (hRH : RiemannHypothesis) {L : ℝ} (hL : 0 < L) : Tendsto (eps L) atTop (𝓝 (⨅ N, eps L N)) :=
  tendsto_eps_of_RH hRH hL
example (hRH : RiemannHypothesis) {L : ℝ} (hL : 0 < L) : 0 ≤ ⨅ N, eps L N := iInf_eps_nonneg_of_RH hRH hL
example (L : ℝ) (x : Idx 1 → ℂ) : rayleigh L 2 (pad (by norm_num : 1 ≤ 2) x) = rayleigh L 1 x := rayleigh_pad L _ x
example (L : ℝ) : eps L 0 = (QW L 0 (idx0 0) (idx0 0)).re := eps_zero L
