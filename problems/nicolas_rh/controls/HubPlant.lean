import NicolasRH.Hub
-- Control for NicolasRH/Hub.lean: every example before "Positive controls" MUST fail (lines pinned in
-- controls/plant_hub.sh); the positive controls after it MUST NOT. Each is a near miss of a proved theorem.
open Filter LeanClassics.Robin NicolasRH NicolasRH.Hub

-- 1. RH as "no zero right of 1"
example : RiemannHypothesis ↔ ZeroFreeRight 1 :=
  riemannHypothesis_iff_zeroFreeRight_half
-- 2. Robin's failure set with the n ≥ 3 guard dropped (n = 1, 2 also fail)
example : ZeroFreeRight (1 / 2) ↔ ∀ n : ℕ, 1 ≤ n → (¬ RobinIneq n ↔ n ∈ exceptions) :=
  zeroFreeRight_half_iff_robin_failure_set
-- 3. Lagarias at every n including n = 0
example : ZeroFreeRight (1 / 2) ↔ ∀ n : ℕ, LagariasIneq n :=
  zeroFreeRight_half_iff_lagariasStatement
-- 4. the threshold-free form claimed for Robin instead of Nicolas
example : ZeroFreeRight (1 / 2) ↔ ∀ᶠ n : ℕ in atTop, RobinIneq n :=
  zeroFreeRight_half_iff_eventually_nicolasIneq
-- 5. Robin from n > 5039 (5040 is an exception)
example : ZeroFreeRight (1 / 2) ↔ ∀ n : ℕ, 5039 < n → RobinIneq n :=
  zeroFreeRight_half_iff_robinStatement

-- Positive controls
example : RiemannHypothesis ↔ ZeroFreeRight (1 / 2) := riemannHypothesis_iff_zeroFreeRight_half
example : ZeroFreeRight (1 / 2) ↔ ∀ n : ℕ, 3 ≤ n → (¬ RobinIneq n ↔ n ∈ exceptions) :=
  zeroFreeRight_half_iff_robin_failure_set
example : ZeroFreeRight (1 / 2) ↔ ∀ n : ℕ, 1 ≤ n → LagariasIneq n :=
  zeroFreeRight_half_iff_lagariasStatement
example : ZeroFreeRight (1 / 2) ↔ ∀ᶠ k : ℕ in atTop, NicolasIneq k :=
  zeroFreeRight_half_iff_eventually_nicolasIneq
example : ZeroFreeRight (1 / 2) ↔ ∀ n : ℕ, 5040 < n → RobinIneq n :=
  zeroFreeRight_half_iff_robinStatement
example : RobinStatement ↔ NicolasStatement := robinStatement_iff_nicolasStatement
