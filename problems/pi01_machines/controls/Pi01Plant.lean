import Pi01RH
-- Control for Pi01RH and cryptids' halting theorems: the lines marked FAIL must each fail; nothing else may.
-- Each failing example states a near miss of the node's statement and tries to close it with the proof.
open ConjectureMachines Pi01RH

-- 1. sign flipped: halts iff RH (rather than iff not RH)
example : ConjectureMachines.Halts Machines.riemann744 ↔ RiemannHypothesis :=
  halts_riemann744_iff_not_riemannHypothesis -- FAIL
-- 2. a different machine (the 104-state one) under the 744-state proof
example : ConjectureMachines.Halts Machines.riemann104 ↔ ¬ RiemannHypothesis :=
  halts_riemann744_iff_not_riemannHypothesis -- FAIL
-- 3. Pi01 form with the test inverted (stopped after every n)
example : RiemannHypothesis ↔ ∀ n : ℕ, (run (step Machines.riemann744) init n).isSome = false :=
  riemannHypothesis_iff_forall_run_isSome_744 -- FAIL
-- 4. Pi01 form with the quantifier weakened to some n
example : RiemannHypothesis ↔ ∃ n : ℕ, (run (step Machines.riemann744) init n).isSome = true :=
  riemannHypothesis_iff_forall_run_isSome_744 -- FAIL
-- 5. counterexample form with the negation dropped
example : RiemannHypothesis ↔ ∀ x : ℕ, MatiyasevichRiemannCounterexample x :=
  riemannHypothesis_iff_forall_not_counterexample -- FAIL
-- 6. the 95-state machine with the sign flipped
example : ConjectureMachines.Halts Machines.riemann95 ↔ RiemannHypothesis :=
  halts_riemann95_iff_not_riemannHypothesis -- FAIL

-- Positive controls: the true statements, retyped, are accepted.
example : ConjectureMachines.Halts Machines.riemann744 ↔ ¬ RiemannHypothesis :=
  Semantics.Riemann.halts_riemann744_iff_not_riemannHypothesis
example : RiemannHypothesis ↔ ∀ n : ℕ, (run (step Machines.riemann744) init n).isSome = true :=
  riemannHypothesis_iff_forall_run_isSome_744
example : RiemannHypothesis ↔ ∀ x : ℕ, ¬ MatiyasevichRiemannCounterexample x :=
  riemannHypothesis_iff_forall_not_counterexample
example : ConjectureMachines.Halts Machines.riemann95 ↔ ¬ RiemannHypothesis :=
  halts_riemann95_iff_not_riemannHypothesis
example {σ : Type} (f : σ → Option σ) (a : σ) :
    (StateTransition.eval f a).Dom ↔ ∃ n, run f a n = none :=
  dom_eval_iff_exists_run_eq_none a
