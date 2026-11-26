import Cryptids.Semantics.Riemann
import Cryptids.Semantics.Riemann95

/-!
# RH is a Π⁰₁ statement, as the RH map node `rh:equiv:pi01-machines` states it

Node statement: "RH is a Π⁰₁ statement: a Turing machine that halts iff RH is false", citing the
744-state machine of Matiyasevich, O'Rear and Aaronson (sorear/metamath-turing-machines,
`machines/2016-riemann-matiyasevich-aaronson-744`; Aaronson, *The Busy Beaver Frontier*, Thm 9).

The proofs are google-deepmind/cryptids' (Apache-2.0), pinned in `lakefile.toml`:
`ConjectureMachines.Semantics.Riemann.halts_riemann744_iff_not_riemannHypothesis` for that very
744-state machine (`Machines.riemann744`, loaded from a table derived from sorear's `riemann.tm`),
and `ConjectureMachines.Riemann95.Semantics.halts_candidate_iff_not_riemannHypothesis` for a
95-state machine. `RiemannHypothesis` is Mathlib's. `Halts M` is
`(StateTransition.eval (step M) init).Dom`: started in state 0 on the blank tape, `M` reaches a
configuration with no transition.

This file adds only:
* `run`/`dom_eval_iff_exists_run_eq_none`: halting of any `σ → Option σ` system is the Σ⁰₁
  statement `∃ n, run f a n = none`, with `run` the plain `n`-fold iteration;
* the node's Π⁰₁ form, `riemannHypothesis_iff_forall_run_isSome_744`: RH holds iff for every `n`
  the 744-state machine is still running after `n` steps (a decidable, `Bool`-valued test per `n`);
* `riemannHypothesis_iff_forall_not_counterexample`: RH as `∀ x, ¬ C x` for cryptids' elementary
  integer predicate `C = MatiyasevichRiemannCounterexample` (`<` between explicit naturals).
-/

namespace Pi01RH

open ConjectureMachines

section Run

variable {σ : Type*} (f : σ → Option σ)

/-- `run f a n` is the state after `n` steps of `f` from `a`, or `none` once a step has failed. -/
def run (a : σ) : ℕ → Option σ
  | 0 => some a
  | n + 1 => (run a n).bind f

variable {f}

theorem reaches_of_run_eq_some {a : σ} :
    ∀ {n : ℕ} {b : σ}, run f a n = some b → StateTransition.Reaches f a b
  | 0, b, h => by
    cases Option.some.inj h
    exact Relation.ReflTransGen.refl
  | n + 1, b, h => by
    simp only [run] at h
    cases hn : run f a n with
    | none => simp [hn] at h
    | some c =>
      rw [hn, Option.bind_some] at h
      exact Relation.ReflTransGen.tail (reaches_of_run_eq_some hn) h

theorem exists_run_eq_some_of_reaches {a b : σ} (h : StateTransition.Reaches f a b) :
    ∃ n, run f a n = some b := by
  induction h with
  | refl => exact ⟨0, rfl⟩
  | tail _ hbc ih =>
    obtain ⟨n, hn⟩ := ih
    exact ⟨n + 1, by simp only [run, hn, Option.bind_some]; exact hbc⟩

/-- Halting of a state-transition system is a Σ⁰₁ statement: some finite run stops. -/
theorem dom_eval_iff_exists_run_eq_none (a : σ) :
    (StateTransition.eval f a).Dom ↔ ∃ n, run f a n = none := by
  constructor
  · intro h
    obtain ⟨hr, hn⟩ := StateTransition.mem_eval.1 (Part.get_mem h)
    obtain ⟨n, hrun⟩ := exists_run_eq_some_of_reaches hr
    exact ⟨n + 1, by simp only [run, hrun, Option.bind_some, hn]⟩
  · rintro ⟨n, hn⟩
    induction n with
    | zero => simp [run] at hn
    | succ n ih =>
      cases hm : run f a n with
      | none => exact ih hm
      | some b =>
        simp only [run, hm, Option.bind_some] at hn
        exact Part.dom_iff_mem.2 ⟨b, StateTransition.mem_eval.2 ⟨reaches_of_run_eq_some hm, hn⟩⟩

end Run

/-- **The node's machine.** The 744-state machine of Matiyasevich, O'Rear and Aaronson halts on
the blank tape iff RH is false (cryptids' theorem, restated). -/
theorem halts_riemann744_iff_not_riemannHypothesis :
    Halts Machines.riemann744 ↔ ¬ RiemannHypothesis :=
  Semantics.Riemann.halts_riemann744_iff_not_riemannHypothesis

/-- **RH is Π⁰₁.** RH holds iff, for every `n`, the 744-state machine is still running after `n`
steps from the blank tape. -/
theorem riemannHypothesis_iff_forall_run_isSome_744 :
    RiemannHypothesis ↔ ∀ n : ℕ, (run (step Machines.riemann744) init n).isSome = true := by
  rw [← not_not (a := RiemannHypothesis), ← halts_riemann744_iff_not_riemannHypothesis,
    ConjectureMachines.Halts, dom_eval_iff_exists_run_eq_none]
  simp [Option.isSome_iff_ne_none]

/-- The same for cryptids' 95-state machine. -/
theorem halts_riemann95_iff_not_riemannHypothesis :
    Halts Machines.riemann95 ↔ ¬ RiemannHypothesis :=
  Riemann95.Semantics.halts_candidate_iff_not_riemannHypothesis

/-- RH is `∀ x, ¬ C x` for cryptids' elementary integer predicate `C`. -/
theorem riemannHypothesis_iff_forall_not_counterexample :
    RiemannHypothesis ↔ ∀ x : ℕ, ¬ MatiyasevichRiemannCounterexample x := by
  have h : (∃ x : ℕ, MatiyasevichRiemannCounterexample x) ↔ ¬ RiemannHypothesis :=
    Semantics.Riemann.halts_riemann744_iff_exists_counterexample.symm.trans
      halts_riemann744_iff_not_riemannHypothesis
  constructor
  · exact fun hRH x hx => h.1 ⟨x, hx⟩ hRH
  · intro hn
    by_contra hc
    obtain ⟨x, hx⟩ := h.2 hc
    exact hn x hx

end Pi01RH
