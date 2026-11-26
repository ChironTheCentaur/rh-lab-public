import Mathlib.Combinatorics.SimpleGraph.Girth
import Mathlib.Combinatorics.SimpleGraph.Paths

/-!
# A kernel-checkable girth test for graphs given by adjacency tables

A graph on `Fin n` is given by a table `t : List (List ℕ)`: row `u` lists the neighbours of `u`.
`tableGraph t n` joins `u ≠ v` when each lists the other, so it is a simple graph whatever the table.

`noShortB t n m` is a Boolean test: from every vertex `s`, every non-backtracking walk
`s, w, x, …` of length at most `m + 2` misses `s` after its start. `egirth_ge_of_noShortB`: if the test
returns `true`, every cycle has length at least `m + 3`. The test is evaluated by the kernel
(`decide`), so a girth bound for an explicit graph needs no `native_decide`.

## Proof

A cycle `s → w → x → … → s` of length `L` splits as an edge `sw`, an edge `wx` with `x ≠ s`,
and a path `q` from `x` back to `s` of length `L - 2` that avoids `w`. Along a path every step
goes to a vertex other than the previous one, so `q` is among the walks the test explores, and
the test sees it reach `s`.
-/

namespace GraphClassics.CageCheck

/-- Row `u` of the table contains `v`. -/
def adjB (t : List (List ℕ)) (u v : ℕ) : Bool := (t.getD u []).contains v

/-- `u ≠ v` and each lists the other. -/
def tableGraph (t : List (List ℕ)) (n : ℕ) : SimpleGraph (Fin n) where
  Adj u v := u ≠ v ∧ adjB t u v = true ∧ adjB t v u = true
  symm := ⟨fun _ _ h => ⟨Ne.symm h.1, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance (t : List (List ℕ)) (n : ℕ) : DecidableRel (tableGraph t n).Adj :=
  fun _ _ => inferInstanceAs (Decidable (_ ∧ _))

/-- Some non-backtracking walk that starts by leaving `cur` (not towards `prev`) reaches `s`
within `k` steps. -/
def nbw (t : List (List ℕ)) (s : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | k + 1, prev, cur =>
      (t.getD cur []).any fun y => y != prev && (y == s || nbw t s k cur y)

/-- From every `s`, no non-backtracking walk `s, w, x, …` returns to `s` within `m + 2` steps. -/
def noShortB (t : List (List ℕ)) (n m : ℕ) : Bool :=
  (List.range n).all fun s => (t.getD s []).all fun w => (t.getD w []).all fun x =>
    x == s || !nbw t s m w x

variable {t : List (List ℕ)} {n : ℕ}

lemma mem_row_of_adj {u v : Fin n} (h : (tableGraph t n).Adj u v) : (v : ℕ) ∈ t.getD u [] := by
  have := h.2.1
  simpa [adjB] using this

/-- A path to `s` of length between `1` and `k` that avoids `prev` is found by `nbw`. -/
lemma nbw_of_path (s : Fin n) :
    ∀ (k : ℕ) {cur : Fin n} (prev : Fin n) (p : (tableGraph t n).Walk cur s), p.IsPath →
      prev ∉ p.support → 1 ≤ p.length → p.length ≤ k → nbw t s k prev cur = true := by
  intro k
  induction k with
  | zero => intro cur prev p _ _ h1 hk; omega
  | succ k ih =>
    intro cur prev p hp hprev h1 hk
    cases p with
    | nil => simp at h1
    | @cons _ y _ h q =>
      rw [SimpleGraph.Walk.cons_isPath_iff] at hp
      simp only [SimpleGraph.Walk.support_cons, List.mem_cons, not_or] at hprev
      simp only [SimpleGraph.Walk.length_cons] at hk
      have hy : (y : ℕ) ∈ t.getD cur [] := mem_row_of_adj h
      have hyprev : (y : ℕ) ≠ prev := by
        intro hyp
        exact hprev.2 (Fin.ext hyp ▸ q.start_mem_support)
      simp only [nbw, List.any_eq_true]
      refine ⟨y, hy, ?_⟩
      by_cases hys : y = s
      · subst hys; simp [hyprev]
      · have hq1 : 1 ≤ q.length := by
          rcases q with _ | ⟨_, _⟩
          · exact absurd rfl hys
          · simp
        have := ih cur q hp.1 hp.2 hq1 (by omega)
        simp [hyprev, this]

/-- If the test passes, every cycle has length at least `m + 3`. -/
theorem cycle_length_ge_of_noShortB {m : ℕ} (hb : noShortB t n m = true) {a : Fin n}
    (c : (tableGraph t n).Walk a a) (hc : c.IsCycle) : m + 3 ≤ c.length := by
  by_contra hlt
  cases c with
  | nil => exact hc.ne_nil rfl
  | @cons _ w _ h p =>
    rw [SimpleGraph.Walk.cons_isCycle_iff] at hc
    obtain ⟨hp, he⟩ := hc
    cases p with
    | nil => exact (tableGraph t n).loopless.irrefl _ h
    | @cons _ x _ h2 q =>
      rw [SimpleGraph.Walk.cons_isPath_iff] at hp
      obtain ⟨hq, hw⟩ := hp
      have hxa : x ≠ a := by
        rintro rfl
        have hqn : q.length = 0 := by
          rcases q with _ | ⟨h3, q'⟩
          · rfl
          · exfalso
            have := (SimpleGraph.Walk.cons_isPath_iff _ _).1 hq
            exact this.2 q'.end_mem_support
        cases q with
        | nil => exact he (by simp [Sym2.eq_swap])
        | cons _ _ => simp at hqn
      have hq1 : 1 ≤ q.length := by
        rcases q with _ | ⟨_, _⟩
        · exact absurd rfl hxa
        · simp
      simp only [SimpleGraph.Walk.length_cons] at hlt
      have hfound := nbw_of_path a m w q hq hw hq1 (by omega)
      have hrow := mem_row_of_adj h
      have hrow2 := mem_row_of_adj h2
      have hxa' : (x : ℕ) ≠ a := fun e => hxa (Fin.ext e)
      simp only [noShortB, List.all_eq_true, List.mem_range] at hb
      have := hb a a.isLt w hrow x hrow2
      simp [hxa', hfound] at this

/-- If the test passes, the girth is at least `m + 3`. -/
theorem le_egirth_of_noShortB {m : ℕ} (hb : noShortB t n m = true) :
    ((m + 3 : ℕ) : ℕ∞) ≤ (tableGraph t n).egirth :=
  SimpleGraph.le_egirth.mpr fun _ c hc => by exact_mod_cast cycle_length_ge_of_noShortB hb c hc

end GraphClassics.CageCheck
