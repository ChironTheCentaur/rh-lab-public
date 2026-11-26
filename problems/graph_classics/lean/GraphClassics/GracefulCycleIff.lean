import GraphClassics.GracefulCycle

/-!
# Rosa's theorem on graceful cycles

For `n ≥ 3`, the cycle `C_n` (Mathlib's `cycleGraph n`) has a graceful labelling if and only if
`n ≡ 0` or `3 (mod 4)`: `GraphClassics.GracefulCycleIff.graceful_iff`. The statement is credited
to A. Rosa (1967) by the Wikipedia article "Graceful labeling", read 2026-10-14; Rosa's paper was
not checked, and the labelling below is not claimed to be his. The "only if" half is
`GraphClassics.GracefulCycle.not_graceful`.

The labelling (`label`): vertex `i` gets `i / 2` if `i` is even, `n − (i − 1) / 2` if `i` is odd
and `i < h`, and `n − (i + 1) / 2` if `i` is odd and `i ≥ h`, where `h = (n + 1) / 2`. The edge
`{i, i + 1}` (`i + 1 < n`) then has gap `n − i` for `i < h` and `n − i − 1` for `i ≥ h`, and the
edge `{n − 1, 0}` has gap `n − h` (`gap_eq`).

* `GraphClassics.GracefulCycleIff.adj_iff`: adjacency in `cycleGraph n` (`n ≥ 3`) in terms of
  `Fin.val`.
* `GraphClassics.GracefulCycleIff.control`: `C_5` with this labelling is not graceful, so the
  congruence condition is used.
-/

namespace GraphClassics.GracefulCycleIff

open Finset SimpleGraph GraphClassics.Graceful

/-- `(a - b).val` in `Fin n`. -/
lemma val_sub_eq {n : ℕ} (a b : Fin n) :
    ((a - b : Fin n) : ℕ) = if b.val ≤ a.val then a.val - b.val else n - b.val + a.val := by
  rw [Fin.sub_def]
  change (n - b.val + a.val) % n = _
  have ha := a.isLt
  have hb := b.isLt
  split_ifs with h
  · rw [show n - b.val + a.val = n + (a.val - b.val) by omega, Nat.add_mod_left,
      Nat.mod_eq_of_lt (by omega)]
  · exact Nat.mod_eq_of_lt (by omega)

/-- Adjacency in the cycle `0, 1, …, n − 1`. -/
lemma adj_iff {n : ℕ} (hn : 3 ≤ n) {u v : Fin n} :
    (cycleGraph n).Adj u v ↔ u.val + 1 = v.val ∨ v.val + 1 = u.val ∨
      (u.val = 0 ∧ v.val + 1 = n) ∨ (v.val = 0 ∧ u.val + 1 = n) := by
  rw [cycleGraph_adj', val_sub_eq, val_sub_eq]
  have := u.isLt
  have := v.isLt
  split_ifs <;> omega

/-- The labelling. -/
def label (n : ℕ) (i : Fin n) : ℕ :=
  if i.val % 2 = 0 then i.val / 2
  else if i.val < (n + 1) / 2 then n - (i.val - 1) / 2 else n - (i.val + 1) / 2

/-- The first vertex `i` of the edge `{i, i + 1}`, with `n − 1` for `{n − 1, 0}`. -/
def start {n : ℕ} : Sym2 (Fin n) → ℕ :=
  Sym2.lift ⟨fun a b => if a.val + 1 = b.val then a.val else if b.val + 1 = a.val then b.val
    else n - 1, fun a b => by dsimp only; split_ifs <;> omega⟩

/-- The gap of the edge starting at `i`. -/
def gapAt (n i : ℕ) : ℕ :=
  if i < (n + 1) / 2 then n - i else if i + 1 < n then n - i - 1 else n - (n + 1) / 2

/-- **The gap of each edge.** -/
theorem gap_eq {n : ℕ} (hn : 3 ≤ n) (hmod : n % 4 = 0 ∨ n % 4 = 3) {e : Sym2 (Fin n)}
    (he : e ∈ (cycleGraph n).edgeSet) : gap (label n) e = gapAt n (start e) := by
  induction e using Sym2.ind with
  | h a b =>
  rw [mem_edgeSet, adj_iff hn] at he
  have := a.isLt
  have := b.isLt
  unfold gap start
  simp only [Sym2.lift_mk]
  unfold label gapAt
  split_ifs <;> omega

/-- An edge of the cycle is determined by where it starts. -/
lemma eq_of_start_eq {n : ℕ} (hn : 3 ≤ n) {e e' : Sym2 (Fin n)}
    (he : e ∈ (cycleGraph n).edgeSet) (he' : e' ∈ (cycleGraph n).edgeSet)
    (h : start e = start e') : e = e' := by
  induction e using Sym2.ind with
  | h a b =>
  induction e' using Sym2.ind with
  | h c d =>
  rw [mem_edgeSet, adj_iff hn] at he he'
  have := a.isLt
  have := b.isLt
  have := c.isLt
  have := d.isLt
  unfold start at h
  simp only [Sym2.lift_mk] at h
  rw [Sym2.eq_iff]
  split_ifs at h <;>
    first
    | exact Or.inl ⟨Fin.ext (by omega), Fin.ext (by omega)⟩
    | exact Or.inr ⟨Fin.ext (by omega), Fin.ext (by omega)⟩
    | omega

/-- **Rosa: `C_n` is graceful for `n ≡ 0, 3 (mod 4)`** (`n ≥ 3`). -/
theorem graceful {n : ℕ} (hn : 3 ≤ n) (hmod : n % 4 = 0 ∨ n % 4 = 3) :
    IsGraceful (cycleGraph n) (label n) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
  refine ⟨?_, ?_, ?_⟩
  · intro a b h
    have := a.isLt
    have := b.isLt
    unfold label at h
    apply Fin.ext
    split_ifs at h <;> omega
  · intro v
    rw [GracefulCycle.card_edgeFinset]
    have := v.isLt
    unfold label
    split_ifs <;> omega
  · intro e he e' he' h
    rw [gap_eq hn hmod he, gap_eq hn hmod he'] at h
    apply eq_of_start_eq hn he he'
    have hlt : ∀ x ∈ (cycleGraph (k + 3)).edgeSet, start x < k + 3 := by
      intro x hx
      induction x using Sym2.ind with
      | h a b =>
      have := a.isLt
      have := b.isLt
      unfold start
      simp only [Sym2.lift_mk]
      split_ifs <;> omega
    have := hlt e he
    have := hlt e' he'
    unfold gapAt at h
    split_ifs at h <;> omega

/-- **Rosa's theorem**: for `n ≥ 3`, `C_n` is graceful if and only if `n ≡ 0` or `3 (mod 4)`. -/
theorem graceful_iff {n : ℕ} (hn : 3 ≤ n) :
    (∃ f, IsGraceful (cycleGraph n) f) ↔ n % 4 = 0 ∨ n % 4 = 3 := by
  constructor
  · rintro ⟨f, hf⟩
    by_contra h
    exact GracefulCycle.not_graceful hn (by omega) f hf
  · intro h
    exact ⟨label n, graceful hn h⟩

/-- Control: on `C_5` the same labelling is not graceful. -/
theorem control : ¬ IsGraceful (cycleGraph 5) (label 5) :=
  GracefulCycle.five _

end GraphClassics.GracefulCycleIff
