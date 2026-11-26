import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Nat.Find
import Mathlib.Logic.Relation

/-!
# Eulerian circuits of directed multigraphs, and de Bruijn sequences

A directed multigraph is given by a finite type `E` of arcs and maps `tl hd : E → V` sending an arc
to its tail and head.

* `GraphClassics.DirectedEuler.exists_circuit` (Euler's theorem for digraphs): if every vertex has
  as many arcs leaving as entering, and the head of any arc reaches the tail of any arc, then there
  is a closed walk using every arc exactly once, given as a list of all the arcs in which
  consecutive arcs meet and the last meets the first;
* `GraphClassics.DirectedEuler.exists_circuit_zmod`: the same circuit as a bijection
  `c : ZMod N → E` with `hd (c i) = tl (c (i + 1))`;
* `GraphClassics.DeBruijnSeq.exists_deBruijn` (de Bruijn 1946, Flye Sainte-Marie 1894): for
  `k ≥ 1` letters and every `m` there is a cyclic word `s` of length `k ^ m` in which every word of
  length `m` occurs exactly once as a cyclic window `s i, s (i + 1), …, s (i + m - 1)`.

## Proof

Take a trail (a list of distinct arcs, consecutive ones meeting) of greatest length. It cannot be
extended, so every arc leaving its final vertex `w` is on it. If `w` were not its first vertex, the
trail would enter `w` once more than it leaves it, so `w` would have more arcs entering than
leaving. Hence the trail is closed. If an arc `f` is not on it but leaves a vertex of the trail,
rotate the trail to end at that vertex and append `f`: a longer trail. Otherwise no arc leaves the
trail's vertex set, and since the trail's arcs return into that set, nothing outside is reachable,
against the hypothesis.

For de Bruijn take the arcs to be the words of length `m = n + 1` and the vertices the words of
length `n`, an arc running from its first `n` letters to its last `n` letters. Each vertex has
`k` arcs out and `k` in, and every vertex reaches every other in `n` steps. Reading the first
letter of each arc along an Euler circuit gives the sequence.
-/

namespace GraphClassics.DirectedEuler

open Finset

variable {V E : Type*} [Fintype E] [DecidableEq V] [DecidableEq E] (tl hd : E → V)

omit [Fintype E] [DecidableEq E] in
/-- Counting heads and tails along a trail `a :: t`: each inner vertex is entered as often as it
is left. -/
theorem count_aux (w : V) : ∀ (a : E) (t : List E), (a :: t).IsChain (fun x y => hd x = tl y) →
    (a :: t).countP (fun e => hd e = w) + (if tl a = w then 1 else 0) =
      (a :: t).countP (fun e => tl e = w) +
        (if hd ((a :: t).getLast (List.cons_ne_nil a t)) = w then 1 else 0) := by
  intro a t
  induction t generalizing a with
  | nil =>
    intro _
    simp only [List.countP_cons, List.countP_nil, List.getLast_singleton]
    split_ifs <;> simp_all
  | cons b t ih =>
    intro h
    rw [List.isChain_cons_cons] at h
    have h2 := ih b h.2
    rw [List.getLast_cons_cons]
    rw [List.countP_cons (l := b :: t), List.countP_cons (l := b :: t)]
    have hab := h.1
    simp only [decide_eq_true_eq] at h2 ⊢
    rw [hab]
    split_ifs at h2 ⊢ <;> omega

omit [Fintype E] in
/-- On a list without repetitions, `countP` is the number of distinct elements satisfying the
predicate. -/
theorem countP_eq_card {l : List E} (hl : l.Nodup) (p : E → Prop) [DecidablePred p] :
    l.countP (fun e => p e) = #(l.toFinset.filter p) := by
  rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (hl.filter _)]
  congr 1
  ext e
  simp

/-- A trail that cannot be extended at its end, in a balanced digraph, is closed. -/
theorem closed_of_maximal (hbal : ∀ v, #{e | tl e = v} = #{e | hd e = v}) (a : E) (t : List E)
    (hnd : (a :: t).Nodup) (hch : (a :: t).IsChain (fun x y => hd x = tl y))
    (hmax : ∀ e, tl e = hd ((a :: t).getLast (List.cons_ne_nil a t)) → e ∈ a :: t) :
    hd ((a :: t).getLast (List.cons_ne_nil a t)) = tl a := by
  set w := hd ((a :: t).getLast (List.cons_ne_nil a t)) with hw
  by_contra hne
  have h := count_aux tl hd w a t hch
  rw [← hw, ite_eq_right (Ne.symm hne), ite_eq_left rfl] at h
  rw [countP_eq_card hnd (fun e => hd e = w), countP_eq_card hnd (fun e => tl e = w)] at h
  have h1 : (a :: t).toFinset.filter (fun e => tl e = w) = univ.filter (fun e => tl e = w) := by
    ext e
    simp only [mem_filter, List.mem_toFinset, mem_univ, true_and]
    exact ⟨fun h => h.2, fun h => ⟨hmax e h, h⟩⟩
  have h2 : #((a :: t).toFinset.filter (fun e => hd e = w)) ≤ #(univ.filter (fun e => hd e = w)) :=
    card_le_card (filter_subset_filter _ (subset_univ _))
  rw [h1] at h
  have := hbal w
  omega

/-- Reachability along arcs. -/
def Reach (x y : V) : Prop := Relation.ReflTransGen (fun a b => ∃ g, tl g = a ∧ hd g = b) x y

/-- A trail: distinct arcs, consecutive ones meeting. -/
def IsTrail (l : List E) : Prop := l.Nodup ∧ l.IsChain (fun x y => hd x = tl y)

/-- **Euler's theorem for directed multigraphs**: in a digraph where every vertex has as many arcs
leaving as entering, and the head of any arc reaches the tail of any arc, some list of all the arcs
(each once) is a closed trail. -/
theorem exists_circuit (hbal : ∀ v, #{e | tl e = v} = #{e | hd e = v})
    (hconn : ∀ e f : E, Reach tl hd (hd e) (tl f)) :
    ∃ l : List E, l.Nodup ∧ l.length = Fintype.card E ∧
      l.IsChain (fun x y => hd x = tl y) ∧ ∀ x ∈ l.getLast?, ∀ y ∈ l.head?, hd x = tl y := by
  classical
  by_cases hE : IsEmpty E
  · exact ⟨[], List.nodup_nil, by simp [Fintype.card_eq_zero], List.isChain_nil, by simp⟩
  obtain ⟨e0⟩ := not_isEmpty_iff.mp hE
  have : Nonempty E := ⟨e0⟩
  let P : ℕ → Prop := fun n => ∃ l : List E, IsTrail tl hd l ∧ l.length = n
  have hP1 : P 1 := ⟨[e0], ⟨List.nodup_singleton _, List.isChain_singleton _⟩, rfl⟩
  have h1le : 1 ≤ Fintype.card E := Fintype.card_pos
  obtain ⟨L, ⟨hLnd, hLch⟩, hLlen⟩ := Nat.findGreatest_spec (P := P) h1le hP1
  have hlong : ∀ l : List E, IsTrail tl hd l → l.length ≤ L.length := by
    intro l hl
    rw [hLlen]
    exact Nat.le_findGreatest hl.1.length_le_card ⟨l, hl, rfl⟩
  have hL1 : 1 ≤ L.length := hLlen ▸ Nat.le_findGreatest h1le hP1
  obtain ⟨a, t, rfl⟩ : ∃ a t, L = a :: t := by
    cases L with
    | nil => simp at hL1
    | cons a t => exact ⟨a, t, rfl⟩
  -- the longest trail is closed
  have hmax : ∀ e, tl e = hd ((a :: t).getLast (List.cons_ne_nil a t)) → e ∈ a :: t := by
    intro e he
    by_contra hen
    have htr : IsTrail tl hd ((a :: t) ++ [e]) := by
      refine ⟨List.nodup_append.mpr ⟨hLnd, List.nodup_singleton _, ?_⟩, ?_⟩
      · intro x hx y hy
        rw [List.mem_singleton] at hy
        subst hy
        exact fun h => hen (h ▸ hx)
      · refine hLch.append (List.isChain_singleton _) ?_
        intro x hx y hy
        rw [List.getLast?_eq_some_getLast (List.cons_ne_nil a t), Option.mem_some_iff] at hx
        simp only [List.head?_cons, Option.mem_some_iff] at hy
        subst hx hy
        exact he.symm
    have := hlong _ htr
    simp at this
  have hclosed := closed_of_maximal tl hd hbal a t hLnd hLch hmax
  -- every arc of the trail returns into the trail's vertex set
  have hnext : ∀ g ∈ a :: t, ∃ g' ∈ a :: t, hd g = tl g' := by
    intro g hg
    obtain ⟨L1, L2, hsplit⟩ := List.append_of_mem hg
    cases L2 with
    | nil =>
      refine ⟨a, List.mem_cons_self, ?_⟩
      rw [← hclosed]
      congr 1
      simp [hsplit]
    | cons b L3 =>
      refine ⟨b, by rw [hsplit]; simp, ?_⟩
      have hc := hLch
      rw [hsplit, List.isChain_append] at hc
      exact List.isChain_cons_cons.mp hc.2.1 |>.1
  refine ⟨a :: t, hLnd, ?_, hLch, ?_⟩
  swap
  · intro x hx y hy
    rw [List.getLast?_eq_some_getLast (List.cons_ne_nil a t), Option.mem_some_iff] at hx
    simp only [List.head?_cons, Option.mem_some_iff] at hy
    subst hx hy
    exact hclosed
  by_contra hlen
  have hlt : (a :: t).length < Fintype.card E :=
    lt_of_le_of_ne hLnd.length_le_card hlen
  obtain ⟨f, hf⟩ : ∃ f, f ∉ a :: t := by
    by_contra hall
    push Not at hall
    have : (a :: t).toFinset = univ := eq_univ_of_forall fun f => List.mem_toFinset.mpr (hall f)
    have h2 := List.toFinset_card_of_nodup hLnd
    rw [this, card_univ] at h2
    omega
  by_cases hA : ∃ f, f ∉ a :: t ∧ ∃ g ∈ a :: t, tl g = tl f
  · -- rotate the trail to start at `g` and append `f`
    obtain ⟨f, hf, g, hg, hgf⟩ := hA
    obtain ⟨L1, L2, hsplit⟩ := List.append_of_mem hg
    have hrot : IsTrail tl hd ((g :: L2) ++ L1 ++ [f]) := by
      have hperm : ((g :: L2) ++ L1 ++ [f]).Perm ((a :: t) ++ [f]) := by
        rw [hsplit]
        exact (List.perm_append_comm).append_right _
      have hnd2 : ((a :: t) ++ [f]).Nodup := List.nodup_append.mpr ⟨hLnd,
        List.nodup_singleton _, fun x hx y hy => by
          rw [List.mem_singleton] at hy; subst hy; exact fun h => hf (h ▸ hx)⟩
      refine ⟨hperm.nodup_iff.mpr hnd2, ?_⟩
      have hc := hLch
      rw [hsplit, List.isChain_append] at hc
      obtain ⟨hc1, hc2, hc3⟩ := hc
      -- the rotated trail is a chain and ends at `tl g`
      have hrc : ((g :: L2) ++ L1).IsChain (fun x y => hd x = tl y) := by
        refine hc2.append hc1 ?_
        intro x hx y hy
        have hxl : x = (a :: t).getLast (List.cons_ne_nil a t) := by
          have : (a :: t).getLast? = some x := by
            rw [hsplit, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil g L2)]
            exact Option.mem_def.mp hx
          rw [List.getLast?_eq_some_getLast (List.cons_ne_nil a t)] at this
          exact (Option.some_injective _ this).symm
        have hya : y = a := by
          have : (a :: t).head? = some y := by
            rw [hsplit]
            cases L1 with
            | nil => simp at hy
            | cons c L1' => simpa using hy
          simpa using this.symm
        rw [hxl, hya]
        exact hclosed
      refine hrc.append (List.isChain_singleton _) ?_
      intro x hx y hy
      simp only [List.head?_cons, Option.mem_some_iff] at hy
      subst hy
      rw [← hgf]
      cases L1 with
      | nil =>
        simp only [List.append_nil] at hx hsplit
        have : (a :: t).getLast? = some x := by rw [hsplit]; exact hx
        rw [List.getLast?_eq_some_getLast (List.cons_ne_nil a t)] at this
        rw [← (Option.some_injective _ this), hclosed]
        have : a = g := by simpa using (congrArg List.head? hsplit)
        rw [this]
      | cons c L1' =>
        rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil c L1')] at hx
        have := hc3 x hx g (by simp)
        exact this
    have := hlong _ hrot
    have h2 : (a :: t).length = L1.length + (L2.length + 1) := by
      rw [hsplit]; simp
    simp only [List.length_append, List.length_cons, List.length_nil] at this h2
    omega
  · -- no arc leaves the trail's vertex set, so `tl f` is unreachable
    push Not at hA
    have hreach : ∀ y, Reach tl hd (hd a) y → ∃ g ∈ a :: t, tl g = y := by
      intro y hy
      induction hy with
      | refl => exact hnext a List.mem_cons_self |>.imp fun g' h => ⟨h.1, h.2.symm⟩
      | tail _ hstep ih =>
        obtain ⟨g, hgt, hgh⟩ := hstep
        obtain ⟨g1, hg1, hg1t⟩ := ih
        by_cases hgL : g ∈ a :: t
        · obtain ⟨g', hg', hgg'⟩ := hnext g hgL
          exact ⟨g', hg', by rw [← hgg', hgh]⟩
        · exact absurd (hg1t.trans hgt.symm) (hA g hgL g1 hg1)
    obtain ⟨g, hg, hgf⟩ := hreach _ (hconn a f)
    exact hA f hf g hg hgf

/-- **Euler's theorem for directed multigraphs**, cyclic form: the arcs can be numbered by
`ZMod N`, `N = |E| > 0`, so that each arc's head is the next arc's tail. -/
theorem exists_circuit_zmod (hbal : ∀ v, #{e | tl e = v} = #{e | hd e = v})
    (hconn : ∀ e f : E, Reach tl hd (hd e) (tl f)) (N : ℕ) [NeZero N]
    (hN : Fintype.card E = N) :
    ∃ c : ZMod N → E, Function.Bijective c ∧ ∀ i, hd (c i) = tl (c (i + 1)) := by
  obtain ⟨l, hnd, hlen, hch, hcl⟩ := exists_circuit tl hd hbal hconn
  rw [hN] at hlen
  have hv : ∀ i : ZMod N, i.val < l.length := fun i => hlen ▸ ZMod.val_lt i
  refine ⟨fun i => l[i.val]'(hv i), ?_, ?_⟩
  · have hinj : Function.Injective fun i : ZMod N => l[i.val]'(hv i) := by
      intro i j hij
      have := (List.nodup_iff_injective_getElem.mp hnd) (a₁ := ⟨i.val, hv i⟩)
        (a₂ := ⟨j.val, hv j⟩) hij
      exact ZMod.val_injective N (Fin.mk.inj_iff.mp this)
    refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, ?_⟩
    rw [ZMod.card, hN]
  · intro i
    have hval : (i + 1).val = (i.val + 1) % N := by
      rw [ZMod.val_add, ZMod.val_one_eq_one_mod, Nat.add_mod_mod]
    have hi := ZMod.val_lt i
    simp only
    by_cases h : i.val + 1 < N
    · have : (i + 1).val = i.val + 1 := by rw [hval, Nat.mod_eq_of_lt h]
      simp only [this]
      exact List.isChain_iff_getElem.mp hch i.val (by omega)
    · have h0 : (i + 1).val = 0 := by
        rw [hval, show i.val + 1 = N by omega, Nat.mod_self]
      simp only [h0]
      have hne : l ≠ [] := List.ne_nil_of_length_pos (by omega)
      have hlast : l[i.val]'(hv i) = l.getLast hne := by
        rw [List.getLast_eq_getElem]
        congr 1
        omega
      have hfirst : l[0]'(by omega) = l.head hne := (List.head_eq_getElem hne).symm
      rw [hlast, hfirst]
      exact hcl _ (List.getLast?_eq_some_getLast hne ▸ rfl) _ (List.head?_eq_some_head hne ▸ rfl)

end GraphClassics.DirectedEuler

namespace GraphClassics.DeBruijnSeq

open Finset GraphClassics.DirectedEuler

variable {k n : ℕ}

/-- In the de Bruijn graph each vertex has exactly `k` outgoing arcs. -/
theorem card_init_eq (v : Fin n → Fin k) :
    #{e : Fin (n + 1) → Fin k | Fin.init e = v} = k := by
  trans #(univ : Finset (Fin k))
  swap
  · simp
  refine card_bij' (fun e _ => e (Fin.last n)) (fun a _ => Fin.snoc v a) (by simp) (by simp) ?_ ?_
  · intro e he
    rw [mem_filter] at he
    rw [← he.2]
    exact Fin.snoc_init_self e
  · intro a _
    simp

/-- In the de Bruijn graph each vertex has exactly `k` incoming arcs. -/
theorem card_tail_eq (v : Fin n → Fin k) :
    #{e : Fin (n + 1) → Fin k | Fin.tail e = v} = k := by
  trans #(univ : Finset (Fin k))
  swap
  · simp
  refine card_bij' (fun e _ => e 0) (fun a _ => Fin.cons a v) (by simp) (by simp) ?_ ?_
  · intro e he
    rw [mem_filter] at he
    rw [← he.2]
    exact Fin.cons_self_tail e
  · intro a _
    simp

/-- In the de Bruijn graph every vertex reaches every other one. -/
theorem reach_all (hk : 0 < k) (u v : Fin n → Fin k) :
    Reach (Fin.init : (Fin (n + 1) → Fin k) → Fin n → Fin k) Fin.tail u v := by
  let seq : ℕ → Fin k := fun t =>
    if h : t < n then u ⟨t, h⟩ else if h' : t - n < n then v ⟨t - n, h'⟩ else ⟨0, hk⟩
  let w : ℕ → Fin n → Fin k := fun j i => seq (i.val + j)
  have hw0 : w 0 = u := by
    funext i
    simp [w, seq, i.isLt]
  have hwn : w n = v := by
    funext i
    have h1 : ¬ i.val + n < n := by omega
    have h2 : i.val + n - n < n := by omega
    simp only [w, seq, h1, h2, dite_false, dite_true]
    congr 1
    ext
    simp
  have hstep : ∀ j, Reach (Fin.init : (Fin (n + 1) → Fin k) → Fin n → Fin k) (Fin.tail : (Fin (n + 1) → Fin k) → Fin n → Fin k) (w j) (w (j + 1)) := by
    intro j
    refine Relation.ReflTransGen.single ⟨fun i : Fin (n + 1) => seq (i.val + j), ?_, ?_⟩
    · funext i
      rfl
    · funext i
      simp only [Fin.tail, w, Fin.val_succ]
      congr 1
      omega
  have : ∀ j, Reach (Fin.init : (Fin (n + 1) → Fin k) → Fin n → Fin k) (Fin.tail : (Fin (n + 1) → Fin k) → Fin n → Fin k) (w 0) (w j) := by
    intro j
    induction j with
    | zero => exact Relation.ReflTransGen.refl
    | succ j ih => exact ih.trans (hstep j)
  rw [← hw0, ← hwn]
  exact this n

/-- **De Bruijn sequences** (Flye Sainte-Marie 1894, de Bruijn 1946): for `k ≥ 1` letters and any
length `m`, some cyclic word `s` of length `k ^ m` contains every word of length `m` exactly once as
a cyclic window. -/
theorem exists_deBruijn (hk : 0 < k) (m : ℕ) :
    ∃ s : ZMod (k ^ m) → Fin k,
      Function.Bijective fun i : ZMod (k ^ m) => fun j : Fin m => s (i + (j.val : ZMod (k ^ m))) := by
  have : NeZero (k ^ m) := ⟨pow_ne_zero _ hk.ne'⟩
  cases m with
  | zero =>
    refine ⟨fun _ => ⟨0, hk⟩, ?_, ?_⟩
    · intro i j _
      exact Subsingleton.elim (α := ZMod 1) i j
    · intro f
      exact ⟨0, funext fun j => j.elim0⟩
  | succ n =>
    have hcard : Fintype.card (Fin (n + 1) → Fin k) = k ^ (n + 1) := by simp
    obtain ⟨c, hc, hstep⟩ := exists_circuit_zmod
      (Fin.init : (Fin (n + 1) → Fin k) → Fin n → Fin k) Fin.tail
      (fun v => by rw [card_init_eq, card_tail_eq]) (fun e f => reach_all hk _ _) _ hcard
    refine ⟨fun i => c i 0, ?_⟩
    have key : ∀ j (hj : j < n + 1) (i : ZMod (k ^ (n + 1))),
        c i ⟨j, hj⟩ = c (i + (j : ZMod (k ^ (n + 1)))) 0 := by
      intro j
      induction j with
      | zero => intro _ i; simp
      | succ j ih =>
        intro hj i
        have h1 := congrFun (hstep i) ⟨j, by omega⟩
        simp only [Fin.tail, Fin.init] at h1
        have h2 : c i ⟨j + 1, hj⟩ = c (i + 1) ⟨j, by omega⟩ := by
          exact h1
        rw [h2, ih (by omega), Nat.cast_succ, add_assoc, add_comm (1 : ZMod _)]
    have hfun : (fun i : ZMod (k ^ (n + 1)) => fun j : Fin (n + 1) =>
        c (i + (j.val : ZMod (k ^ (n + 1)))) 0) = c := by
      funext i j
      exact (key j.val j.isLt i).symm
    rw [hfun]
    exact hc

/-- Example: `00010111` is a binary de Bruijn sequence of order three. -/
theorem deBruijn_example :
    Function.Bijective fun i : ZMod 8 => fun j : Fin 3 =>
      (![0, 0, 0, 1, 0, 1, 1, 1] : Fin 8 → Fin 2) (i + (j.val : ZMod 8)) := by
  decide

/-- Control: `00001111` is not a de Bruijn sequence (`000` occurs twice, `010` never). -/
theorem not_deBruijn_example :
    ¬ Function.Bijective fun i : ZMod 8 => fun j : Fin 3 =>
      (![0, 0, 0, 0, 1, 1, 1, 1] : Fin 8 → Fin 2) (i + (j.val : ZMod 8)) := by
  decide

end GraphClassics.DeBruijnSeq
