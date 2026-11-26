import GraphClassics.KCycle
import GraphClassics.Ore

/-!
# The Chvátal–Erdős theorem

A graph on at least 3 vertices whose connectivity is at least its independence number is
Hamiltonian (Chvátal–Erdős 1972): `SimpleGraph.isHamiltonian_of_independence_le_connectivity`.
Connectivity is stated as in `GraphClassics.Menger.exists_internally_disjoint_of_connectivity`
(more than `k` vertices, and no set of fewer than `k` vertices separates two vertices outside it),
and the independence number as "every independent set has at most `k` vertices".

## Proof

Take a longest cycle `C` and suppose a vertex `x` is off it. A fan from `x` to `C` has `k` paths
(fewer only if every vertex of `C` is an end). No two ends are consecutive on `C`, and no successor
of an end is adjacent to `x`, and no two successors are adjacent: each would give a longer cycle
(`exists_detour`, `exists_reroute`). So `x` and the `k` successors form an independent set of
`k + 1` vertices.
-/

set_option linter.unusedSectionVars false

open Finset

namespace GraphClassics.Menger

variable {V : Type*} [DecidableEq V]

/-- `b` follows `a` on the cyclic list `c`. -/
def Next (c : List V) (a b : V) : Prop := ∃ n rest, c.rotate n = a :: b :: rest

lemma next_exists {c : List V} (h2 : 2 ≤ c.length) {a : V} (ha : a ∈ c) : ∃ b, Next c a b := by
  obtain ⟨P, Q, rfl⟩ := List.append_of_mem ha
  have hrot : (P ++ a :: Q).rotate P.length = a :: (Q ++ P) := by
    rw [List.rotate_append_length_eq]; simp
  obtain ⟨b, rest, hbr⟩ := List.exists_cons_of_ne_nil (show Q ++ P ≠ [] by
    intro h
    rw [List.append_eq_nil_iff] at h
    simp [h.1, h.2] at h2)
  exact ⟨b, P.length, rest, by rw [hrot, hbr]⟩

lemma next_index {c : List V} {a b : V} (h : Next c a b) :
    ∃ (i : ℕ) (hi : i < c.length), c[i] = a ∧
      c[(i + 1) % c.length]'(Nat.mod_lt _ (by omega)) = b := by
  obtain ⟨n, rest, hr⟩ := h
  have hL : 0 < c.length := by
    have := congrArg List.length hr
    rw [List.length_rotate] at this
    simp at this; omega
  have h0 : (c.rotate n)[0]'(by rw [List.length_rotate]; omega) = a := by simp [hr]
  have h1 : (c.rotate n)[1]'(by rw [hr]; simp) = b := by simp [hr]
  rw [List.getElem_rotate] at h0 h1
  refine ⟨n % c.length, Nat.mod_lt _ hL, by simpa using h0, ?_⟩
  convert h1 using 2
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_comm]

lemma next_unique_right {c : List V} (hnd : c.Nodup) {a b b' : V} (h : Next c a b)
    (h' : Next c a b') : b = b' := by
  obtain ⟨i, hi, hia, hib⟩ := next_index h
  obtain ⟨i', hi', hia', hib'⟩ := next_index h'
  have : i = i' := (hnd.getElem_inj_iff).1 (hia.trans hia'.symm)
  subst this
  rw [← hib, ← hib']

lemma next_unique_left {c : List V} (hnd : c.Nodup) {a a' b : V} (h : Next c a b)
    (h' : Next c a' b) : a = a' := by
  obtain ⟨i, hi, hia, hib⟩ := next_index h
  obtain ⟨i', hi', hia', hib'⟩ := next_index h'
  have e := (hnd.getElem_inj_iff).1 (hib.trans hib'.symm)
  have hm : ∀ j, j < c.length → (j + 1) % c.length = if j + 1 < c.length then j + 1 else 0 := by
    intro j hj
    split_ifs with h
    · exact Nat.mod_eq_of_lt h
    · rw [show j + 1 = c.length by omega, Nat.mod_self]
  simp only [hm i hi, hm i' hi'] at e
  have : i = i' := by split_ifs at e <;> omega
  subst this
  rw [← hia, ← hia']

lemma next_mem {c : List V} {a b : V} (h : Next c a b) : a ∈ c ∧ b ∈ c := by
  obtain ⟨n, rest, hr⟩ := h
  have ha : a ∈ c.rotate n := by rw [hr]; simp
  have hb : b ∈ c.rotate n := by rw [hr]; simp
  exact ⟨List.mem_rotate.1 ha, List.mem_rotate.1 hb⟩

lemma next_ne {c : List V} (hnd : c.Nodup) {a b : V} (h : Next c a b) : a ≠ b := by
  obtain ⟨n, rest, hr⟩ := h
  have : (c.rotate n).Nodup := List.nodup_rotate.2 hnd
  rw [hr] at this
  rintro rfl
  simp at this

lemma next_adj {G : SimpleGraph V} {c : List V} (hcl : Closed G.Adj c) {a b : V}
    (h : Next c a b) : G.Adj a b := by
  obtain ⟨n, rest, hr⟩ := h
  have := closed_rotate hcl n
  rw [hr] at this
  exact (List.isChain_cons_cons.1 (show (a :: b :: (rest ++ [a])).IsChain G.Adj from this)).1

/-- A duplicate-free list containing another and one more vertex is longer. -/
lemma length_lt_of_subset {c c' : List V} (hnd : c.Nodup) {x : V} (hx : x ∉ c) (hx' : x ∈ c')
    (hsub : ∀ v ∈ c, v ∈ c') : c.length < c'.length := by
  have : (x :: c).Subperm c' := List.subperm_of_subset (List.nodup_cons.2 ⟨hx, hnd⟩)
    (fun v hv => by
      rcases List.mem_cons.1 hv with rfl | hv
      exacts [hx', hsub v hv])
  simpa using this.length_le

/-- Rerouting a cycle `y, a, M, y', b, N` through `x`, when `x` reaches `y` and `y'` by disjoint
paths off the cycle and `a b` is an edge: `x → y' → M reversed → a → b → N → y → x`. -/
lemma exists_reroute {G : SimpleGraph V} {c : List V} (hc : IsCyc G c) {x : V} (hx : x ∉ c)
    {n : ℕ} {y a y' b : V} {M N : List V} (hrot : c.rotate n = y :: a :: M ++ y' :: b :: N)
    (hab : G.Adj a b) {Qy Qy' : List V}
    (hy : (x :: (Qy ++ [y])).Nodup ∧ (x :: (Qy ++ [y])).IsChain G.Adj)
    (hy' : (x :: (Qy' ++ [y'])).Nodup ∧ (x :: (Qy' ++ [y'])).IsChain G.Adj)
    (hQyc : ∀ v ∈ Qy, v ∉ c) (hQy'c : ∀ v ∈ Qy', v ∉ c) (hdisj : Qy.Disjoint Qy') :
    ∃ c', IsCyc G c' ∧ x ∈ c' ∧ ∀ v ∈ c, v ∈ c' := by
  obtain ⟨hnd, h3, hcl⟩ := hc
  have hrnd : (y :: a :: M ++ y' :: b :: N).Nodup := hrot ▸ List.nodup_rotate.2 hnd
  have hrcl : (y :: a :: M ++ y' :: b :: N ++ [y]).IsChain G.Adj := by
    have := closed_rotate hcl n
    rw [hrot] at this
    exact this
  have hmemc : ∀ v, v ∈ y :: a :: M ++ y' :: b :: N ↔ v ∈ c := fun v => by
    rw [← hrot, List.mem_rotate]
  have hsplit : y :: a :: M ++ y' :: b :: N ++ [y] = (y :: a :: M ++ [y']) ++ (b :: N ++ [y]) := by
    simp
  rw [hsplit, List.isChain_append] at hrcl
  obtain ⟨h1, h2, -⟩ := hrcl
  have hL2 : (y' :: (M.reverse ++ [a])).IsChain G.Adj := by
    have := reverse_isChain_adj (show (a :: M ++ [y']).IsChain G.Adj from h1.tail)
    simpa using this
  have hL3 : (a :: (b :: N ++ [y])).IsChain G.Adj := List.IsChain.cons_cons hab h2
  have hL4 : (y :: (Qy.reverse ++ [x])).IsChain G.Adj := by
    have := reverse_isChain_adj hy.2
    simpa using this
  have j1 := join_isChain (l₁ := x :: (Qy' ++ [y'])) (l₂ := y' :: (M.reverse ++ [a]))
    (List.cons_ne_nil _ _) (List.cons_ne_nil _ _) (by simp) hy'.2 hL2
  have j2 := join_isChain (l₂ := a :: (b :: N ++ [y])) (join_ne_nil (List.cons_ne_nil _ _))
    (List.cons_ne_nil _ _) (by simp [join]) j1 hL3
  have j3 := join_isChain (l₂ := y :: (Qy.reverse ++ [x]))
    (join_ne_nil (join_ne_nil (List.cons_ne_nil _ _))) (List.cons_ne_nil _ _) (by simp [join]) j2 hL4
  set c' := x :: (Qy' ++ y' :: (M.reverse ++ a :: b :: (N ++ y :: Qy.reverse)))
  have hperm : c'.Perm ((y :: a :: M ++ y' :: b :: N) ++ (x :: (Qy' ++ Qy.reverse))) :=
    List.perm_iff_count.2 fun z => by
      simp only [c', List.count_append, List.count_cons, List.count_reverse, List.cons_append]
      omega
  have hXnd : (x :: (Qy' ++ Qy.reverse)).Nodup := by
    refine List.nodup_cons.2 ⟨fun h' => ?_, List.nodup_append.2 ⟨?_, List.nodup_reverse.2 ?_, ?_⟩⟩
    · rcases List.mem_append.1 h' with h' | h'
      · exact (List.nodup_cons.1 hy'.1).1 (List.mem_append_left _ h')
      · exact (List.nodup_cons.1 hy.1).1 (List.mem_append_left _ (List.mem_reverse.1 h'))
    · exact (List.nodup_append.1 (List.nodup_cons.1 hy'.1).2).1
    · exact (List.nodup_append.1 (List.nodup_cons.1 hy.1).2).1
    · intro u hu w hw e
      subst e
      exact hdisj (List.mem_reverse.1 hw) hu
  have hcnd : c'.Nodup := by
    refine hperm.nodup_iff.2 (List.nodup_append.2 ⟨hrnd, hXnd, ?_⟩)
    intro u hu w hw e
    subst e
    have huc := (hmemc u).1 hu
    rcases List.mem_cons.1 hw with rfl | hw
    · exact hx huc
    rcases List.mem_append.1 hw with hw | hw
    · exact hQy'c u hw huc
    · exact hQyc u (List.mem_reverse.1 hw) huc
  refine ⟨c', ⟨hcnd, ?_, ?_⟩, List.mem_cons_self, fun v hv => ?_⟩
  · have := hperm.length_eq
    have hlen : (y :: a :: M ++ y' :: b :: N).length = c.length := by
      rw [← hrot, List.length_rotate]
    simp only [List.length_append] at this hlen
    omega
  · show (c' ++ [x]).IsChain G.Adj
    convert j3 using 1
    simp [c', join]
  · exact hperm.mem_iff.2 (List.mem_append_left _ ((hmemc v).2 hv))

variable [Fintype V]

/-- The key step: under `κ ≥ α`, a cycle missing a vertex is not a longest cycle. -/
lemma exists_longer (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ}
    (h : ∀ (s t : V) (S : Finset V), s ≠ t → s ∉ S → t ∉ S → Separates G {s} {t} S → k ≤ #S)
    (hα : ∀ I : Finset V, (∀ a ∈ I, ∀ b ∈ I, a ≠ b → ¬ G.Adj a b) → #I ≤ k)
    {c : List V} (hc : IsCyc G c) {x : V} (hxc : x ∉ c) :
    ∃ c', IsCyc G c' ∧ c.length < c'.length := by
  by_contra hno
  push Not at hno
  have hbig : ∀ c', IsCyc G c' → x ∈ c' → (∀ v ∈ c, v ∈ c') → False := fun c' hc' hx' hsub =>
    absurd (hno c' hc') (not_le.2 (length_lt_of_subset hc.1 hxc hx' hsub))
  -- a fan from `x` to the cycle
  set Y := c.toFinset
  have hxY : x ∉ Y := fun h' => hxc (List.mem_toFinset.1 h')
  have hYcard : #Y = c.length := List.toFinset_card_of_nodup hc.1
  set r := min k #Y
  have hr : ∀ (s t : V) (S : Finset V), s ≠ t → s ∉ S → t ∉ S → Separates G {s} {t} S →
      r ≤ #S := fun s t S h1 h2 h3 h4 => (min_le_left _ _).trans (h s t S h1 h2 h3 h4)
  obtain ⟨PP, hPPcard, hPP, hPPint⟩ := exists_fan G hr hxY (min_le_right _ _)
  let last : List V → V := fun p => p.getLastD x
  have hlast : ∀ p ∈ PP, ∃ P, p = x :: (P ++ [last p]) ∧ last p ∈ c ∧ last p ∈ p := by
    intro p hp
    obtain ⟨⟨hnd, hch, hne, hpx, hpY⟩, -⟩ := hPP p hp
    have hl : last p = p.getLast hne := by
      simp [last, List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast hne]
    have hlY : last p ∈ Y := hl ▸ hpY
    have hxl : x ≠ last p := fun e => hxY (e ▸ hlY)
    obtain ⟨P, hP⟩ := exists_interior hxl
      ⟨hnd, hch, hne, hpx, by rw [← hl]; exact mem_singleton_self _⟩
    exact ⟨P, hP, List.mem_toFinset.1 hlY, hl ▸ List.getLast_mem hne⟩
  have hEnd : ∀ p ∈ PP, last p ∈ c := fun p hp => by
    obtain ⟨-, -, h', -⟩ := hlast p hp
    exact h'
  have hinj : Set.InjOn last PP := by
    intro p hp p' hp' e
    by_contra hne
    obtain ⟨-, -, hPc, hPm⟩ := hlast p hp
    obtain ⟨-, -, -, hP'm⟩ := hlast p' hp'
    have := hPPint p hp p' hp' hne (last p) hPm (e ▸ hP'm)
    exact hxc (this ▸ hPc)
  have hoff : ∀ (q : List V) (hq : q ∈ PP) (Q : List V) (z : V), q = x :: (Q ++ [z]) →
      ∀ v ∈ Q, v ∉ c := by
    intro q hq Q z hqQ v hv hvc
    obtain ⟨⟨hnd, -⟩, honly⟩ := hPP q hq
    have := honly v (by rw [hqQ]; simp [hv]) (List.mem_toFinset.2 hvc)
    rw [hqQ] at this hnd
    simp only [List.getLast?_cons, List.getLast?_append, Option.some_or, Option.getD_some,
      Option.some.injEq] at this
    rw [← this] at hv
    exact List.disjoint_of_nodup_append (List.nodup_cons.1 hnd).2 hv (List.mem_singleton_self _)
  have hone : ∀ p ∈ PP, ∃ Q, ((x :: (Q ++ [last p])).Nodup ∧
      (x :: (Q ++ [last p])).IsChain G.Adj) ∧ (∀ v ∈ Q, v ∉ c) ∧ ∀ v ∈ Q, v ∈ p := by
    intro p hp
    obtain ⟨Q, hQ, -⟩ := hlast p hp
    have hpQ := (hPP p hp).1
    rw [hQ] at hpQ
    exact ⟨Q, ⟨hpQ.1, hpQ.2.1⟩, hoff p hp Q _ hQ, fun v hv => by rw [hQ]; simp [hv]⟩
  have hdisjQ : ∀ p ∈ PP, ∀ p' ∈ PP, p ≠ p' → ∀ Q Q' : List V, (x :: (Q ++ [last p])).Nodup →
      (∀ v ∈ Q, v ∈ p) → (∀ v ∈ Q', v ∈ p') → Q.Disjoint Q' := by
    intro p hp p' hp' hpp' Q Q' hnd hQ hQ' v hv hv'
    have := hPPint p hp p' hp' hpp' v (hQ v hv) (hQ' v hv')
    rw [this] at hv
    exact (List.nodup_cons.1 hnd).1 (List.mem_append_left _ hv)
  -- successors on the cycle
  have hc2 : 2 ≤ c.length := by have := hc.2.1; omega
  have : Nonempty V := ⟨x⟩
  choose! nxt hnxt using fun a (ha : a ∈ c) => next_exists hc2 ha
  -- no end follows another end
  have hA : ∀ p ∈ PP, ∀ p' ∈ PP, nxt (last p) ≠ last p' := by
    intro p hp p' hp' e
    have hN := hnxt _ (hEnd p hp)
    rw [e] at hN
    have hpp' : p ≠ p' := fun e' => next_ne hc.1 hN (by rw [e'])
    obtain ⟨n, rest, hrot⟩ := hN
    have hrot' : c.rotate n = last p :: [] ++ last p' :: rest := hrot.trans (by simp)
    obtain ⟨Q, hQ, hQc, hQp⟩ := hone p hp
    obtain ⟨Q', hQ', hQ'c, hQ'p⟩ := hone p' hp'
    obtain ⟨c', hc', hxc', hsub⟩ := exists_detour hc hxc hrot' hQ hQ' hQc hQ'c
      (hdisjQ p hp p' hp' hpp' Q Q' hQ.1 hQp hQ'p)
    exact hbig c' hc' hxc' fun v hv => hsub v hv List.not_mem_nil
  -- `x` is not adjacent to the successor of an end
  have hB : ∀ p ∈ PP, ¬ G.Adj x (nxt (last p)) := by
    intro p hp hadj
    have hN := hnxt _ (hEnd p hp)
    have hbc := (next_mem hN).2
    obtain ⟨n, rest, hrot⟩ := hN
    have hrot' : c.rotate n = last p :: [] ++ nxt (last p) :: rest := hrot.trans (by simp)
    obtain ⟨Q, hQ, hQc, -⟩ := hone p hp
    have hxb : x ≠ nxt (last p) := fun e => hxc (e ▸ hbc)
    obtain ⟨c', hc', hxc', hsub⟩ := exists_detour hc hxc hrot' (Qy' := []) hQ
      ⟨by simpa using hxb, by simpa using hadj⟩ hQc (by simp) (by simp)
    exact hbig c' hc' hxc' fun v hv => hsub v hv List.not_mem_nil
  -- the successors of two ends are not adjacent
  have hC : ∀ p ∈ PP, ∀ p' ∈ PP, p ≠ p' → ¬ G.Adj (nxt (last p)) (nxt (last p')) := by
    intro p hp p' hp' hpp' hadj
    obtain ⟨n, R, hrot⟩ := hnxt _ (hEnd p hp)
    have hy'c : last p' ∈ c.rotate n := List.mem_rotate.2 (hEnd p' hp')
    rw [hrot] at hy'c
    have hne1 : last p' ≠ last p := fun e => hpp' (hinj hp hp' e.symm)
    have hne2 : last p' ≠ nxt (last p) := fun e => hA p hp p' hp' e.symm
    have hy'R : last p' ∈ R := by
      rcases List.mem_cons.1 hy'c with e | h1
      · exact absurd e hne1
      rcases List.mem_cons.1 h1 with e | h2
      · exact absurd e hne2
      exact h2
    obtain ⟨M, N, rfl⟩ := List.append_of_mem hy'R
    have hrot2 : c.rotate (n + (M.length + 2)) =
        last p' :: N ++ last p :: nxt (last p) :: M := by
      rw [← List.rotate_rotate, hrot]
      have e1 : last p :: nxt (last p) :: (M ++ last p' :: N) =
          (last p :: nxt (last p) :: M) ++ (last p' :: N) := by simp
      rw [e1, show M.length + 2 = (last p :: nxt (last p) :: M).length by simp,
        List.rotate_append_length_eq]
    rcases N with _ | ⟨b, N⟩
    · have hN' : Next c (last p') (last p) := ⟨_, nxt (last p) :: M, hrot2⟩
      exact hA p' hp' p hp (next_unique_right hc.1 (hnxt _ (hEnd p' hp')) hN')
    · have hb : nxt (last p') = b :=
        next_unique_right hc.1 (hnxt _ (hEnd p' hp')) ⟨_, N ++ last p :: nxt (last p) :: M, hrot2⟩
      rw [hb] at hadj
      have hrot3 : c.rotate n = last p :: nxt (last p) :: M ++ last p' :: b :: N :=
        hrot.trans (by simp)
      obtain ⟨Q, hQ, hQc, hQp⟩ := hone p hp
      obtain ⟨Q', hQ', hQ'c, hQ'p⟩ := hone p' hp'
      obtain ⟨c', hc', hxc', hsub⟩ := exists_reroute hc hxc hrot3 hadj hQ hQ' hQc hQ'c
        (hdisjQ p hp p' hp' hpp' Q Q' hQ.1 hQp hQ'p)
      exact hbig c' hc' hxc' hsub
  -- `x` and the successors of the ends are independent
  set E := PP.image last
  have hEcard : #E = r := by rw [card_image_of_injOn hinj, hPPcard]
  have hnxtinj : Set.InjOn nxt E := by
    intro a ha b hb e
    obtain ⟨p, hp, rfl⟩ := mem_image.1 ha
    obtain ⟨p', hp', rfl⟩ := mem_image.1 hb
    exact next_unique_left hc.1 (hnxt _ (hEnd p hp))
      (by rw [e]; exact hnxt _ (hEnd p' hp'))
  have hmem : ∀ a ∈ E.image nxt, ∃ p ∈ PP, a = nxt (last p) := fun a ha => by
    obtain ⟨y, hy, rfl⟩ := mem_image.1 ha
    obtain ⟨p, hp, rfl⟩ := mem_image.1 hy
    exact ⟨p, hp, rfl⟩
  have hxI : x ∉ E.image nxt := fun h' => by
    obtain ⟨p, hp, e⟩ := hmem x h'
    exact hxc (e ▸ (next_mem (hnxt _ (hEnd p hp))).2)
  have hIcard : #(insert x (E.image nxt)) = r + 1 := by
    rw [card_insert_of_notMem hxI, card_image_of_injOn hnxtinj, hEcard]
  have hle := hα (insert x (E.image nxt)) (by
    intro a ha b hb hab
    rcases mem_insert.1 ha with rfl | ha <;> rcases mem_insert.1 hb with rfl | hb
    · exact absurd rfl hab
    · obtain ⟨p, hp, rfl⟩ := hmem b hb
      exact hB p hp
    · obtain ⟨p, hp, rfl⟩ := hmem a ha
      exact fun h' => hB p hp h'.symm
    · obtain ⟨p, hp, rfl⟩ := hmem a ha
      obtain ⟨p', hp', rfl⟩ := hmem b hb
      exact hC p hp p' hp' (fun e => hab (by rw [e])))
  -- so fewer than `k` ends: every vertex of the cycle is an end, and successors are ends
  have hrY : r = #Y := by
    rcases le_total k #Y with h1 | h1
    · have : r = k := min_eq_left h1
      omega
    · exact min_eq_right h1
  have hEY : E = Y := eq_of_subset_of_card_le (fun e he => by
    obtain ⟨p, hp, rfl⟩ := mem_image.1 he
    exact List.mem_toFinset.2 (hEnd p hp)) (by omega)
  obtain ⟨p, hp⟩ : PP.Nonempty := card_pos.1 (by have := hc.2.1; omega)
  have hE : nxt (last p) ∈ E := hEY ▸ List.mem_toFinset.2 (next_mem (hnxt _ (hEnd p hp))).2
  obtain ⟨p', hp', e⟩ := mem_image.1 hE
  exact hA p hp p' hp' e.symm

end GraphClassics.Menger

open GraphClassics.Menger in
/-- **Chvátal–Erdős (1972)**: a graph on at least 3 vertices whose connectivity is at least its
independence number is Hamiltonian. Here the connectivity hypothesis is "more than `k` vertices,
and no set of fewer than `k` vertices separates two vertices outside it", and the independence
hypothesis is "every independent set has at most `k` vertices". -/
theorem SimpleGraph.isHamiltonian_of_independence_le_connectivity {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ} (hn : 3 ≤ Fintype.card V)
    (hkn : k < Fintype.card V)
    (h : ∀ (s t : V) (S : Finset V), s ≠ t → s ∉ S → t ∉ S → Separates G {s} {t} S → k ≤ #S)
    (hα : ∀ I : Finset V, (∀ a ∈ I, ∀ b ∈ I, a ≠ b → ¬ G.Adj a b) → #I ≤ k) :
    G.IsHamiltonian := by
  rcases Nat.lt_or_ge k 2 with hk | hk
  · -- `α ≤ 1`: the graph is complete, and Ore's condition holds vacuously
    refine G.isHamiltonian_of_ore hn fun u v huv hadj => ?_
    have := hα {u, v} (by
      intro a ha b hb hab
      simp only [mem_insert, mem_singleton] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact absurd rfl hab
      · exact hadj
      · exact fun h' => hadj h'.symm
      · exact absurd rfl hab)
    rw [card_pair huv] at this
    omega
  -- a first cycle, from two internally disjoint paths
  obtain ⟨s, t, hst⟩ : ∃ s t : V, s ≠ t := Fintype.exists_pair_of_one_lt_card (by omega)
  obtain ⟨PP, hPP, hpaths, hint⟩ := exists_internally_disjoint_of_connectivity G hkn h hst
  obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.1 (by omega : 1 < #PP)
  obtain ⟨c₀, hc₀, -⟩ := exists_isCyc_of_paths hst (hpaths p hp) (hpaths q hq) hpq
    (hint p hp q hq hpq)
  -- lengthen it until it passes through every vertex
  have key : ∀ m (c : List V), Fintype.card V - c.length = m → IsCyc G c →
      ∃ c', IsCyc G c' ∧ ∀ v, v ∈ c' := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
    intro c hm hc
    by_cases hall : ∀ v, v ∈ c
    · exact ⟨c, hc, hall⟩
    push Not at hall
    obtain ⟨x, hx⟩ := hall
    obtain ⟨c', hc', hlt⟩ := exists_longer G h hα hc hx
    have := hc'.1.length_le_card
    exact ih _ (by omega) c' rfl hc'
  obtain ⟨c, hc, hall⟩ := key _ c₀ rfl hc₀
  obtain ⟨u, w, hw, hwc⟩ := exists_isCycle_of_isCyc hc
  exact fun _ => ⟨u, w, SimpleGraph.Walk.isHamiltonianCycle_iff_isCycle_and_forall_mem_support.2
    ⟨hw, fun v => hwc v (hall v)⟩⟩

open GraphClassics.Menger in
/-- **Chvátal–Erdős** with Mathlib's independence number `G.indepNum`. -/
theorem SimpleGraph.isHamiltonian_of_indepNum_le_connectivity {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ} (hn : 3 ≤ Fintype.card V)
    (hkn : k < Fintype.card V)
    (h : ∀ (s t : V) (S : Finset V), s ≠ t → s ∉ S → t ∉ S → Separates G {s} {t} S → k ≤ #S)
    (hα : G.indepNum ≤ k) : G.IsHamiltonian :=
  G.isHamiltonian_of_independence_le_connectivity hn hkn h fun _ hI =>
    (SimpleGraph.IsIndepSet.card_le_indepNum fun a ha b hb hab => hI a ha b hb hab).trans hα
