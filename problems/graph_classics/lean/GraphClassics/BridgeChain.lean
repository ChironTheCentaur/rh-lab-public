import GraphClassics.LongCycleGap

/-!
# A cycle through both end-neighbourhoods of a path, from a chain of bridges

Let `x 0, …, x m` be a path in a finite graph. Suppose every neighbour of `x 0` on the path lies at
or before position `a`, with `x 0 ~ x a`, and every neighbour of `x m` lies at or after position
`b`, with `x m ~ x b`, where `0 < a ≤ b < m`. Suppose also that no inner vertex `x w` (`0 < w < m`)
cuts the path: some *bridge* runs from a position before `w` to a position after it, either an
edge `x s ~ x t` or a route through vertices off the path. Then some cycle contains `x 0`, `x m` and
every neighbour of `x 0` and of `x m` on the path; it has at least
`#{i | x 0 ~ x i} + #{j | x m ~ x j} + 1` edges:
`GraphClassics.LongCycle.exists_isCycle_card_add_card_lt_length_of_bridges`.

This is the 2-connected case of the longest-path argument behind Dirac's theorem on long cycles
(1952) and the Erdős–Gallai cycle theorem (1959): Bondy's chain of bridges.

## Proof

Build a path `π` from `x u` to `x w` (`u < w`, `u ≤ b`) that contains `x 0` and all neighbours of
`x 0`, uses path vertices only at positions `≤ u` or `= w`, and uses off-path vertices only from
bridges that start before `u`; and such that every bridge starting before `u` ends at or before
`w`.

* Start: take a bridge from `s < a` to the furthest possible `t`; with `i` the first neighbour of
  `x 0` after `s`, the path `x a, …, x i, x 0, …, x s, (bridge), x t` works with `u = a`, `w = t`.
* Step, while `w ≤ b`: take a bridge from before `w` to the furthest `t > w`. It starts at some
  `s ≥ u` (bridges from before `u` end by `w`), and its off-path vertices are new (one shared with
  an earlier bridge would join a start before `u` to `t > w`). Then `π` reversed, then
  `x (u + 1), …, x s`, the bridge, and `x t` is the new path, with `u, w` replaced by `w, t`.
* Close, once `w > b`: with `j` the last neighbour of `x m` before `w`, the cycle is `π`, then
  `x (w + 1), …, x m`, then `x j, x (j - 1), …, x (u + 1)`.
-/

set_option linter.unusedSectionVars false

namespace GraphClassics.LongCycle

open Finset SimpleGraph GraphClassics.Ore

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- `v` is not on the path `x 0, …, x m`. -/
def OffP (x : ℕ → V) (m : ℕ) (v : V) : Prop := ∀ i ≤ m, x i ≠ v

/-- The edges of `G` between vertices off the path. -/
def offG (G : SimpleGraph V) (x : ℕ → V) (m : ℕ) : SimpleGraph V where
  Adj y z := G.Adj y z ∧ OffP x m y ∧ OffP x m z
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h => G.loopless.irrefl _ h.1⟩

/-- The off-path vertex `v` hangs from `x s`: it is reached from `x s` through off-path vertices. -/
def Hangs (G : SimpleGraph V) (x : ℕ → V) (m s : ℕ) (v : V) : Prop :=
  ∃ y, G.Adj (x s) y ∧ OffP x m y ∧ (offG G x m).Reachable y v

/-- A bridge from `x s` to `x t`: an edge, or a route through off-path vertices. -/
def Bridge (G : SimpleGraph V) (x : ℕ → V) (m s t : ℕ) : Prop :=
  G.Adj (x s) (x t) ∨ ∃ z, Hangs G x m s z ∧ G.Adj z (x t)

lemma offP_of_reachable {x : ℕ → V} {m : ℕ} {y v : V} (hy : OffP x m y)
    (h : (offG G x m).Reachable y v) : OffP x m v := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => exact hy
  | cons h _ ih => exact ih h.2.2

lemma Hangs.offP {x : ℕ → V} {m s : ℕ} {v : V} (h : Hangs G x m s v) : OffP x m v := by
  obtain ⟨y, -, hy, hr⟩ := h
  exact offP_of_reachable hy hr

/-- A bridge gives a list of off-path vertices hanging from `x s` that extends a path ending at
`x s` to one ending at `x t`. Each of its vertices still reaches `x t` off the path. -/
lemma Bridge.exists_list {x : ℕ → V} {m s t : ℕ} (hst : Bridge G x m s t) (htm : t ≤ m) :
    ∃ Q : List V, (∀ v ∈ Q, Hangs G x m s v ∧ ∃ z, (offG G x m).Reachable v z ∧ G.Adj z (x t)) ∧
      ∀ (c : V) (l : List V), PathL G c (x s) l → (∀ v ∈ l, v ∉ Q) → x t ∉ l →
        PathL G c (x t) (l ++ (Q ++ [x t])) := by
  rcases hst with h | ⟨z, ⟨y, hy, hyO, hr⟩, hz⟩
  · refine ⟨[], by simp, fun c l hl _ ht => ?_⟩
    simpa using hl.append (PathL.single (x t)) h (fun v hv e => ht (by simp at e; exact e ▸ hv))
  obtain ⟨p⟩ := hr
  let q := p.bypass
  have hq : q.IsPath := p.bypass_isPath
  have hQ : PathL G y z q.support := by
    refine ⟨⟨hq.support_nodup, (q.isChain_adj_support).imp fun _ _ h => h.1⟩, ?_, ?_⟩
    · rw [List.head?_eq_some_head q.support_ne_nil, Walk.head_support]
    · rw [List.getLast?_eq_some_getLast q.support_ne_nil, Walk.getLast_support]
  have hmem : ∀ v ∈ q.support, (offG G x m).Reachable y v ∧ (offG G x m).Reachable v z :=
    fun v hv => ⟨⟨q.takeUntil v hv⟩, ⟨q.dropUntil v hv⟩⟩
  refine ⟨q.support, fun v hv => ⟨⟨y, hy, hyO, (hmem v hv).1⟩, z, (hmem v hv).2, hz⟩,
    fun c l hl hdisj ht => ?_⟩
  have hzO : OffP x m z := offP_of_reachable hyO (hmem z (hQ.mem_right)).1
  rw [← List.append_assoc]
  refine (hl.append hQ hy hdisj).append (PathL.single (x t)) hz (fun v hv e => ?_)
  rw [List.mem_singleton] at e
  subst e
  rcases List.mem_append.mp hv with hv | hv
  · exact ht hv
  · exact offP_of_reachable hyO (hmem _ hv).1 t htm rfl

lemma Hangs.trans {x : ℕ → V} {m s : ℕ} {v v' : V} (h : Hangs G x m s v)
    (h' : (offG G x m).Reachable v v') : Hangs G x m s v' := by
  obtain ⟨y, hy, hyO, hr⟩ := h
  exact ⟨y, hy, hyO, hr.trans h'⟩

/-- A furthest-reaching bridge over `w`. -/
lemma exists_max_bridge {x : ℕ → V} {m w : ℕ}
    (h : ∃ s t, s < w ∧ w < t ∧ t ≤ m ∧ Bridge G x m s t) :
    ∃ s t, s < w ∧ w < t ∧ t ≤ m ∧ Bridge G x m s t ∧
      ∀ s' t', s' < w → t' ≤ m → Bridge G x m s' t' → t' ≤ t := by
  classical
  let P : ℕ → Prop := fun t => ∃ s < w, w < t ∧ Bridge G x m s t
  obtain ⟨s₀, t₀, hs₀, ht₀, ht₀m, hb₀⟩ := h
  have hP₀ : P t₀ := ⟨s₀, hs₀, ht₀, hb₀⟩
  obtain ⟨s, hs, ht, hb⟩ : P (Nat.findGreatest P m) := Nat.findGreatest_spec ht₀m hP₀
  refine ⟨s, _, hs, ht, Nat.findGreatest_le m, hb, fun s' t' hs' ht' hb' => ?_⟩
  by_cases hw : t' ≤ w
  · omega
  · exact Nat.le_findGreatest ht' ⟨s', hs', by omega, hb'⟩

/-- The invariant of the bridge chain: a path `π` from `x u` to `x w`. -/
structure Inv (G : SimpleGraph V) (x : ℕ → V) (m b u w : ℕ) (π : List V) : Prop where
  lt : u < w
  le : w ≤ m
  ub : u ≤ b
  path : PathL G (x u) (x w) π
  verts : ∀ v ∈ π, (∃ s < u, Hangs G x m s v) ∨ ∃ i, (i ≤ u ∨ i = w) ∧ x i = v
  zero : x 0 ∈ π
  cov : ∀ i ≤ m, G.Adj (x 0) (x i) → x i ∈ π
  max : ∀ s t, s < u → t ≤ m → Bridge G x m s t → t ≤ w

lemma Inv.not_mem {x : ℕ → V} {m b u w : ℕ} {π : List V} (hP : IsIdxPath G x m)
    (h : Inv G x m b u w π) {i : ℕ} (hi : i ≤ m) (hr : u < i ∧ i < w ∨ w < i) : x i ∉ π := by
  intro hv
  rcases h.verts _ hv with ⟨s, -, hs⟩ | ⟨i', hi', e⟩
  · exact hs.offP i hi rfl
  · have := hP.1 i' (by have := h.lt; have := h.le; omega) i hi e
    have := h.lt
    omega

lemma Inv.hangs {x : ℕ → V} {m b u w : ℕ} {π : List V} (h : Inv G x m b u w π) {v : V}
    (hv : v ∈ π) (hO : OffP x m v) : ∃ s < u, Hangs G x m s v := by
  rcases h.verts v hv with h' | ⟨i, hi, rfl⟩
  · exact h'
  · exact absurd rfl (hO i (by have := h.lt; have := h.le; omega))

/-- The first path of the chain. -/
lemma inv_init {x : ℕ → V} {m a b : ℕ} (hP : IsIdxPath G x m) (hab : a ≤ b) (hbm : b < m)
    (hA : ∀ i ≤ m, G.Adj (x 0) (x i) → i ≤ a) (hxa : G.Adj (x 0) (x a))
    (h2 : ∃ s t, s < a ∧ a < t ∧ t ≤ m ∧ Bridge G x m s t) : ∃ w π, Inv G x m b a w π := by
  classical
  obtain ⟨s, t, hs, ht, htm, hbr, hmax⟩ := exists_max_bridge h2
  -- the first neighbour of `x 0` after `s`
  let Pi : ℕ → Prop := fun i => s < i ∧ G.Adj (x 0) (x i)
  have hPi : ∃ i, Pi i := ⟨a, hs, hxa⟩
  obtain ⟨hsi, hxi⟩ := Nat.find_spec hPi
  have hia : Nat.find hPi ≤ a := Nat.find_min' hPi ⟨hs, hxa⟩
  have hfirst : ∀ i', s < i' → i' < Nat.find hPi → ¬ G.Adj (x 0) (x i') :=
    fun i' h1 h2 h3 => Nat.find_min hPi h2 ⟨h1, h3⟩
  set i := Nat.find hPi
  have L1 := (pathL_seg hP hia (by omega)).reverse
  have L2 := pathL_seg hP (Nat.zero_le s) (by omega : s ≤ m)
  have L12 := L1.append L2 hxi.symm (fun v hv hv' => by
    obtain ⟨p, hp, hp', rfl⟩ := mem_seg.mp (List.mem_reverse.mp hv)
    obtain ⟨q, -, hq, e⟩ := mem_seg.mp hv'
    have := hP.1 q (by omega) p (by omega) e
    omega)
  obtain ⟨Q, hQ, hext⟩ := hbr.exists_list htm
  have hon : ∀ v ∈ (seg x i (a + 1 - i)).reverse ++ seg x 0 (s + 1 - 0), ∃ p ≤ a, x p = v := by
    intro v hv
    rcases List.mem_append.mp hv with hv | hv
    · obtain ⟨p, -, hp, rfl⟩ := mem_seg.mp (List.mem_reverse.mp hv)
      exact ⟨p, by omega, rfl⟩
    · obtain ⟨p, -, hp, rfl⟩ := mem_seg.mp hv
      exact ⟨p, by omega, rfl⟩
  have hpath := hext _ _ L12 (fun v hv hvQ => by
      obtain ⟨p, hp, rfl⟩ := hon v hv
      exact (hQ _ hvQ).1.offP p (by omega) rfl)
    (fun hv => by
      obtain ⟨p, hp, e⟩ := hon _ hv
      have := hP.1 p (by omega) t htm e
      omega)
  refine ⟨t, _, ⟨ht, htm, hab, hpath, fun v hv => ?_, ?_, fun i' hi' hx => ?_, ?_⟩⟩
  · rcases List.mem_append.mp hv with hv | hv
    · obtain ⟨p, hp, rfl⟩ := hon v hv
      exact Or.inr ⟨p, Or.inl hp, rfl⟩
    · rcases List.mem_append.mp hv with hv | hv
      · exact Or.inl ⟨s, hs, (hQ v hv).1⟩
      · rw [List.mem_singleton] at hv
        exact Or.inr ⟨t, Or.inr rfl, hv.symm⟩
  · exact List.mem_append_left _ (List.mem_append_right _ (mem_seg.mpr ⟨0, le_rfl, by omega, rfl⟩))
  · have := hA i' hi' hx
    refine List.mem_append_left _ ?_
    by_cases h : i' ≤ s
    · exact List.mem_append_right _ (mem_seg.mpr ⟨i', by omega, by omega, rfl⟩)
    · have : i ≤ i' := by
        by_contra h'
        exact hfirst i' (by omega) (by omega) hx
      exact List.mem_append_left _ (List.mem_reverse.mpr (mem_seg.mpr ⟨i', this, by omega, rfl⟩))
  · exact hmax

/-- One link of the chain. -/
lemma inv_step {x : ℕ → V} {m b u w : ℕ} {π : List V} (hP : IsIdxPath G x m)
    (hinv : Inv G x m b u w π) (hwb : w ≤ b)
    (h2 : ∃ s t, s < w ∧ w < t ∧ t ≤ m ∧ Bridge G x m s t) :
    ∃ t π', w < t ∧ Inv G x m b w t π' := by
  obtain ⟨s, t, hs, ht, htm, hbr, hmax⟩ := exists_max_bridge h2
  have hus : u ≤ s := by
    by_contra h
    have := hinv.max s t (by omega) htm hbr
    omega
  have hwm := hinv.le
  have R := hinv.path.reverse.append_seg hP hus (by omega) (fun i h1 h2 hv =>
    hinv.not_mem hP (by omega) (Or.inl ⟨h1, by omega⟩) (List.mem_reverse.mp hv))
  obtain ⟨Q, hQ, hext⟩ := hbr.exists_list htm
  have hpath := hext _ _ R (fun v hv hvQ => by
      obtain ⟨hvs, z, hvz, hzt⟩ := hQ v hvQ
      rcases List.mem_append.mp hv with hv | hv
      · obtain ⟨s'', hs'', hh⟩ := hinv.hangs (List.mem_reverse.mp hv) hvs.offP
        have := hinv.max s'' t hs'' htm (Or.inr ⟨z, hh.trans hvz, hzt⟩)
        omega
      · obtain ⟨p, -, hp, rfl⟩ := mem_seg.mp hv
        exact hvs.offP p (by omega) rfl)
    (fun hv => by
      rcases List.mem_append.mp hv with hv | hv
      · exact hinv.not_mem hP htm (Or.inr ht) (List.mem_reverse.mp hv)
      · obtain ⟨p, -, hp, e⟩ := mem_seg.mp hv
        have := hP.1 p (by omega) t htm e
        omega)
  refine ⟨t, _, ht, ⟨ht, htm, hwb, hpath, fun v hv => ?_, ?_, fun i hi hx => ?_, hmax⟩⟩
  · rcases List.mem_append.mp hv with hv | hv
    · rcases List.mem_append.mp hv with hv | hv
      · rcases hinv.verts v (List.mem_reverse.mp hv) with ⟨s'', hs'', hh⟩ | ⟨i, hi, e⟩
        · exact Or.inl ⟨s'', by omega, hh⟩
        · exact Or.inr ⟨i, Or.inl (by have := hinv.lt; omega), e⟩
      · obtain ⟨p, -, hp, rfl⟩ := mem_seg.mp hv
        exact Or.inr ⟨p, Or.inl (by omega), rfl⟩
    · rcases List.mem_append.mp hv with hv | hv
      · exact Or.inl ⟨s, hs, (hQ v hv).1⟩
      · rw [List.mem_singleton] at hv
        exact Or.inr ⟨t, Or.inr rfl, hv.symm⟩
  · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_reverse.mpr hinv.zero))
  · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_reverse.mpr (hinv.cov i hi hx)))

/-- Closing the chain once it has passed `b`. -/
lemma inv_close {x : ℕ → V} {m b u w : ℕ} {π : List V} (hP : IsIdxPath G x m)
    (hB : ∀ j ≤ m, G.Adj (x m) (x j) → b ≤ j) (hxb : G.Adj (x m) (x b))
    (hinv : Inv G x m b u w π) (hbw : b < w) :
    ∃ c, IsCycleList G c ∧ (∀ v ∈ π, v ∈ c) ∧ x m ∈ c ∧
      ∀ j ≤ m, G.Adj (x m) (x j) → x j ∈ c := by
  classical
  have hlt := hinv.lt
  have hwm := hinv.le
  have hub := hinv.ub
  let Pj : ℕ → Prop := fun j => u ≤ j ∧ G.Adj (x m) (x j)
  have hPb : Pj b := ⟨hub, hxb⟩
  have hbj : b ≤ Nat.findGreatest Pj (w - 1) := Nat.le_findGreatest (by omega) hPb
  obtain ⟨huj, hxj⟩ : Pj (Nat.findGreatest Pj (w - 1)) := Nat.findGreatest_spec (by omega) hPb
  have hjw : Nat.findGreatest Pj (w - 1) ≤ w - 1 := Nat.findGreatest_le _
  have hgreat : ∀ j', Nat.findGreatest Pj (w - 1) < j' → j' ≤ w - 1 → ¬ Pj j' :=
    fun j' h1 h2 => Nat.findGreatest_is_greatest h1 h2
  set j := Nat.findGreatest Pj (w - 1)
  have π2 := hinv.path.append_seg hP (u := w) (s := m) hwm le_rfl (fun i h1 h2 =>
    hinv.not_mem hP h2 (Or.inr h1))
  have hm2 : x m ∈ π ++ seg x (w + 1) (m - w) := by
    rcases hwm.eq_or_lt with h | h
    · exact List.mem_append_left _ (h ▸ hinv.path.mem_right)
    · exact List.mem_append_right _ (mem_seg.mpr ⟨m, by omega, by omega, rfl⟩)
  have hmemB : ∀ j' ≤ m, G.Adj (x m) (x j') → j' = u ∨ (u < j' ∧ j' ≤ j) ∨
      x j' ∈ π ++ seg x (w + 1) (m - w) := by
    intro j' hj' hx
    have hbj' := hB j' hj' hx
    have hj'm : j' ≠ m := by rintro rfl; exact G.loopless.irrefl _ hx
    rcases lt_trichotomy j' w with h | rfl | h
    · rcases (show u ≤ j' by omega).eq_or_lt with h' | h'
      · exact Or.inl h'.symm
      · refine Or.inr (Or.inl ⟨h', ?_⟩)
        by_contra h''
        exact hgreat j' (by omega) (by omega) ⟨by omega, hx⟩
    · exact Or.inr (Or.inr (List.mem_append_left _ hinv.path.mem_right))
    · exact Or.inr (Or.inr (List.mem_append_right _ (mem_seg.mpr ⟨j', by omega, by omega, rfl⟩)))
  by_cases hju : j = u
  · refine ⟨_, π2.isCycleList (hju ▸ hxj), fun v hv => List.mem_append_left _ hv, hm2,
      fun j' hj' hx => ?_⟩
    rcases hmemB j' hj' hx with rfl | h | h
    · exact List.mem_append_left _ hinv.path.mem_left
    · omega
    · exact h
  · have L3 := (pathL_seg hP (s := u + 1) (t := j) (by omega) (by omega)).reverse
    have hc := π2.append L3 hxj (fun v hv hv' => by
      obtain ⟨p, hp, hp', rfl⟩ := mem_seg.mp (List.mem_reverse.mp hv')
      rcases List.mem_append.mp hv with hv | hv
      · exact hinv.not_mem hP (by omega) (Or.inl ⟨by omega, by omega⟩) hv
      · obtain ⟨q, hq, hq', e⟩ := mem_seg.mp hv
        have := hP.1 q (by omega) p (by omega) e
        omega)
    refine ⟨_, hc.isCycleList (hP.2 u (by omega)).symm,
      fun v hv => List.mem_append_left _ (List.mem_append_left _ hv),
      List.mem_append_left _ hm2, fun j' hj' hx => ?_⟩
    rcases hmemB j' hj' hx with rfl | h | h
    · exact List.mem_append_left _ (List.mem_append_left _ hinv.path.mem_left)
    · exact List.mem_append_right _ (List.mem_reverse.mpr (mem_seg.mpr ⟨j', by omega, by omega, rfl⟩))
    · exact List.mem_append_left _ h

/-- The bridge chain gives a cycle through `x 0`, `x m` and all their neighbours on the path. -/
lemma exists_cycleList_of_bridges {x : ℕ → V} {m a b : ℕ} (hP : IsIdxPath G x m) (ha0 : 0 < a)
    (hab : a ≤ b) (hbm : b < m)
    (hA : ∀ i ≤ m, G.Adj (x 0) (x i) → i ≤ a) (hxa : G.Adj (x 0) (x a))
    (hB : ∀ j ≤ m, G.Adj (x m) (x j) → b ≤ j) (hxb : G.Adj (x m) (x b))
    (h2 : ∀ w, 0 < w → w < m → ∃ s t, s < w ∧ w < t ∧ t ≤ m ∧ Bridge G x m s t) :
    ∃ c, IsCycleList G c ∧ x 0 ∈ c ∧ x m ∈ c ∧ (∀ i ≤ m, G.Adj (x 0) (x i) → x i ∈ c) ∧
      ∀ j ≤ m, G.Adj (x m) (x j) → x j ∈ c := by
  obtain ⟨w₀, π₀, hinv₀⟩ := inv_init hP hab hbm hA hxa (h2 a ha0 (by omega))
  suffices key : ∀ n u w π, m - w = n → Inv G x m b u w π →
      ∃ c, IsCycleList G c ∧ x 0 ∈ c ∧ x m ∈ c ∧ (∀ i ≤ m, G.Adj (x 0) (x i) → x i ∈ c) ∧
        ∀ j ≤ m, G.Adj (x m) (x j) → x j ∈ c from key _ _ _ _ rfl hinv₀
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro u w π hn hinv
  by_cases hbw : b < w
  · obtain ⟨c, hc, hπ, hm, hBc⟩ := inv_close hP hB hxb hinv hbw
    exact ⟨c, hc, hπ _ hinv.zero, hm, fun i hi hx => hπ _ (hinv.cov i hi hx), hBc⟩
  · have := hinv.lt
    obtain ⟨t, π', hwt, hinv'⟩ := inv_step hP hinv (by omega) (h2 w (by omega) (by omega))
    exact ih (m - t) (by have := hinv'.le; omega) w t π' rfl hinv'

/-- Counting the cycle of `exists_cycleList_of_bridges`. -/
lemma exists_cycleList_card_of_bridges {x : ℕ → V} {m a b : ℕ} (hP : IsIdxPath G x m)
    (ha0 : 0 < a) (hab : a ≤ b) (hbm : b < m)
    (hA : ∀ i ≤ m, G.Adj (x 0) (x i) → i ≤ a) (hxa : G.Adj (x 0) (x a))
    (hB : ∀ j ≤ m, G.Adj (x m) (x j) → b ≤ j) (hxb : G.Adj (x m) (x b))
    (h2 : ∀ w, 0 < w → w < m → ∃ s t, s < w ∧ w < t ∧ t ≤ m ∧ Bridge G x m s t) :
    ∃ c, IsCycleList G c ∧ 3 ≤ c.length ∧ #(nbrL G x m) + #(nbrR G x m) + 1 ≤ c.length := by
  classical
  obtain ⟨c, hc, h0, hm, hAc, hBc⟩ := exists_cycleList_of_bridges hP ha0 hab hbm hA hxa hB hxb h2
  set A := nbrL G x m
  set B := nbrR G x m
  set S : Finset ℕ := insert 0 (insert m (A ∪ B))
  have hSm : ∀ i ∈ S, i ≤ m := by
    intro i hi
    simp only [S, A, B, nbrL, nbrR, mem_insert, mem_union, mem_filter, mem_range] at hi
    omega
  have hcard : #S ≤ c.length := by
    rw [← List.toFinset_card_of_nodup hc.1.1, ← card_image_of_injOn (f := x)
      (fun i hi j hj e => hP.1 i (hSm i hi) j (hSm j hj) e)]
    refine card_le_card fun v hv => ?_
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hv
    rw [List.mem_toFinset]
    simp only [S, A, B, nbrL, nbrR, mem_insert, mem_union, mem_filter, mem_range] at hi
    rcases hi with rfl | rfl | ⟨hi, hx⟩ | ⟨hi, hx⟩
    · exact h0
    · exact hm
    · exact hAc i (by omega) hx
    · exact hBc i (by omega) hx
  have hm0 : (0 : ℕ) ∉ insert m (A ∪ B) := by
    simp only [A, B, nbrL, nbrR, mem_insert, mem_union, mem_filter, mem_range, not_or]
    refine ⟨by omega, fun h => G.loopless.irrefl _ h.2, fun h => ?_⟩
    have := hB 0 (by omega) h.2
    omega
  have hmm : m ∉ A ∪ B := by
    simp only [A, B, nbrL, nbrR, mem_union, mem_filter, mem_range, not_or]
    refine ⟨fun h => ?_, fun h => G.loopless.irrefl _ h.2⟩
    have := hA m le_rfl h.2
    omega
  have hAB : #(A ∩ B) ≤ 1 := by
    refine (card_le_card (s := A ∩ B) (t := {a}) fun k hk => ?_).trans (by simp)
    simp only [A, B, nbrL, nbrR, mem_inter, mem_filter, mem_range] at hk
    have := hA k (by omega) hk.1.2
    have := hB k (by omega) hk.2.2
    rw [mem_singleton]
    omega
  have hApos : 0 < #A := card_pos.mpr ⟨a, by simp [A, nbrL]; exact ⟨by omega, hxa⟩⟩
  have hBpos : 0 < #B := card_pos.mpr ⟨b, by simp [B, nbrR]; exact ⟨by omega, hxb⟩⟩
  have h1 := card_union_add_card_inter A B
  have h2 : #S = #(A ∪ B) + 2 := by
    rw [card_insert_of_notMem hm0, card_insert_of_notMem hmm]
  exact ⟨c, hc, by omega, by omega⟩

/-- A vertex left of `x w` in the sense of the bridge chain. -/
def Left (G : SimpleGraph V) (x : ℕ → V) (m w : ℕ) (v : V) : Prop :=
  (∃ i < w, x i = v) ∨ ∃ s < w, Hangs G x m s v

/-- If no bridge passes over `x w`, the vertices left of `x w` are closed under adjacency
away from `x w`. -/
lemma Left.of_adj {x : ℕ → V} {m w : ℕ} (hw : w ≤ m)
    (hno : ∀ s t, s < w → w < t → t ≤ m → ¬ Bridge G x m s t) {v v' : V}
    (hv : Left G x m w v) (hadj : G.Adj v v') (hv' : v' ≠ x w) : Left G x m w v' := by
  classical
  by_cases hO : OffP x m v'
  · rcases hv with ⟨i, hi, rfl⟩ | ⟨s, hs, hh⟩
    · exact Or.inr ⟨i, hi, v', hadj, hO, Reachable.refl _⟩
    · refine Or.inr ⟨s, hs, hh.trans ?_⟩
      exact Adj.reachable ⟨hadj, hh.offP, hO⟩
  · simp only [OffP, not_forall, not_not] at hO
    obtain ⟨j, hj, rfl⟩ := hO
    rcases lt_trichotomy j w with h | rfl | h
    · exact Or.inl ⟨j, h, rfl⟩
    · exact absurd rfl hv'
    · exfalso
      rcases hv with ⟨i, hi, rfl⟩ | ⟨s, hs, hh⟩
      · exact hno i j hi h hj (Or.inl hadj)
      · exact hno s j hs h hj (Or.inr ⟨_, hh, hadj⟩)

/-- A walk from `x 0` to `x m` avoiding `x w` gives a bridge over `x w`. -/
lemma exists_bridge_of_walk {x : ℕ → V} {m w : ℕ} (hP : IsIdxPath G x m) (hw0 : 0 < w)
    (hwm : w < m) (p : G.Walk (x 0) (x m)) (hp : x w ∉ p.support) :
    ∃ s t, s < w ∧ w < t ∧ t ≤ m ∧ Bridge G x m s t := by
  by_contra hno
  have hno' : ∀ s t, s < w → w < t → t ≤ m → ¬ Bridge G x m s t :=
    fun s t h1 h2 h3 h4 => hno ⟨s, t, h1, h2, h3, h4⟩
  have key : ∀ {v z : V} (q : G.Walk v z), Left G x m w v → x w ∉ q.support → Left G x m w z := by
    intro v z q
    induction q with
    | nil => exact fun h _ => h
    | cons h q ih =>
      intro hv hq
      rw [Walk.support_cons, List.mem_cons, not_or] at hq
      exact ih (Left.of_adj hwm.le hno' hv h (fun e => hq.2 (e ▸ q.start_mem_support))) hq.2
  rcases key p (Or.inl ⟨0, hw0, rfl⟩) hp with ⟨i, hi, e⟩ | ⟨s, -, hh⟩
  · have := hP.1 i (by omega) m le_rfl e
    omega
  · exact hh.offP m le_rfl rfl

end GraphClassics.LongCycle

open GraphClassics.LongCycle GraphClassics.Ore Finset in
/-- **Bridge chain** (the 2-connected step of Dirac's and Erdős–Gallai's long-cycle theorems).
Let `x 0, …, x m` be a path whose first vertex has all its path neighbours at positions `≤ a`
(with `x 0 ~ x a`) and whose last vertex has all its path neighbours at positions `≥ b` (with
`x m ~ x b`), where `0 < a ≤ b < m`. If no inner vertex `x w` separates `x 0` from `x m`, some cycle
has more than `#{i | x 0 ~ x i} + #{j | x m ~ x j}` edges. -/
theorem GraphClassics.LongCycle.exists_isCycle_card_add_card_lt_length_of_bridges {V : Type*}
    [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (x : ℕ → V) (m a b : ℕ)
    (hinj : ∀ i ≤ m, ∀ j ≤ m, x i = x j → i = j) (hadj : ∀ i < m, G.Adj (x i) (x (i + 1)))
    (ha0 : 0 < a) (hab : a ≤ b) (hbm : b < m)
    (hA : ∀ i ≤ m, G.Adj (x 0) (x i) → i ≤ a) (hxa : G.Adj (x 0) (x a))
    (hB : ∀ j ≤ m, G.Adj (x m) (x j) → b ≤ j) (hxb : G.Adj (x m) (x b))
    (hsep : ∀ w, 0 < w → w < m → ∃ p : G.Walk (x 0) (x m), x w ∉ p.support) :
    ∃ u, ∃ p : G.Walk u u, p.IsCycle ∧
      #{i ∈ range (m + 1) | G.Adj (x 0) (x i)} +
        #{j ∈ range (m + 1) | G.Adj (x m) (x j)} < p.length := by
  have hP : IsIdxPath G x m := ⟨hinj, hadj⟩
  obtain ⟨c, hc, h3, hlen⟩ := exists_cycleList_card_of_bridges hP ha0 hab hbm hA hxa hB hxb
    fun w h0 hw => by
      obtain ⟨p, hp⟩ := hsep w h0 hw
      exact exists_bridge_of_walk hP h0 hw p hp
  obtain ⟨u, p, hp, hplen⟩ := GraphClassics.DiracCycle.exists_isCycle_of_cycleList hc h3
  exact ⟨u, p, hp, by rw [hplen]; exact hlen⟩
