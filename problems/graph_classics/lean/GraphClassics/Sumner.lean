import Mathlib.Combinatorics.SimpleGraph.Matching
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# Sumner's theorem: claw-free graphs have perfect matchings

Sumner (1974) and Las Vergnas (1975): a connected claw-free graph (no induced `K₁,₃`) with an even
number of vertices has a perfect matching (`GraphClassics.Sumner.exists_isPerfectMatching`).

## Proof

Induction on the number of vertices, removing two adjacent vertices whose removal keeps the graph
connected. Fix a root `r` and sort the vertices into distance layers `0, …, D`, so every vertex of
layer `k ≥ 1` has a neighbour in layer `k - 1`; removing vertices of layer `D` never disconnects
the rest. If two vertices of layer `D` are adjacent, remove them. Otherwise take `x` in layer `D`
and a neighbour `y` of `x` in layer `D - 1`. Then `x` is the only neighbour of `y` in layer `D`:
for `D ≥ 2` another one `c`, with a neighbour `p` of `y` in layer `D - 2`, would make
`y; p, x, c` a claw, and for `D = 1` three vertices of layer 1 would make a claw at `r` while two
would make the number of vertices odd. So every other vertex still has a neighbour one layer down
after `x` and `y` are removed.
-/

set_option linter.unusedSectionVars false

open Finset

namespace GraphClassics.Sumner

variable {V : Type*} [DecidableEq V] (G : SimpleGraph V)

/-- `G` is claw-free: among any three neighbours of a vertex, two are adjacent. -/
def ClawFree : Prop :=
  ∀ y a b c : V, G.Adj y a → G.Adj y b → G.Adj y c → a ≠ b → a ≠ c → b ≠ c →
    G.Adj a b ∨ G.Adj a c ∨ G.Adj b c

/-- Adjacency inside `S`. -/
def RelOn (S : Finset V) (a b : V) : Prop := a ∈ S ∧ b ∈ S ∧ G.Adj a b

/-- `S` induces a connected subgraph. -/
def ConnOn (S : Finset V) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, Relation.ReflTransGen (RelOn G S) u v

/-- `f` is a perfect matching of the subgraph induced by `S`. -/
def PMOn (S : Finset V) (f : V → V) : Prop :=
  ∀ v ∈ S, f v ∈ S ∧ G.Adj v (f v) ∧ f (f v) = v

/-- `Reach S r n v`: there is a walk of length `n` inside `S` from `r` to `v`. -/
inductive Reach (S : Finset V) (r : V) : ℕ → V → Prop
  | zero : r ∈ S → Reach S r 0 r
  | step {n : ℕ} {u v : V} : Reach S r n u → G.Adj u v → v ∈ S → Reach S r (n + 1) v

variable {G}

lemma Reach.mem {S : Finset V} {r : V} {n : ℕ} {v : V} (h : Reach G S r n v) : v ∈ S := by
  cases h with
  | zero h => exact h
  | step _ _ h => exact h

lemma reach_of_rtg {S : Finset V} {r v : V} (hr : r ∈ S)
    (h : Relation.ReflTransGen (RelOn G S) r v) : ∃ n, Reach G S r n v := by
  induction h with
  | refl => exact ⟨0, Reach.zero hr⟩
  | tail _ hbc ih =>
    obtain ⟨n, hn⟩ := ih
    exact ⟨n + 1, Reach.step hn hbc.2.2 hbc.2.1⟩

lemma rtg_symm {S : Finset V} {a b : V} (h : Relation.ReflTransGen (RelOn G S) a b) :
    Relation.ReflTransGen (RelOn G S) b a := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact Relation.ReflTransGen.head ⟨hbc.2.1, hbc.1, hbc.2.2.symm⟩ ih

lemma rtg_of_walk [Fintype V] {u v : V} (p : G.Walk u v) :
    Relation.ReflTransGen (RelOn G univ) u v := by
  induction p with
  | nil => exact Relation.ReflTransGen.refl
  | cons h _ ih => exact Relation.ReflTransGen.head ⟨mem_univ _, mem_univ _, h⟩ ih

section Layers

variable {S : Finset V} {r : V} (hS : ∀ v ∈ S, ∃ n, Reach G S r n v)
include hS

open Classical in
/-- The distance from `r` inside `S`. -/
noncomputable def d (v : V) : ℕ := if h : v ∈ S then Nat.find (hS v h) else 0

lemma reach_d {v : V} (hv : v ∈ S) : Reach G S r (d hS v) v := by
  classical
  unfold d
  simp only [hv, ↓reduceDIte]
  exact Nat.find_spec (hS v hv)

lemma d_le {v : V} {n : ℕ} (h : Reach G S r n v) : d hS v ≤ n := by
  classical
  unfold d
  simp only [h.mem, ↓reduceDIte]
  exact Nat.find_min' _ h

lemma d_adj {u v : V} (hu : u ∈ S) (hv : v ∈ S) (huv : G.Adj u v) : d hS v ≤ d hS u + 1 :=
  d_le hS (Reach.step (reach_d hS hu) huv hv)

lemma d_eq_zero {v : V} (hv : v ∈ S) (h0 : d hS v = 0) : v = r := by
  have h := reach_d hS hv
  rw [h0] at h
  cases h with
  | zero _ => rfl

lemma exists_parent {v : V} (hv : v ∈ S) (h0 : d hS v ≠ 0) :
    ∃ u ∈ S, G.Adj u v ∧ d hS u + 1 = d hS v := by
  have h := reach_d hS hv
  obtain ⟨k, hk⟩ : ∃ k, d hS v = k + 1 := ⟨d hS v - 1, by omega⟩
  rw [hk] at h
  cases h with
  | step hu huv _ =>
    refine ⟨_, hu.mem, huv, ?_⟩
    have h1 := d_le hS hu
    have h2 := d_adj hS hu.mem hv huv
    omega

/-- Removing a set `X` keeps `S - X` connected if every vertex left outside layer `0` keeps a
neighbour one layer down. -/
lemma connOn_sdiff (X : Finset V)
    (hdown : ∀ z ∈ S, z ∉ X → d hS z ≠ 0 →
      ∃ w ∈ S, w ∉ X ∧ G.Adj w z ∧ d hS w + 1 = d hS z) :
    ConnOn G (S \ X) := by
  have key : ∀ n, ∀ z ∈ S, z ∉ X → d hS z = n →
      Relation.ReflTransGen (RelOn G (S \ X)) r z := by
    intro n
    induction n with
    | zero =>
      intro z hz _ h0
      rw [d_eq_zero hS hz h0]
    | succ n ih =>
      intro z hz hzX hn
      obtain ⟨w, hw, hwX, hwz, hd⟩ := hdown z hz hzX (by omega)
      exact (ih w hw hwX (by omega)).tail
        ⟨mem_sdiff.2 ⟨hw, hwX⟩, mem_sdiff.2 ⟨hz, hzX⟩, hwz⟩
  intro u hu v hv
  rw [mem_sdiff] at hu hv
  exact (rtg_symm (key _ u hu.1 hu.2 rfl)).trans
    (key _ v hv.1 hv.2 rfl)

end Layers

/-- Adding a matched edge `ab` to a perfect matching of `S - {a, b}`. -/
lemma pmOn_insert {S : Finset V} {a b : V} {f : V → V} (ha : a ∈ S) (hb : b ∈ S)
    (hab : G.Adj a b) (hf : PMOn G (S \ {a, b}) f) :
    PMOn G S (fun v => if v = a then b else if v = b then a else f v) := by
  have hne : a ≠ b := hab.ne
  intro v hv
  by_cases hva : v = a
  · simp only [hva, ↓reduceIte, Ne.symm hne]
    exact ⟨hb, hab, by simp⟩
  by_cases hvb : v = b
  · simp only [hvb, ↓reduceIte, Ne.symm hne]
    exact ⟨ha, hab.symm, by simp⟩
  have hv' : v ∈ S \ {a, b} := by simp [hv, hva, hvb]
  obtain ⟨h1, h2, h3⟩ := hf v hv'
  have hfa : f v ≠ a := fun h => by simp [h] at h1
  have hfb : f v ≠ b := fun h => by simp [h] at h1
  simp only [hva, hvb, hfa, hfb, ↓reduceIte, h3]
  exact ⟨(mem_sdiff.1 h1).1, h2, by simp⟩

/-- Complete graphs are claw-free (the hypothesis is not empty). -/
theorem clawFree_top : ClawFree (⊤ : SimpleGraph V) :=
  fun _ _ _ _ _ _ _ hab _ _ => Or.inl hab

variable (hG : ClawFree G)
include hG

/-- The induction step: a connected claw-free vertex set of even size at least two has two
adjacent vertices whose removal leaves it connected. -/
lemma exists_removable {S : Finset V} (hc : ConnOn G S) (hev : Even #S) (hne : S.Nonempty) :
    ∃ a ∈ S, ∃ b ∈ S, G.Adj a b ∧ ConnOn G (S \ {a, b}) := by
  classical
  obtain ⟨r, hr⟩ := hne
  have hS : ∀ v ∈ S, ∃ n, Reach G S r n v := fun v hv => reach_of_rtg hr (hc r hr v hv)
  obtain ⟨x, hx, hmax⟩ := exists_max_image S (d hS) ⟨r, hr⟩
  set D := d hS x with hD
  have hD0 : D ≠ 0 := by
    intro h0
    have : S = {r} := by
      ext v
      simp only [mem_singleton]
      exact ⟨fun hv => d_eq_zero hS hv (by have := hmax v hv; omega), fun h => h ▸ hr⟩
    rw [this, card_singleton] at hev
    exact Nat.not_even_one hev
  by_cases htop : ∃ c₁ ∈ S, ∃ c₂ ∈ S, d hS c₁ = D ∧ d hS c₂ = D ∧ G.Adj c₁ c₂
  · obtain ⟨c₁, h₁, c₂, h₂, hd₁, hd₂, h12⟩ := htop
    refine ⟨c₁, h₁, c₂, h₂, h12, connOn_sdiff hS _ ?_⟩
    · intro z hz _ hz0
      obtain ⟨w, hw, hwz, hd⟩ := exists_parent hS hz hz0
      refine ⟨w, hw, ?_, hwz, hd⟩
      have := hmax z hz
      simp only [mem_insert, mem_singleton, not_or]
      exact ⟨fun h => by rw [h] at hd; omega, fun h => by rw [h] at hd; omega⟩
  push Not at htop
  obtain ⟨y, hy, hyx, hdy⟩ := exists_parent hS hx hD0
  -- `x` is the only neighbour of `y` in layer `D`
  have honly : ∀ c ∈ S, d hS c = D → G.Adj y c → c = x := by
    intro c hc hdc hyc
    by_contra hcx
    have hxc : ¬ G.Adj x c := htop x hx c hc rfl hdc
    by_cases hy0 : d hS y = 0
    · -- `y = r` and `D = 1`: every other vertex is in layer 1 and adjacent to `r`
      have hyr := d_eq_zero hS hy hy0
      have hlayer : ∀ v ∈ S, v ≠ y → d hS v = D ∧ G.Adj y v := by
        intro v hv hvy
        have hv0 : d hS v ≠ 0 := fun h => hvy ((d_eq_zero hS hv h).trans hyr.symm)
        obtain ⟨u, hu, huv, hd⟩ := exists_parent hS hv hv0
        have := hmax v hv
        have hu0 : d hS u = 0 := by omega
        rw [d_eq_zero hS hu hu0, ← hyr] at huv
        exact ⟨by omega, huv⟩
      have hsub : ({y, x, c} : Finset V) ⊆ S := by
        intro v hv
        simp only [mem_insert, mem_singleton] at hv
        rcases hv with h | h | h <;> rw [h] <;> assumption
      have hyx' : y ≠ x := hyx.ne
      have hyc' : y ≠ c := hyc.ne
      have h3 : #({y, x, c} : Finset V) = 3 := by
        rw [card_insert_of_notMem (by simp [hyx', hyc']),
          card_insert_of_notMem (by simp [Ne.symm hcx]), card_singleton]
      have hlt : #({y, x, c} : Finset V) < #S := by
        rcases (card_le_card hsub).lt_or_eq with h | h
        · exact h
        · rw [← h, h3] at hev
          exact absurd hev (by decide)
      obtain ⟨e, he, heS⟩ := exists_of_ssubset (ssubset_of_subset_of_ne hsub
        (fun h => by rw [h] at hlt; exact lt_irrefl _ hlt))
      simp only [mem_insert, mem_singleton, not_or] at heS
      obtain ⟨hey, hex, hec⟩ := heS
      obtain ⟨hde, hye⟩ := hlayer e he hey
      rcases hG y x c e hyx hyc hye (Ne.symm hcx) (Ne.symm hex) (Ne.symm hec) with h | h | h
      · exact hxc h
      · exact htop x hx e he rfl hde h
      · exact htop c hc e he hdc hde h
    · obtain ⟨p, hp, hpy, hdp⟩ := exists_parent hS hy hy0
      have hpx : ¬ G.Adj p x := fun h => by have := d_adj hS hp hx h; omega
      have hpc : ¬ G.Adj p c := fun h => by have := d_adj hS hp hc h; omega
      have hpx' : p ≠ x := fun h => by rw [h] at hdp; omega
      have hpc' : p ≠ c := fun h => by rw [h] at hdp; omega
      rcases hG y p x c hpy.symm hyx hyc hpx' hpc' (Ne.symm hcx) with h | h | h
      · exact hpx h
      · exact hpc h
      · exact hxc h
  refine ⟨x, hx, y, hy, hyx.symm, ?_⟩
  by_cases hy0 : d hS y = 0
  · -- `D = 1` and `S = {r, x}`
    have hyr := d_eq_zero hS hy hy0
    have hS2 : S \ {x, y} = ∅ := by
      ext v
      simp only [mem_sdiff, mem_insert, mem_singleton, notMem_empty, iff_false, not_and,
        not_or, not_not]
      intro hv hvx
      by_contra hvy
      have hv0 : d hS v ≠ 0 := fun h => hvy ((d_eq_zero hS hv h).trans hyr.symm)
      obtain ⟨u, hu, huv, hd⟩ := exists_parent hS hv hv0
      have := hmax v hv
      have hu0 : d hS u = 0 := by omega
      rw [d_eq_zero hS hu hu0, ← hyr] at huv
      exact hvx (honly v hv (by omega) huv)
    rw [hS2]
    intro u hu
    simp at hu
  · refine connOn_sdiff hS _ ?_
    · intro z hz hzX hz0
      simp only [mem_insert, mem_singleton, not_or] at hzX
      obtain ⟨w, hw, hwz, hd⟩ := exists_parent hS hz hz0
      refine ⟨w, hw, ?_, hwz, hd⟩
      simp only [mem_insert, mem_singleton, not_or]
      refine ⟨fun h => ?_, fun h => ?_⟩
      · rw [h] at hd
        have := hmax z hz
        omega
      · rw [h] at hd hwz
        exact hzX.1 (honly z hz (by omega) hwz)

/-- Connected claw-free vertex sets of even size have perfect matchings. -/
theorem exists_pmOn : ∀ n, ∀ S : Finset V, #S = n → ConnOn G S → Even #S →
    ∃ f, PMOn G S f := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro S hn hc hev
    rcases S.eq_empty_or_nonempty with rfl | hne
    · exact ⟨id, fun v hv => by simp at hv⟩
    obtain ⟨a, ha, b, hb, hab, hc'⟩ := exists_removable hG hc hev hne
    have hsub : ({a, b} : Finset V) ⊆ S := by
      intro v hv
      simp only [mem_insert, mem_singleton] at hv
      rcases hv with h | h <;> rw [h] <;> assumption
    have h2 : #({a, b} : Finset V) = 2 := card_pair hab.ne
    have hcard : #(S \ {a, b}) = #S - 2 := by rw [card_sdiff_of_subset hsub, h2]
    have hS2 : 2 ≤ #S := h2 ▸ card_le_card hsub
    obtain ⟨f, hf⟩ := ih (#S - 2) (by omega) (S \ {a, b}) hcard hc'
      (by rw [hcard]; exact (Nat.even_sub hS2).2 (iff_of_true hev even_two))
    exact ⟨_, pmOn_insert ha hb hab hf⟩

/-- **Sumner's theorem** (Sumner 1974, Las Vergnas 1975): a connected claw-free finite graph with
an even number of vertices has a perfect matching. -/
theorem exists_isPerfectMatching [Fintype V] (hconn : G.Connected) (hev : Even (Fintype.card V)) :
    ∃ M : G.Subgraph, M.IsPerfectMatching := by
  have hc : ConnOn G univ := by
    intro u _ v _
    obtain ⟨p⟩ := hconn.preconnected u v
    exact rtg_of_walk p
  obtain ⟨f, hf⟩ := exists_pmOn hG _ univ rfl hc (by rwa [card_univ])
  refine ⟨{ verts := Set.univ
            Adj := fun v w => G.Adj v w ∧ w = f v
            adj_sub := fun h => h.1
            edge_vert := fun _ => Set.mem_univ _
            symm := ⟨fun v w h => ⟨h.1.symm, by rw [h.2, (hf v (mem_univ v)).2.2]⟩⟩ }, ?_⟩
  rw [SimpleGraph.Subgraph.isPerfectMatching_iff]
  intro v
  exact ⟨f v, ⟨(hf v (mem_univ v)).2.1, rfl⟩, fun w hw => hw.2⟩

end GraphClassics.Sumner
