import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fin.Tuple.Basic

/-!
# Ramsey numbers of two matchings

For `n ≥ m ≥ 1`, `R(n K₂, m K₂) = 2n + m - 1`: every red/blue colouring of the edges of `K_N` with
`N ≥ 2n + m - 1` has `n` pairwise disjoint red edges or `m` pairwise disjoint blue edges, and
`K_(2n + m - 2)` has a colouring with neither. This is the two-colour case of the theorem of
Cockayne and Lorimer, "The Ramsey number for stripes", J. Austral. Math. Soc. 19 (1975), 252–256,
as stated in arXiv:1905.08456 (Xu, Yang and Zhang), read 2026-10-14; the 1975 paper itself was not
checked. The case of more than two colours is not proved here.

Red edges are a graph `G` and blue edges its complement `Gᶜ`. `HasMatching G k` says that `G` has
`k` pairwise disjoint edges: `2k` distinct vertices `f i, g i` with `f i` adjacent to `g i`.

* `GraphClassics.MatchingRamsey.upper_bound`
* `GraphClassics.MatchingRamsey.lower_bound`
* `GraphClassics.MatchingRamsey.ramsey`: both together.

## Proof

Induction on `m`, keeping `n ≥ m`. If some vertex `y` has a red edge `yx` and a blue edge `yz`,
remove `x, y, z`: the remaining `2(n - 1) + (m - 1) - 1` vertices contain a red `(n - 1) K₂`, to
which `xy` is added, or a blue `(m - 1) K₂`, to which `yz` is added. Otherwise all edges have one
colour and `N ≥ 2n ≥ 2m`. For the lower bound, colour red the edges inside a set of `2n - 1`
vertices and blue the rest: every blue edge meets the other `m - 1` vertices.
-/

set_option linter.unusedSectionVars false

namespace GraphClassics.MatchingRamsey

open Finset SimpleGraph

variable {V : Type*}

/-- `G` has `k` pairwise disjoint edges `f i — g i` (the `2k` endpoints are distinct). -/
def HasMatching (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ f g : Fin k → V, Function.Injective (Sum.elim f g) ∧ ∀ i, G.Adj (f i) (g i)

/-- `G` has `k` pairwise disjoint edges with all endpoints in `S`. -/
def HasMatchingIn (G : SimpleGraph V) (S : Finset V) (k : ℕ) : Prop :=
  ∃ f g : Fin k → V, Function.Injective (Sum.elim f g) ∧ (∀ i, G.Adj (f i) (g i)) ∧
    ∀ i, f i ∈ S ∧ g i ∈ S

lemma HasMatchingIn.hasMatching {G : SimpleGraph V} {S : Finset V} {k : ℕ}
    (h : HasMatchingIn G S k) : HasMatching G k :=
  let ⟨f, g, hi, ha, _⟩ := h
  ⟨f, g, hi, ha⟩

lemma hasMatchingIn_zero (G : SimpleGraph V) (S : Finset V) : HasMatchingIn G S 0 :=
  ⟨Fin.elim0, Fin.elim0, fun a => by rcases a with a | a <;> exact a.elim0, fun i => i.elim0,
    fun i => i.elim0⟩

/-- Adding an edge `x — y` outside `T` to a matching inside `T`. -/
lemma HasMatchingIn.cons {G : SimpleGraph V} {T S : Finset V} {k : ℕ} (h : HasMatchingIn G T k)
    {x y : V} (hxy : G.Adj x y) (hx : x ∉ T) (hy : y ∉ T) (hxS : x ∈ S) (hyS : y ∈ S)
    (hTS : T ⊆ S) : HasMatchingIn G S (k + 1) := by
  obtain ⟨f, g, hi, ha, hm⟩ := h
  have hne : x ≠ y := hxy.ne
  refine ⟨Fin.cons x f, Fin.cons y g, ?_, ?_, ?_⟩
  · have hf : ∀ i, f i ≠ x := fun i e => hx (e ▸ (hm i).1)
    have hg : ∀ i, g i ≠ x := fun i e => hx (e ▸ (hm i).2)
    have hf' : ∀ i, f i ≠ y := fun i e => hy (e ▸ (hm i).1)
    have hg' : ∀ i, g i ≠ y := fun i e => hy (e ▸ (hm i).2)
    intro a b hab
    rcases a with a | a <;> rcases b with b | b <;>
      cases a using Fin.cases <;> cases b using Fin.cases <;>
      simp only [Sum.elim_inl, Sum.elim_inr, Fin.cons_zero, Fin.cons_succ] at hab
    all_goals first
      | rfl
      | exact absurd hab hne
      | exact absurd hab.symm hne
      | exact absurd hab.symm (hf _)
      | exact absurd hab (hf _)
      | exact absurd hab.symm (hg _)
      | exact absurd hab (hg _)
      | exact absurd hab.symm (hf' _)
      | exact absurd hab (hf' _)
      | exact absurd hab.symm (hg' _)
      | exact absurd hab (hg' _)
      | skip
    all_goals first
      | (have := hi (a₁ := Sum.inl _) (a₂ := Sum.inl _) hab; simp_all)
      | (have := hi (a₁ := Sum.inl _) (a₂ := Sum.inr _) hab; simp_all)
      | (have := hi (a₁ := Sum.inr _) (a₂ := Sum.inl _) hab; simp_all)
      | (have := hi (a₁ := Sum.inr _) (a₂ := Sum.inr _) hab; simp_all)
  · intro i
    cases i using Fin.cases
    · simpa using hxy
    · simpa using ha _
  · intro i
    cases i using Fin.cases
    · simpa using ⟨hxS, hyS⟩
    · simpa using ⟨hTS (hm _).1, hTS (hm _).2⟩

/-- If every two distinct vertices of `S` are adjacent and `2k ≤ #S`, there are `k` disjoint edges
in `S`. -/
lemma hasMatchingIn_of_complete (G : SimpleGraph V) [DecidableEq V] :
    ∀ (k : ℕ) (S : Finset V), (∀ a ∈ S, ∀ b ∈ S, a ≠ b → G.Adj a b) → 2 * k ≤ #S →
      HasMatchingIn G S k
  | 0, S, _, _ => hasMatchingIn_zero G S
  | k + 1, S, hS, hk => by
    obtain ⟨x, hx⟩ : S.Nonempty := card_pos.mp (by omega)
    obtain ⟨y, hy⟩ : (S.erase x).Nonempty := card_pos.mp (by rw [card_erase_of_mem hx]; omega)
    have hyx : y ≠ x := ne_of_mem_erase hy
    have hyS : y ∈ S := mem_of_mem_erase hy
    set T := (S.erase x).erase y
    have hT : #T = #S - 2 := by
      rw [card_erase_of_mem hy, card_erase_of_mem hx]; omega
    have hTS : T ⊆ S := (erase_subset _ _).trans (erase_subset _ _)
    have ih := hasMatchingIn_of_complete G k T
      (fun a ha b hb => hS a (hTS ha) b (hTS hb)) (by omega)
    exact ih.cons (hS x hx y hyS hyx.symm) (fun h => by simp [T] at h)
      (fun h => by simp [T] at h) hx hyS hTS

/-- The inductive statement: for `n ≥ m`, `2n + m - 1` vertices of `S` carry `n` disjoint red edges
or `m` disjoint blue edges. -/
lemma main (G : SimpleGraph V) [DecidableEq V] :
    ∀ (m n : ℕ) (S : Finset V), m ≤ n → 2 * n + m - 1 ≤ #S →
      HasMatchingIn G S n ∨ HasMatchingIn Gᶜ S m
  | 0, n, S, _, _ => Or.inr (hasMatchingIn_zero _ S)
  | m + 1, n, S, hmn, hS => by
    by_cases hred : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → G.Adj a b
    · exact Or.inl (hasMatchingIn_of_complete G n S hred (by omega))
    by_cases hblue : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → Gᶜ.Adj a b
    · exact Or.inr (hasMatchingIn_of_complete Gᶜ (m + 1) S hblue (by omega))
    -- a vertex `y` with a red edge `y x` and a blue edge `y z`
    obtain ⟨x, hx, y, hy, z, hz, hxy, hyz⟩ :
        ∃ x ∈ S, ∃ y ∈ S, ∃ z ∈ S, G.Adj x y ∧ Gᶜ.Adj y z := by
      push Not at hred hblue
      obtain ⟨a, ha, b, hb, hab, hnab⟩ := hred
      obtain ⟨c, hc, d, hd, hcd, hncd⟩ := hblue
      have hcd' : G.Adj c d := by
        by_contra h; exact hncd ⟨hcd, h⟩
      have hab' : Gᶜ.Adj a b := ⟨hab, hnab⟩
      by_cases hca : c = a
      · subst hca; exact ⟨d, hd, c, hc, b, hb, hcd'.symm, hab'⟩
      by_cases hcb : c = b
      · subst hcb; exact ⟨d, hd, c, hc, a, ha, hcd'.symm, hab'.symm⟩
      by_cases hac : G.Adj c a
      · exact ⟨c, hc, a, ha, b, hb, hac, hab'⟩
      · exact ⟨d, hd, c, hc, a, ha, hcd'.symm, ⟨hca, hac⟩⟩
    have hxy' : x ≠ y := hxy.ne
    have hyz' : y ≠ z := hyz.ne
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    set T := ((S.erase x).erase y).erase z
    have hTS : T ⊆ S := ((erase_subset _ _).trans (erase_subset _ _)).trans (erase_subset _ _)
    have hT : #S - 3 ≤ #T := by
      have h1 := pred_card_le_card_erase (s := S) (a := x)
      have h2 := pred_card_le_card_erase (s := S.erase x) (a := y)
      have h3 := pred_card_le_card_erase (s := (S.erase x).erase y) (a := z)
      change _ ≤ #T at h3
      omega
    have hxT : x ∉ T := by simp [T]
    have hyT : y ∉ T := by simp [T]
    have hzT : z ∉ T := by simp [T]
    rcases main G m n' T (by omega) (by omega) with h | h
    · exact Or.inl (h.cons hxy hxT hyT hx hy hTS)
    · exact Or.inr (h.cons hyz hyT hzT hy hz hTS)

/-- **Cockayne–Lorimer, upper bound (two colours)**: for `n ≥ m`, a graph on at least `2n + m - 1`
vertices has `n` disjoint edges or its complement has `m` disjoint edges. -/
theorem upper_bound [Fintype V] [DecidableEq V] (G : SimpleGraph V) {n m : ℕ} (hmn : m ≤ n)
    (hV : 2 * n + m - 1 ≤ Fintype.card V) : HasMatching G n ∨ HasMatching Gᶜ m :=
  (main G m n univ hmn (by rwa [card_univ])).imp HasMatchingIn.hasMatching
    HasMatchingIn.hasMatching

/-- The colouring of the lower bound: red inside the left part. -/
def red (a b : ℕ) : SimpleGraph (Fin a ⊕ Fin b) where
  Adj u v := u ≠ v ∧ u.isLeft ∧ v.isLeft
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- **Cockayne–Lorimer, lower bound (two colours)**: for `n, m ≥ 1`, on `(2n - 1) + (m - 1)`
vertices there is a graph with no `n` disjoint edges whose complement has no `m` disjoint edges. -/
theorem lower_bound {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) :
    ¬ HasMatching (red (2 * n - 1) (m - 1)) n ∧ ¬ HasMatching (red (2 * n - 1) (m - 1))ᶜ m := by
  constructor
  · rintro ⟨f, g, hi, ha⟩
    -- all `2n` endpoints lie in the left part
    let φ : Fin (2 * n - 1) ⊕ Fin (m - 1) → Fin (2 * n - 1) :=
      Sum.elim id (fun _ => ⟨0, by omega⟩)
    have hl : ∀ a, (Sum.elim f g a).isLeft := by
      rintro (i | i)
      · exact (ha i).2.1
      · exact (ha i).2.2
    have hinj : Function.Injective (φ ∘ Sum.elim f g) := by
      intro a b h
      apply hi
      obtain ⟨u, hu⟩ := Sum.isLeft_iff.mp (hl a)
      obtain ⟨v, hv⟩ := Sum.isLeft_iff.mp (hl b)
      simp only [Function.comp_apply, hu, hv, φ, Sum.elim_inl, id] at h
      rw [hu, hv, h]
    have := Fintype.card_le_of_injective _ hinj
    simp only [Fintype.card_sum, Fintype.card_fin] at this
    omega
  · rintro ⟨f, g, hi, ha⟩
    -- each blue edge has an endpoint in the right part
    have hr : ∀ i, (f i).isRight ∨ (g i).isRight := by
      intro i
      have h := ha i
      simp only [compl_adj, red, not_and] at h
      rcases hf : f i with u | u <;> rcases hg : g i with v | v <;> simp_all
    let ψ : Fin m → Fin (m - 1) := fun i =>
      if h : (f i).isRight then (f i).getRight (by simpa using h)
      else (g i).getRight (by simpa using (hr i).resolve_left h)
    have hψ : ∀ i, Sum.inr (ψ i) = f i ∨ Sum.inr (ψ i) = g i := by
      intro i
      simp only [ψ]
      split_ifs with h
      · left; simp
      · right; simp
    have hinj : Function.Injective ψ := by
      intro i j h
      have e : (Sum.inr (ψ i) : Fin (2 * n - 1) ⊕ Fin (m - 1)) = Sum.inr (ψ j) := by rw [h]
      rcases hψ i with hi' | hi' <;> rcases hψ j with hj' | hj' <;> rw [hi', hj'] at e
      · exact Sum.inl_injective (hi (a₁ := Sum.inl i) (a₂ := Sum.inl j) e)
      · exact absurd (hi (a₁ := Sum.inl i) (a₂ := Sum.inr j) e) (by simp)
      · exact absurd (hi (a₁ := Sum.inr i) (a₂ := Sum.inl j) e) (by simp)
      · exact Sum.inr_injective (hi (a₁ := Sum.inr i) (a₂ := Sum.inr j) e)
    have := Fintype.card_le_of_injective _ hinj
    simp only [Fintype.card_fin] at this
    omega

/-- **Cockayne–Lorimer for two colours**: for `n ≥ m ≥ 1`, `R(n K₂, m K₂) = 2n + m - 1`. -/
theorem ramsey {n m : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    (∀ (W : Type) [Fintype W] [DecidableEq W] (G : SimpleGraph W),
      2 * n + m - 1 ≤ Fintype.card W → HasMatching G n ∨ HasMatching Gᶜ m) ∧
    ∃ G : SimpleGraph (Fin (2 * n - 1) ⊕ Fin (m - 1)),
      Fintype.card (Fin (2 * n - 1) ⊕ Fin (m - 1)) = 2 * n + m - 2 ∧
      ¬ HasMatching G n ∧ ¬ HasMatching Gᶜ m := by
  refine ⟨fun W _ _ G hW => upper_bound G hmn hW, red _ _, ?_, lower_bound (by omega) hm⟩
  simp only [Fintype.card_sum, Fintype.card_fin]
  omega

end GraphClassics.MatchingRamsey
