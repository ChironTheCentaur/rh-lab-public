import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# Hamiltonian graphs are 1-tough

If `G` is Hamiltonian, then deleting any nonempty set `S` of vertices leaves at most `|S|`
connected components (Chvátal 1973): `SimpleGraph.card_connectedComponent_le_of_isHamiltonian`.

## Proof

Number the vertices along a Hamiltonian cycle. Send each component `C` of `G - S` to the first
vertex of `S` met when walking forward along the cycle from a vertex of `C`. The stretch walked
lies outside `S` and is connected, so the vertex just before that `S`-vertex on the cycle is
in `C`. Distinct components therefore go to distinct vertices of `S`.
-/

open Finset

namespace GraphClassics.Toughness

variable {V : Type*} {G : SimpleGraph V}

/-- The counting step, for a Hamiltonian cycle given as a periodic sequence `g`. -/
lemma card_le {n : ℕ} (hn : 0 < n) (g : ℕ → V) (hadj : ∀ t, G.Adj (g t) (g (t + 1)))
    (hper : ∀ t, g t = g (t % n)) (hinj : ∀ a b, a < n → b < n → g a = g b → a = b)
    (hcov : ∀ v, ∃ t < n, g t = v) (S : Finset V) (hS : S.Nonempty) :
    Nat.card (G.induce ((S : Set V)ᶜ)).ConnectedComponent ≤ #S := by
  classical
  set H := G.induce ((S : Set V)ᶜ)
  have hex : ∀ i < n, ∃ d, g (i + d) ∈ S := by
    intro i hi
    obtain ⟨s, hs⟩ := hS
    obtain ⟨t, ht, rfl⟩ := hcov s
    by_cases hti : i ≤ t
    · exact ⟨t - i, by rwa [Nat.add_sub_cancel' hti]⟩
    · refine ⟨t + n - i, ?_⟩
      rw [show i + (t + n - i) = t + n by omega, hper, Nat.add_mod_right, ← hper]
      exact hs
  have key : ∀ C : H.ConnectedComponent, ∃ m, 1 ≤ m ∧ g m ∈ S ∧
      ∃ h : g (m - 1) ∉ S, C = H.connectedComponentMk ⟨g (m - 1), h⟩ := by
    intro C
    obtain ⟨x, rfl⟩ := C.exists_rep
    obtain ⟨i, hin, hi⟩ := hcov x.1
    have hd := Nat.find_spec (hex i hin)
    have hmin : ∀ e < Nat.find (hex i hin), g (i + e) ∉ S := fun e he =>
      Nat.find_min (hex i hin) he
    generalize Nat.find (hex i hin) = d at hd hmin
    have hd0 : d ≠ 0 := by
      rintro rfl
      exact x.2 (by simpa [hi] using hd)
    -- the stretch `g i, …, g (i + e)` stays in the component of `x`
    have hreach : ∀ e (he : e < d), H.Reachable x ⟨g (i + e), hmin e he⟩ := by
      intro e
      induction e with
      | zero =>
        intro he
        convert SimpleGraph.Reachable.refl (G := H) x using 1
        exact Subtype.ext (by simp [hi])
      | succ e ih =>
        intro he
        refine (ih (by omega)).trans (SimpleGraph.Adj.reachable ?_)
        simpa [H, ← Nat.add_assoc] using hadj (i + e)
    have hpred : g (i + d - 1) ∉ S := by
      have := hmin (d - 1) (by omega)
      rwa [← Nat.add_sub_assoc (Nat.one_le_iff_ne_zero.2 hd0)] at this
    refine ⟨i + d, by omega, hd, hpred, ?_⟩
    show H.connectedComponentMk x = _
    rw [SimpleGraph.ConnectedComponent.eq]
    convert hreach (d - 1) (by omega) using 2
    rw [Nat.add_sub_assoc (Nat.one_le_iff_ne_zero.2 hd0)]
  choose m hm1 hmS hmP hmC using key
  have hφ : Function.Injective (fun C => (⟨g (m C), hmS C⟩ : S)) := by
    intro C D hCD
    have heq : g (m C) = g (m D) := congrArg Subtype.val hCD
    rw [hper (m C), hper (m D)] at heq
    have hmod := hinj _ _ (Nat.mod_lt _ hn) (Nat.mod_lt _ hn) heq
    have hmod' : (m C - 1) % n = (m D - 1) % n := by
      have h1 : (m C - 1 + 1) % n = (m D - 1 + 1) % n := by
        rwa [Nat.sub_add_cancel (hm1 C), Nat.sub_add_cancel (hm1 D)]
      exact Nat.ModEq.add_right_cancel' 1 h1
    have hp : g (m C - 1) = g (m D - 1) := by rw [hper, hmod', ← hper]
    rw [hmC C, hmC D]
    congr 1
    exact Subtype.ext hp
  calc Nat.card H.ConnectedComponent ≤ Nat.card S := Nat.card_le_card_of_injective _ hφ
    _ = #S := by rw [Nat.card_eq_fintype_card, Fintype.card_coe]

end GraphClassics.Toughness

/-- **Hamiltonian graphs are 1-tough** (Chvátal 1973). Deleting a nonempty vertex set `S` from
a Hamiltonian graph leaves at most `|S|` connected components. -/
theorem SimpleGraph.card_connectedComponent_le_of_isHamiltonian {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} (hG : G.IsHamiltonian) (S : Finset V)
    (hS : S.Nonempty) : Nat.card (G.induce ((S : Set V)ᶜ)).ConnectedComponent ≤ #S := by
  classical
  by_cases h1 : Fintype.card V = 1
  · have hSu : S = univ := eq_univ_of_card S (by
      have := card_pos.2 hS
      have := card_le_univ S
      omega)
    have : IsEmpty (G.induce ((S : Set V)ᶜ)).ConnectedComponent := by
      refine ⟨fun C => ?_⟩
      obtain ⟨x, -⟩ := C.exists_rep
      exact x.2 (by simp [hSu])
    rw [Nat.card_of_isEmpty]
    exact Nat.zero_le _
  obtain ⟨a, p, hp⟩ := hG h1
  have hlen := hp.length_eq
  have hn : 0 < p.length := by
    have := hp.isCycle.three_le_length
    omega
  refine GraphClassics.Toughness.card_le hn (fun t => p.getVert (t % p.length)) (fun t => ?_)
    (fun t => by simp only [Nat.mod_mod]) (fun a b ha hb hab => ?_) (fun v => ?_) S hS
  · have hr := Nat.mod_lt t hn
    rw [Nat.add_mod]
    by_cases hlt : t % p.length + 1 < p.length
    · rw [Nat.mod_eq_of_lt (show 1 < p.length by omega), Nat.mod_eq_of_lt hlt]
      exact p.adj_getVert_succ hr
    · have he : t % p.length + 1 = p.length := by omega
      rw [Nat.mod_eq_of_lt (show 1 < p.length by omega), he, Nat.mod_self]
      have := p.adj_getVert_succ (show t % p.length < p.length from hr)
      rw [he, p.getVert_length] at this
      rwa [p.getVert_zero]
  · simp only [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hab
    exact hp.isCycle.getVert_injOn' (by simp only [Set.mem_ofPred_eq]; omega)
      (by simp only [Set.mem_ofPred_eq]; omega) hab
  · obtain ⟨k, hk, hkl⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.1 (hp.mem_support v)
    refine ⟨k % p.length, Nat.mod_lt _ hn, ?_⟩
    simp only [Nat.mod_mod]
    rcases hkl.lt_or_eq with hkl | hkl
    · rwa [Nat.mod_eq_of_lt hkl]
    · rw [hkl, Nat.mod_self, p.getVert_zero, ← p.getVert_length, ← hkl, hk]
