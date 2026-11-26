import GraphClassics.ThetaPaths
import GraphClassics.ErdosGallaiCycle

/-!
# A long cycle with a chord in a bipartite graph of large minimum degree

A bipartite graph of minimum degree at least `k ≥ 3` contains a cycle with at least `2k` vertices
together with a chord, that is a copy of `thetaGraph n r` with `2k ≤ n`, `2 ≤ r ≤ n - 2`
(`GraphClassics.ThetaSubgraph.exists_theta_hom`). This is the second ingredient of the
Bondy–Simonovits theorem on even cycles in Verstraëte's proof (2000). Combined with the path lemma of
`ThetaPaths`, every colouring of the vertices of that copy with both colours either colours every
edge of the copy properly or gives paths of every length `1 ≤ ℓ < n` in the graph between vertices
of different colours (`GraphClassics.ThetaSubgraph.exists_theta_paths`).

## Proof

Take a longest path `x 0, …, x m`. Every neighbour of `x m` lies on it, at positions `i < m` with
`m - i` odd since the colours alternate along the path. There are at least `k` such positions, all of
one parity; let `i₁ < j` be the two smallest. The cycle `x i₁, …, x m` has `m - i₁ + 1 ≥ 2k`
vertices, and `x m x j` is a chord of it.
-/

set_option linter.unusedSectionVars false

namespace GraphClassics.ThetaSubgraph

open Finset SimpleGraph GraphClassics.Ore GraphClassics.LongCycle GraphClassics.ErdosGallaiCycle
  GraphClassics.ThetaPaths

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Colours alternate along an index path of a properly two-coloured graph. -/
lemma colour_parity {G : SimpleGraph V} {χ : V → Bool} (hbip : ∀ x y, G.Adj x y → χ x ≠ χ y)
    {x : ℕ → V} {m : ℕ} (hP : IsIdxPath G x m) :
    ∀ i ≤ m, χ (x i) = (χ (x 0) ^^ decide (i % 2 = 1)) := by
  intro i
  induction i with
  | zero => intro _; simp
  | succ i ih =>
    intro hi
    have h1 := hbip _ _ (hP.2 i (by omega))
    rw [ih (by omega)] at h1
    generalize χ (x 0) = a at h1 ⊢
    generalize χ (x (i + 1)) = b at h1 ⊢
    rcases Nat.mod_two_eq_zero_or_one i with hmod | hmod
    · rw [hmod] at h1
      rw [show (i + 1) % 2 = 1 by omega]
      cases a <;> cases b <;> simp_all
    · rw [hmod] at h1
      rw [show (i + 1) % 2 = 0 by omega]
      cases a <;> cases b <;> simp_all

/-- On an index path of a properly two-coloured graph, two vertices have the same colour exactly
when their positions have the same parity. -/
lemma colour_eq_iff {G : SimpleGraph V} {χ : V → Bool} (hbip : ∀ x y, G.Adj x y → χ x ≠ χ y)
    {x : ℕ → V} {m : ℕ} (hP : IsIdxPath G x m) {i j : ℕ} (hi : i ≤ m) (hj : j ≤ m) :
    χ (x i) = χ (x j) ↔ i % 2 = j % 2 := by
  rw [colour_parity hbip hP i hi, colour_parity hbip hP j hj]
  generalize χ (x 0) = a
  rcases Nat.mod_two_eq_zero_or_one i with h | h <;>
    rcases Nat.mod_two_eq_zero_or_one j with h' | h' <;> rw [h, h'] <;> cases a <;> decide

/-- **A long cycle with a chord** (Bondy–Simonovits 1974; Verstraëte 2000). A bipartite graph of
minimum degree at least `k ≥ 3` contains a copy of the cycle `ℤ / n` with the chord `{0, r}`, with
`2k ≤ n` and `2 ≤ r ≤ n - 2`. -/
theorem exists_theta_hom (G : SimpleGraph V) [DecidableRel G.Adj] (χ : V → Bool)
    (hbip : ∀ x y, G.Adj x y → χ x ≠ χ y) (k : ℕ) (hk : 3 ≤ k) (hdeg : ∀ v, k ≤ G.degree v)
    [Nonempty V] :
    ∃ n r : ℕ, 2 * k ≤ n ∧ 2 ≤ r ∧ r + 2 ≤ n ∧
      ∃ f : thetaGraph n r →g G, Function.Injective f := by
  obtain ⟨v⟩ := ‹Nonempty V›
  obtain ⟨w, hw⟩ : ∃ w, G.Adj v w := by
    have h := hdeg v
    rw [← card_neighborFinset_eq_degree] at h
    have h0 : 0 < (G.neighborFinset v).card := by omega
    obtain ⟨w, hw⟩ := Finset.card_pos.mp h0
    exact ⟨w, by simpa using hw⟩
  obtain ⟨l, hl, hl2, hmax⟩ := exists_longest hw
  have hne : l ≠ [] := by
    rintro rfl
    simp at hl2
  have hP := isIdxPath_of_list hl hne v
  set m := l.length - 1 with hm
  set x : ℕ → V := fun i => l.getD i v with hx
  have hlast : l.getLast hne = x m := by
    rw [List.getLast_eq_getElem, hx, hm]
    dsimp only
    rw [List.getD_eq_getElem _ _ (by omega)]
  have hS : ∀ y, G.Adj (x m) y → ∃ i < m, x i = y := by
    intro y hy
    have hy' := mem_of_adj_last hl hmax hne (hlast ▸ hy)
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hy'
    have hxi : x i = l[i] := by
      rw [hx]
      dsimp only
      rw [List.getD_eq_getElem _ _ hi]
    refine ⟨i, ?_, hxi⟩
    have : i ≠ m := by
      rintro rfl
      rw [← hxi] at hy
      exact G.loopless.irrefl _ hy
    omega
  let S : Finset ℕ := (range m).filter (fun i => G.Adj (x m) (x i))
  have hmemS : ∀ i, i ∈ S ↔ i < m ∧ G.Adj (x m) (x i) := fun i => by simp [S]
  have hSc : k ≤ S.card := by
    have hsub : G.neighborFinset (x m) ⊆ S.image x := by
      intro y hy
      rw [mem_neighborFinset] at hy
      obtain ⟨i, hi, rfl⟩ := hS y hy
      exact mem_image_of_mem _ ((hmemS i).mpr ⟨hi, hy⟩)
    calc k ≤ G.degree (x m) := hdeg _
      _ = (G.neighborFinset (x m)).card := (card_neighborFinset_eq_degree _ _).symm
      _ ≤ (S.image x).card := card_le_card hsub
      _ ≤ S.card := card_image_le
  have hSpar : ∀ i ∈ S, i % 2 ≠ m % 2 := fun i hi h => by
    obtain ⟨him, hadj⟩ := (hmemS i).mp hi
    exact hbip _ _ hadj ((colour_eq_iff hbip hP le_rfl him.le).mpr h.symm)
  have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
  set i₁ := S.min' hSne with hi₁
  have hi₁S : i₁ ∈ S := S.min'_mem hSne
  have hS2 : (S.erase i₁).Nonempty := by
    apply Finset.card_pos.mp
    rw [card_erase_of_mem hi₁S]
    omega
  set j := (S.erase i₁).min' hS2 with hj
  have hjS' : j ∈ S.erase i₁ := (S.erase i₁).min'_mem hS2
  have hjS : j ∈ S := mem_of_mem_erase hjS'
  have hij : i₁ < j := lt_of_le_of_ne (S.min'_le j hjS) (ne_of_mem_erase hjS').symm
  have hS3 : ((S.erase i₁).erase j).Nonempty := by
    apply Finset.card_pos.mp
    rw [card_erase_of_mem hjS', card_erase_of_mem hi₁S]
    omega
  obtain ⟨z, hz⟩ := hS3
  have hzS' : z ∈ S.erase i₁ := mem_of_mem_erase hz
  have hjz : j < z := lt_of_le_of_ne ((S.erase i₁).min'_le z hzS') (ne_of_mem_erase hz).symm
  have hzm : z < m := ((hmemS z).mp (mem_of_mem_erase hzS')).1
  have hi₁m := ((hmemS i₁).mp hi₁S)
  have hjm := ((hmemS j).mp hjS)
  have hpar := hSpar i₁ hi₁S
  -- every position in `S` is `i₁ + 2 t` with `i₁ + 2 t < m`
  have hcount : S.card ≤ (m - 1 - i₁) / 2 + 1 := by
    have hsub : S ⊆ (range ((m - 1 - i₁) / 2 + 1)).image (fun t => i₁ + 2 * t) := by
      intro i hi
      have hle : i₁ ≤ i := S.min'_le i hi
      have hp := hSpar i hi
      have him := ((hmemS i).mp hi).1
      rw [mem_image]
      exact ⟨(i - i₁) / 2, mem_range.mpr (by omega), by omega⟩
    exact (card_le_card hsub).trans (card_image_le.trans (card_range _).le)
  set n := m - i₁ + 1 with hn
  set r := m - j with hr
  have : NeZero n := ⟨by omega⟩
  have hedge : ∀ a : ZMod n, a.val + 1 < n →
      G.Adj (x (m - a.val)) (x (m - (a.val + 1))) := by
    intro a ha
    have h := hP.2 (m - (a.val + 1)) (by omega)
    rw [show m - (a.val + 1) + 1 = m - a.val by omega] at h
    exact h.symm
  have hsucc : ∀ a b : ZMod n, b = a + 1 → G.Adj (x (m - a.val)) (x (m - b.val)) := by
    intro a b e
    have ha := ZMod.val_lt a
    rw [e, ZMod.val_add, ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (show 1 < n by omega)]
    by_cases h : a.val + 1 < n
    · rw [Nat.mod_eq_of_lt h]
      exact hedge a h
    · rw [show a.val + 1 = n by omega, Nat.mod_self, Nat.sub_zero,
        show m - a.val = i₁ by omega]
      exact hi₁m.2.symm
  have hchord : G.Adj (x (m - (0 : ZMod n).val)) (x (m - (r : ZMod n).val)) := by
    rw [ZMod.val_zero, ZMod.val_natCast, Nat.mod_eq_of_lt (show r < n by omega), Nat.sub_zero,
      show m - r = j by omega]
    exact hjm.2
  refine ⟨n, r, by omega, by omega, by omega,
    { toFun := fun a => x (m - a.val)
      map_rel' := fun {a b} hab => ?_ }, ?_⟩
  · rw [thetaGraph, fromRel_adj] at hab
    obtain ⟨-, (e | ⟨e1, e2⟩) | (e | ⟨e1, e2⟩)⟩ := hab
    · exact hsucc a b e
    · subst e1 e2
      exact hchord
    · exact (hsucc b a e).symm
    · subst e1 e2
      exact hchord.symm
  · intro a b h
    have ha := ZMod.val_lt a
    have hb := ZMod.val_lt b
    have := hP.1 _ (by omega) _ (by omega) h
    exact ZMod.val_injective n (by omega)

/-- Paths of a copy of a graph are paths of the host graph, with the same length. -/
lemma map_path {W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} (f : H →g G)
    (hf : Function.Injective f) {a b : W} (p : H.Walk a b) (hp : p.IsPath) :
    (p.map f).IsPath ∧ (p.map f).length = p.length :=
  ⟨Walk.IsPath.map hf hp, Walk.length_map _ _⟩

/-- **Paths of every length between two colour classes** (Bondy–Simonovits 1974; Verstraëte 2000).
A bipartite graph `G` of minimum degree at least `k ≥ 3` contains a copy `f` of a cycle with a chord
on `n ≥ 2k` vertices such that, for every colouring `ψ` of the vertices of the copy that uses both
colours, either every edge of the copy joins the two colours, or for every `1 ≤ ℓ < n` some path of
`G` of length `ℓ` joins `f x` and `f y` with `ψ x ≠ ψ y`. -/
theorem exists_theta_paths (G : SimpleGraph V) [DecidableRel G.Adj] (χ : V → Bool)
    (hbip : ∀ x y, G.Adj x y → χ x ≠ χ y) (k : ℕ) (hk : 3 ≤ k) (hdeg : ∀ v, k ≤ G.degree v)
    [Nonempty V] :
    ∃ n r : ℕ, ∃ _ : NeZero n, 2 * k ≤ n ∧ 2 ≤ r ∧ r + 2 ≤ n ∧
      ∃ f : thetaGraph n r →g G, Function.Injective f ∧
        ∀ ψ : ZMod n → Bool, (∃ v, ψ v = true) → (∃ v, ψ v = false) →
          (∀ x y, (thetaGraph n r).Adj x y → ψ x ≠ ψ y) ∨
            ∀ ℓ, 1 ≤ ℓ → ℓ < n → ∃ x y, ∃ p : G.Walk (f x) (f y),
              p.IsPath ∧ p.length = ℓ ∧ ψ x ≠ ψ y := by
  obtain ⟨n, r, hkn, hr2, hrn, f, hf⟩ := exists_theta_hom G χ hbip k hk hdeg
  have : NeZero n := ⟨by omega⟩
  refine ⟨n, r, inferInstance, hkn, hr2, hrn, f, hf, fun ψ hA hB => ?_⟩
  rcases exists_path_or_bipartite n r hr2 hrn ψ hA hB with h | h
  · exact Or.inl h
  · refine Or.inr fun ℓ h1 h2 => ?_
    obtain ⟨x, y, p, hp, hpl, hxy⟩ := h ℓ h1 h2
    obtain ⟨hq, hql⟩ := map_path f hf p hp
    exact ⟨x, y, p.map f, hq, hql.trans hpl, hxy⟩

end GraphClassics.ThetaSubgraph
