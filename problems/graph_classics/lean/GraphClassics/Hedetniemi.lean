import GraphClassics.OddCycle

/-!
# The tensor product of graphs and the two-colour case of Hedetniemi's conjecture

The tensor (categorical) product `GraphClassics.Hedetniemi.tensor G H` has vertex set `V × W`,
with `(u, v)` adjacent to `(u', v')` when `u ~ u'` in `G` and `v ~ v'` in `H`.

* `GraphClassics.Hedetniemi.colorable_tensor_of_left`, `..._of_right`: a colouring of `G` (or of
  `H`) gives one of the product, through the projection, so `χ(G × H) ≤ min χ(G) χ(H)`
  (`GraphClassics.Hedetniemi.chromaticNumber_tensor_le`).
* `GraphClassics.Hedetniemi.isBipartite_tensor_iff`: the product is bipartite exactly when `G` or
  `H` is.
* `GraphClassics.Hedetniemi.colorable_two_tensor_iff`: the same with `Colorable 2`, i.e.
  `χ(G × H) ≤ 2 ↔ χ(G) ≤ 2 ∨ χ(H) ≤ 2`.
* `GraphClassics.Hedetniemi.control`: `K₂ × K₃` is bipartite although `K₃` is not, so "or" cannot
  be strengthened to "and".

Hedetniemi's conjecture said `χ(G × H) = min χ(G) χ(H)` for all finite graphs; as stated in
Y. Shitov, "Counterexamples to Hedetniemi's conjecture", arXiv:1905.02167v2 (read 2026-10-15), it
is false in general, and it holds for graphs of chromatic number at most four (El-Zahar and Sauer
1985, Shitov's reference [3], not checked here). Only the case `min χ(G) χ(H) ≤ 2` is proved here;
the cases 3 and 4 are not. The definitions and the bound `χ(G × H) ≤ min χ(G) χ(H)` follow Shitov's
introduction.

## Proof

If both `G` and `H` have odd closed walks, of lengths `a` and `b`, run each one round `b` (resp.
`a`) times. Together they trace a closed walk of odd length `a * b` in the product, which no
2-colouring allows. Kőnig's characterisation (`SimpleGraph.isBipartite_iff_forall_even_length`,
in `GraphClassics.OddCycle`) turns "not bipartite" into an odd closed walk.
-/

namespace GraphClassics.Hedetniemi

open SimpleGraph

variable {V W : Type*}

/-- The tensor (categorical) product of `G` and `H`. -/
def tensor (G : SimpleGraph V) (H : SimpleGraph W) : SimpleGraph (V × W) where
  Adj p q := G.Adj p.1 q.1 ∧ H.Adj p.2 q.2
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => G.loopless.irrefl _ h.1⟩

variable {G : SimpleGraph V} {H : SimpleGraph W}

/-- The first projection is a homomorphism. -/
def fstHom : tensor G H →g G := ⟨Prod.fst, fun h => h.1⟩

/-- The second projection is a homomorphism. -/
def sndHom : tensor G H →g H := ⟨Prod.snd, fun h => h.2⟩

theorem colorable_tensor_of_left {n : ℕ} (hG : G.Colorable n) : (tensor G H).Colorable n :=
  hG.of_hom fstHom

theorem colorable_tensor_of_right {n : ℕ} (hH : H.Colorable n) : (tensor G H).Colorable n :=
  hH.of_hom sndHom

theorem chromaticNumber_tensor_le :
    (tensor G H).chromaticNumber ≤ min G.chromaticNumber H.chromaticNumber :=
  le_min (chromaticNumber_mono_of_hom fstHom) (chromaticNumber_mono_of_hom sndHom)

/-- A closed walk run round periodically: vertex `i mod length`. -/
lemma adj_getVert_mod {U : Type*} {K : SimpleGraph U} {u : U} (p : K.Walk u u)
    (hp : 0 < p.length) (i : ℕ) :
    K.Adj (p.getVert (i % p.length)) (p.getVert ((i + 1) % p.length)) := by
  have hi := Nat.mod_lt i hp
  have hs : (i + 1) % p.length = (i % p.length + 1) % p.length := (Nat.mod_add_mod i _ 1).symm
  by_cases h : i % p.length + 1 < p.length
  · rw [hs, Nat.mod_eq_of_lt h]
    exact p.adj_getVert_succ (by omega)
  · have h1 : i % p.length + 1 = p.length := by omega
    rw [hs, h1, Nat.mod_self, Walk.getVert_zero]
    have := p.adj_getVert_succ (i := i % p.length) (by omega)
    rwa [h1, Walk.getVert_length] at this

/-- Lemma of `isBipartite_tensor_iff`: odd closed walks in both factors rule out a 2-colouring of
the product. -/
lemma not_colorable_two_of_odd {u : V} {v : W} (p : G.Walk u u) (q : H.Walk v v)
    (hp : Odd p.length) (hq : Odd q.length) : ¬ (tensor G H).Colorable 2 := by
  rintro ⟨c⟩
  have hp0 : 0 < p.length := hp.pos
  have hq0 : 0 < q.length := hq.pos
  let w : ℕ → V × W := fun i => (p.getVert (i % p.length), q.getVert (i % q.length))
  have hadj : ∀ i, (tensor G H).Adj (w i) (w (i + 1)) := fun i =>
    ⟨adj_getVert_mod p hp0 i, adj_getVert_mod q hq0 i⟩
  have key : ∀ i, (c (w i)).val = ((c (w 0)).val + i) % 2 := by
    intro i
    induction i with
    | zero => have := (c (w 0)).isLt; omega
    | succ i ih =>
      have hne := c.valid (hadj i)
      have h1 := (c (w i)).isLt
      have h2 := (c (w (i + 1))).isLt
      have hne' : (c (w i)).val ≠ (c (w (i + 1))).val := fun h => hne (Fin.ext h)
      omega
  have hodd : Odd (p.length * q.length) := hp.mul hq
  have hw : w (p.length * q.length) = w 0 := by
    simp only [w, Nat.mul_mod_right, Nat.mul_mod_left, Nat.zero_mod]
  have := key (p.length * q.length)
  rw [hw] at this
  obtain ⟨k, hk⟩ := hodd
  have h0 := (c (w 0)).isLt
  omega

/-- **Two-colour case of Hedetniemi's conjecture.** The tensor product `G × H` is bipartite
exactly when `G` or `H` is. -/
theorem isBipartite_tensor_iff : (tensor G H).IsBipartite ↔ G.IsBipartite ∨ H.IsBipartite := by
  refine ⟨fun h => ?_, fun h => h.elim colorable_tensor_of_left colorable_tensor_of_right⟩
  by_contra hn
  push Not at hn
  obtain ⟨hG, hH⟩ := hn
  rw [isBipartite_iff_forall_even_length] at hG hH
  push Not at hG hH
  obtain ⟨u, p, hp⟩ := hG
  obtain ⟨v, q, hq⟩ := hH
  rw [Nat.not_even_iff_odd] at hp hq
  exact not_colorable_two_of_odd p q hp hq h

/-- The same with `Colorable 2`: `χ(G × H) ≤ 2` exactly when `χ(G) ≤ 2` or `χ(H) ≤ 2`. -/
theorem colorable_two_tensor_iff :
    (tensor G H).Colorable 2 ↔ G.Colorable 2 ∨ H.Colorable 2 :=
  isBipartite_tensor_iff

/-- Control: `K₂ × K₃` is bipartite while `K₃` is not, so the right side needs only one factor. -/
theorem control :
    (tensor (⊤ : SimpleGraph (Fin 2)) (⊤ : SimpleGraph (Fin 3))).IsBipartite ∧
      ¬ (⊤ : SimpleGraph (Fin 3)).IsBipartite := by
  refine ⟨isBipartite_tensor_iff.2 (Or.inl ?_), ?_⟩
  · rw [← chromaticNumber_le_two_iff_isBipartite, chromaticNumber_top]
    simp
  · rw [← chromaticNumber_le_two_iff_isBipartite, chromaticNumber_top, Fintype.card_fin]
    exact_mod_cast (show ¬ (3 : ℕ) ≤ 2 by decide)

end GraphClassics.Hedetniemi
