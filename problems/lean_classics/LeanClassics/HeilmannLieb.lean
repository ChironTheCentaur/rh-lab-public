import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.BigOperators.Field

/-!
# The Heilmann–Lieb theorem: matching polynomials are real-rooted

Map node `rh:analog:lee-yang`, second clause (Heilmann–Lieb 1972). For a finite simple graph `G`, the matching
polynomial `μ(G, x) = ∑_k (-1)^k m_k x^{n - 2k}` (`m_k` = number of `k`-edge matchings) has only real zeros.

Here `μ` is defined on vertex sets `S` by the vertex-deletion recursion (Heilmann–Lieb; Godsil, *Algebraic
Combinatorics*, Thm 1.1 of ch. 1)
`μ(∅) = 1`, `μ(S) = x μ(S - a) - ∑_{u ∈ S - a, u ~ a} μ(S - a - u)`,
taken at the least vertex `a` of `S`. `mu_rec` shows the same recursion holds at EVERY vertex of `S`
(two-step expansion; the double sums are swapped), which is what makes `μ(S)` independent of the order.

The proof is Heilmann–Lieb's ratio argument: for `Im x > 0`, every ratio `μ(S)/μ(S - v)` has positive imaginary part,
because it equals `x - ∑_u 1 / (μ(S - v)/μ(S - v - u))` and `-1/z` has positive imaginary part when `z` does.

* `mu_rec`: the deletion recursion at any vertex;
* `mu_ne_zero_of_im_pos`, `im_ratio_pos`: `μ(S, x) ≠ 0` and `Im (μ(S)/μ(S - v)) > 0` for `Im x > 0`;
* `mu_conj`: `μ(S, conj x) = conj μ(S, x)`;
* `heilmannLieb`: every zero of `μ(S, ·)` is real; `heilmannLieb_univ` for the whole graph.

Not covered: that the recursion's solution equals the matching sum `∑_k (-1)^k m_k x^{n-2k}` (the standard
identity, Godsil Thm 1.1; not proved here), and the weighted / multivariate forms.
-/

open Complex Finset

namespace LeanClassics.HeilmannLieb

variable {V : Type*} [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The matching polynomial of the induced subgraph `G[S]`, evaluated at `x`, by deletion of the least vertex. -/
noncomputable def mu (S : Finset V) (x : ℂ) : ℂ :=
  if h : S.Nonempty then
    x * mu (S.erase (S.min' h)) x -
      ∑ u ∈ ((S.erase (S.min' h)).attach.filter (fun u => G.Adj (S.min' h) u.1)),
        mu ((S.erase (S.min' h)).erase u.1) x
  else 1
termination_by S.card
decreasing_by
  · exact Finset.card_erase_lt_of_mem (S.min'_mem h)
  · calc ((S.erase (S.min' h)).erase u.1).card < (S.erase (S.min' h)).card :=
          Finset.card_erase_lt_of_mem u.2
      _ < S.card := Finset.card_erase_lt_of_mem (S.min'_mem h)

variable {G}

/-- The neighbours of `a` inside `T`. -/
abbrev nbr (G : SimpleGraph V) [DecidableRel G.Adj] (a : V) (T : Finset V) : Finset V := T.filter (G.Adj a)

lemma mu_empty (x : ℂ) : mu G ∅ x = 1 := by
  rw [mu]; simp

/-- The defining recursion, at the least vertex. -/
lemma mu_min (S : Finset V) (h : S.Nonempty) (x : ℂ) :
    mu G S x = x * mu G (S.erase (S.min' h)) x -
      ∑ u ∈ nbr G (S.min' h) (S.erase (S.min' h)), mu G ((S.erase (S.min' h)).erase u) x := by
  rw [mu, dif_pos h]
  congr 1
  rw [nbr, Finset.sum_filter, Finset.sum_filter]
  exact Finset.sum_attach (S.erase (S.min' h))
    (fun u => if G.Adj (S.min' h) u then mu G ((S.erase (S.min' h)).erase u) x else 0)

/-- Split off one element from a sum. -/
lemma sum_split {T : Finset V} (b : V) (f : V → ℂ) :
    ∑ u ∈ T, f u = (if b ∈ T then f b else 0) + ∑ u ∈ T.erase b, f u := by
  split_ifs with hb
  · exact (Finset.add_sum_erase T f hb).symm
  · rw [Finset.erase_eq_of_notMem hb, zero_add]

/-- **The deletion recursion at every vertex.** -/
theorem mu_rec (S : Finset V) {v : V} (hv : v ∈ S) (x : ℂ) :
    mu G S x = x * mu G (S.erase v) x - ∑ u ∈ nbr G v (S.erase v), mu G ((S.erase v).erase u) x := by
  suffices H : ∀ n (S : Finset V), S.card = n → ∀ v ∈ S, mu G S x =
      x * mu G (S.erase v) x - ∑ u ∈ nbr G v (S.erase v), mu G ((S.erase v).erase u) x from H _ S rfl v hv
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro S hS v hv
  have hne : S.Nonempty := ⟨v, hv⟩
  set a := S.min' hne with ha
  by_cases hva : v = a
  · subst hva; exact mu_min S hne x
  have haS : a ∈ S := S.min'_mem hne
  -- the inductive hypothesis, on sets of smaller card
  have IH : ∀ T : Finset V, T.card < n → ∀ w ∈ T, mu G T x =
      x * mu G (T.erase w) x - ∑ u ∈ nbr G w (T.erase w), mu G ((T.erase w).erase u) x :=
    fun T hT w hw => ih T.card hT T rfl w hw
  have hcS : ∀ b ∈ S, (S.erase b).card < n := fun b hb => hS ▸ Finset.card_erase_lt_of_mem hb
  have hvSa : v ∈ S.erase a := Finset.mem_erase.2 ⟨hva, hv⟩
  have haSv : a ∈ S.erase v := Finset.mem_erase.2 ⟨Ne.symm hva, haS⟩
  set W := (S.erase a).erase v with hW
  have hW' : (S.erase v).erase a = W := Finset.erase_right_comm
  -- one side, expanded twice: at b, then at c (b, c ∈ {a, v}, b ≠ c)
  have expand : ∀ b c : V, b ∈ S → c ∈ S → b ≠ c → (S.erase b).erase c = W →
      x * mu G (S.erase b) x - ∑ u ∈ nbr G b (S.erase b), mu G ((S.erase b).erase u) x =
      x * (x * mu G W x - ∑ w ∈ nbr G c W, mu G (W.erase w) x) - (if G.Adj b c then mu G W x else 0) -
        ∑ u ∈ nbr G b W, (x * mu G (W.erase u) x - ∑ w ∈ nbr G c (W.erase u), mu G ((W.erase u).erase w) x) := by
    intro b c hb hc hbc hWbc
    have hcSb : c ∈ S.erase b := Finset.mem_erase.2 ⟨Ne.symm hbc, hc⟩
    rw [IH _ (hcS b hb) c hcSb, hWbc, sum_split (T := nbr G b (S.erase b)) c]
    have hN : (nbr G b (S.erase b)).erase c = nbr G b W := by
      ext u; simp only [nbr, ← hWbc, Finset.mem_erase, Finset.mem_filter]; tauto
    rw [hN]
    have hif : (if c ∈ nbr G b (S.erase b) then mu G ((S.erase b).erase c) x else 0) =
        (if G.Adj b c then mu G W x else 0) := by
      by_cases h : G.Adj b c <;> simp [nbr, h, hcSb, hWbc]
    rw [hif]
    have hsum : ∑ u ∈ nbr G b W, mu G ((S.erase b).erase u) x =
        ∑ u ∈ nbr G b W, (x * mu G (W.erase u) x - ∑ w ∈ nbr G c (W.erase u), mu G ((W.erase u).erase w) x) := by
      refine Finset.sum_congr rfl (fun u hu => ?_)
      have huW : u ∈ W := (Finset.mem_filter.1 hu).1
      have huc : u ≠ c := by rw [← hWbc] at huW; exact (Finset.mem_erase.1 huW).1
      have huSb : u ∈ S.erase b := by rw [← hWbc] at huW; exact (Finset.mem_erase.1 huW).2
      have hcu : c ∈ (S.erase b).erase u := Finset.mem_erase.2 ⟨Ne.symm huc, hcSb⟩
      have hcard : ((S.erase b).erase u).card < n :=
        lt_trans (Finset.card_erase_lt_of_mem huSb) (hcS b hb)
      rw [IH _ hcard c hcu, Finset.erase_right_comm, hWbc]
    rw [hsum]
    ring
  rw [mu_min S hne x, ← ha, expand a v haS hv (Ne.symm hva) rfl, expand v a hv haS hva hW']
  have hif : (if G.Adj a v then mu G W x else 0) = (if G.Adj v a then mu G W x else 0) := by
    split_ifs with h1 h2 h2 <;> first | rfl | exact absurd h1.symm h2 | exact absurd h2.symm h1
  rw [hif]
  -- the double sums agree: both run over pairs (u, w) in W, u ≠ w, with u ~ a, w ~ v
  have hswap : ∑ u ∈ nbr G a W, ∑ w ∈ nbr G v (W.erase u), mu G ((W.erase u).erase w) x =
      ∑ u ∈ nbr G v W, ∑ w ∈ nbr G a (W.erase u), mu G ((W.erase u).erase w) x := by
    rw [Finset.sum_comm' (t' := nbr G v W) (s' := fun w => nbr G a (W.erase w))]
    · refine Finset.sum_congr rfl (fun w _ => Finset.sum_congr rfl (fun u _ => ?_))
      rw [Finset.erase_right_comm]
    · intro u w
      simp only [nbr, Finset.mem_filter, Finset.mem_erase]
      constructor
      · rintro ⟨⟨hu, hau⟩, ⟨hwu, hw⟩, hvw⟩; exact ⟨⟨⟨fun h => hwu h.symm, hu⟩, hau⟩, hw, hvw⟩
      · rintro ⟨⟨⟨huw, hu⟩, hau⟩, hw, hvw⟩; exact ⟨⟨hu, hau⟩, ⟨fun h => huw h.symm, hw⟩, hvw⟩
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, hswap]
  ring

/-- `-1/z` has positive imaginary part when `z` does. -/
lemma im_inv_neg {z : ℂ} (hz : 0 < z.im) : (z⁻¹).im < 0 := by
  rw [inv_im]
  have : 0 < normSq z := normSq_pos.2 (fun h => by simp [h] at hz)
  exact div_neg_of_neg_of_pos (neg_neg_of_pos hz) this

/-- **Heilmann–Lieb, ratio form.** For `Im x > 0`: `μ(S, x) ≠ 0`, and `Im (μ(S, x)/μ(S - v, x)) > 0` for every
`v ∈ S`. -/
theorem ne_zero_and_im_ratio_pos (S : Finset V) {x : ℂ} (hx : 0 < x.im) :
    mu G S x ≠ 0 ∧ ∀ v ∈ S, 0 < (mu G S x / mu G (S.erase v) x).im := by
  suffices H : ∀ n (S : Finset V), S.card = n →
      mu G S x ≠ 0 ∧ ∀ v ∈ S, 0 < (mu G S x / mu G (S.erase v) x).im from H _ S rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro S hS
  -- the ratio at any vertex, assuming the smaller sets are fine
  have ratio : ∀ v ∈ S, mu G (S.erase v) x ≠ 0 ∧ 0 < (mu G S x / mu G (S.erase v) x).im := by
    intro v hv
    have hc : (S.erase v).card < n := hS ▸ Finset.card_erase_lt_of_mem hv
    obtain ⟨h0, hr⟩ := ih _ hc (S.erase v) rfl
    refine ⟨h0, ?_⟩
    have hq : mu G S x / mu G (S.erase v) x =
        x - ∑ u ∈ nbr G v (S.erase v), (mu G (S.erase v) x / mu G ((S.erase v).erase u) x)⁻¹ := by
      rw [mu_rec S hv x, sub_div, mul_div_assoc, div_self h0, mul_one, Finset.sum_div]
      congr 1
      refine Finset.sum_congr rfl (fun u _ => ?_)
      rw [inv_div]
    rw [hq, sub_im, im_sum]
    have : ∑ u ∈ nbr G v (S.erase v), ((mu G (S.erase v) x / mu G ((S.erase v).erase u) x)⁻¹).im ≤ 0 :=
      Finset.sum_nonpos (fun u hu => (im_inv_neg (hr u (Finset.mem_filter.1 hu).1)).le)
    linarith
  refine ⟨?_, fun v hv => (ratio v hv).2⟩
  by_cases hne : S.Nonempty
  · obtain ⟨v, hv⟩ := hne
    obtain ⟨h0, hr⟩ := ratio v hv
    intro hS0
    rw [hS0, zero_div, zero_im] at hr
    exact lt_irrefl _ hr
  · rw [Finset.not_nonempty_iff_eq_empty.1 hne, mu_empty]; exact one_ne_zero

/-- `μ` has real coefficients: `μ(S, conj x) = conj μ(S, x)`. -/
theorem mu_conj (S : Finset V) (x : ℂ) : mu G S ((starRingEnd ℂ) x) = (starRingEnd ℂ) (mu G S x) := by
  suffices H : ∀ n (S : Finset V), S.card = n → mu G S ((starRingEnd ℂ) x) = (starRingEnd ℂ) (mu G S x)
    from H _ S rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro S hS
  by_cases hne : S.Nonempty
  · have hm := S.min'_mem hne
    have hc : (S.erase (S.min' hne)).card < n := hS ▸ Finset.card_erase_lt_of_mem hm
    rw [mu_min S hne, mu_min S hne, map_sub, map_mul, map_sum, ih _ hc _ rfl]
    congr 1
    refine Finset.sum_congr rfl (fun u hu => ?_)
    have hu : u ∈ S.erase (S.min' hne) := (Finset.mem_filter.1 hu).1
    exact ih _ (lt_trans (Finset.card_erase_lt_of_mem hu) hc) _ rfl
  · rw [Finset.not_nonempty_iff_eq_empty.1 hne, mu_empty, mu_empty, map_one]

/-- **The Heilmann–Lieb theorem**: every zero of the matching polynomial of `G[S]` is real. -/
theorem heilmannLieb (S : Finset V) {x : ℂ} (h : mu G S x = 0) : x.im = 0 := by
  rcases lt_trichotomy x.im 0 with hlt | heq | hgt
  · have hc : 0 < ((starRingEnd ℂ) x).im := by rw [conj_im]; linarith
    have := (ne_zero_and_im_ratio_pos (G := G) S hc).1
    rw [mu_conj, h, map_zero] at this
    exact absurd rfl this
  · exact heq
  · exact absurd h (ne_zero_and_im_ratio_pos S hgt).1

/-- **Heilmann–Lieb for the whole graph** on a finite vertex type. -/
theorem heilmannLieb_univ [Fintype V] {x : ℂ} (h : mu G Finset.univ x = 0) : x.im = 0 :=
  heilmannLieb Finset.univ h

end LeanClassics.HeilmannLieb
