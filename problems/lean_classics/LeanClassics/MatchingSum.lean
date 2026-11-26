import LeanClassics.HeilmannLieb
import Mathlib.Data.Finset.Sym

/-!
# The deletion-recursion matching polynomial is the matching sum

`LeanClassics.HeilmannLieb.mu` is defined by vertex deletion. Here it is identified with the matching sum
`∑_{M matching of G[S]} (-1)^{|M|} x^{#(vertices of S not covered by M)}`, i.e. `∑_k (-1)^k m_k x^{|S| - 2k}`:

* `matchings G S`: the sets of pairwise vertex-disjoint edges of `G` with both ends in `S`;
* `matchingSum_rec`: the matching sum satisfies the deletion recursion at every vertex (split by whether `v` is
  covered; a covered `v` lies on exactly one edge `s(v, u)`);
* `mu_eq_matchingSum`: `mu G S x = matchingSum G S x`;
* `heilmannLieb_matchingSum`: every zero of the matching sum is real (Heilmann–Lieb, in its usual form).
-/

open Complex Finset

namespace LeanClassics.HeilmannLieb

variable {V : Type*} [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]

open Classical in
/-- The matchings of `G[S]`: sets of edges of `G` inside `S`, pairwise vertex-disjoint. -/
noncomputable def matchings (S : Finset V) : Finset (Finset (Sym2 V)) :=
  (S.sym2.filter (fun e => e ∈ G.edgeSet)).powerset.filter
    (fun M => ∀ e ∈ M, ∀ f ∈ M, e ≠ f → ∀ w ∈ S, w ∈ e → w ∉ f)

open Classical in
/-- The vertices of `S` not covered by `M`. -/
noncomputable def unc (S : Finset V) (M : Finset (Sym2 V)) : Finset V := S.filter (fun w => ∀ e ∈ M, w ∉ e)

/-- The matching sum `∑_M (-1)^{|M|} x^{#uncovered}`. -/
noncomputable def matchingSum (S : Finset V) (x : ℂ) : ℂ :=
  ∑ M ∈ matchings G S, (-1 : ℂ) ^ M.card * x ^ (unc S M).card

variable {G}

lemma mem_matchings {S : Finset V} {M : Finset (Sym2 V)} :
    M ∈ matchings G S ↔ (∀ e ∈ M, (∀ w ∈ e, w ∈ S) ∧ e ∈ G.edgeSet) ∧
      ∀ e ∈ M, ∀ f ∈ M, e ≠ f → ∀ w ∈ S, w ∈ e → w ∉ f := by
  classical
  simp only [matchings, mem_filter, mem_powerset, subset_iff, mem_sym2_iff]

/-- Matchings not covering `v` are the matchings of `S - v`. -/
lemma matchings_erase {S : Finset V} {v : V} {M : Finset (Sym2 V)} :
    (M ∈ matchings G S ∧ ∀ e ∈ M, v ∉ e) ↔ M ∈ matchings G (S.erase v) := by
  simp only [mem_matchings, mem_erase]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨fun e he => ⟨fun w hw => ⟨fun h => h3 e he (h ▸ hw), (h1 e he).1 w hw⟩, (h1 e he).2⟩,
      fun e he f hf hef w hw => h2 e he f hf hef w hw.2⟩
  · rintro ⟨h1, h2⟩
    refine ⟨⟨fun e he => ⟨fun w hw => ((h1 e he).1 w hw).2, (h1 e he).2⟩, fun e he f hf hef w hw hwe => ?_⟩,
      fun e he hv => ((h1 e he).1 v hv).1 rfl⟩
    exact h2 e he f hf hef w ⟨fun h => ((h1 e he).1 v (h ▸ hwe)).1 rfl, hw⟩ hwe

lemma unc_of_uncovered {S : Finset V} {v : V} (hv : v ∈ S) {M : Finset (Sym2 V)} (hM : ∀ e ∈ M, v ∉ e) :
    (unc S M).card = (unc (S.erase v) M).card + 1 := by
  classical
  have : unc S M = insert v (unc (S.erase v) M) := by
    ext w
    simp only [unc, mem_filter, mem_insert, mem_erase]
    constructor
    · rintro ⟨hw, hwM⟩
      by_cases h : w = v
      · exact Or.inl h
      · exact Or.inr ⟨⟨h, hw⟩, hwM⟩
    · rintro (rfl | ⟨⟨_, hw⟩, hwM⟩)
      · exact ⟨hv, hM⟩
      · exact ⟨hw, hwM⟩
  rw [this, card_insert_of_notMem]
  simp [unc]

/-- Inserting the edge `s(v, u)` into a matching of `S - v - u` gives a matching of `S` covering `v`. -/
lemma insert_mem_matchings {S : Finset V} {v u : V} (hv : v ∈ S) (hu : u ∈ S.erase v) (hadj : G.Adj v u)
    {M : Finset (Sym2 V)} (hM : M ∈ matchings G ((S.erase v).erase u)) :
    insert s(v, u) M ∈ matchings G S ∧ ∃ e ∈ insert s(v, u) M, v ∈ e := by
  have huS : u ∈ S := (mem_erase.1 hu).2
  have huv : u ≠ v := (mem_erase.1 hu).1
  rw [mem_matchings] at hM ⊢
  obtain ⟨h1, h2⟩ := hM
  have hin : ∀ e ∈ M, ∀ w ∈ e, w ∈ S ∧ w ≠ v ∧ w ≠ u := fun e he w hw => by
    have := (h1 e he).1 w hw
    simp only [mem_erase] at this
    exact ⟨this.2.2, this.2.1, this.1⟩
  refine ⟨⟨fun e he => ?_, fun e he f hf hef w hw hwe hwf => ?_⟩, ⟨s(v, u), mem_insert_self _ _, Sym2.mem_mk_left _ _⟩⟩
  · rcases mem_insert.1 he with rfl | he
    · refine ⟨fun w hw => ?_, hadj⟩
      rcases Sym2.mem_iff.1 hw with rfl | rfl
      · exact hv
      · exact huS
    · exact ⟨fun w hw => (hin e he w hw).1, (h1 e he).2⟩
  · rcases mem_insert.1 he with rfl | he' <;> rcases mem_insert.1 hf with rfl | hf'
    · exact hef rfl
    · rcases Sym2.mem_iff.1 hwe with rfl | rfl
      · exact (hin f hf' _ hwf).2.1 rfl
      · exact (hin f hf' _ hwf).2.2 rfl
    · rcases Sym2.mem_iff.1 hwf with rfl | rfl
      · exact (hin e he' _ hwe).2.1 rfl
      · exact (hin e he' _ hwe).2.2 rfl
    · have hw' : w ∈ (S.erase v).erase u := by
        have := hin e he' w hwe
        simp only [mem_erase]; exact ⟨this.2.2, this.2.1, this.1⟩
      exact h2 e he' f hf' hef w hw' hwe hwf

/-- **The matching sum satisfies the deletion recursion at every vertex.** -/
theorem matchingSum_rec (S : Finset V) {v : V} (hv : v ∈ S) (x : ℂ) :
    matchingSum G S x = x * matchingSum G (S.erase v) x -
      ∑ u ∈ nbr G v (S.erase v), matchingSum G ((S.erase v).erase u) x := by
  classical
  unfold matchingSum
  rw [← sum_filter_add_sum_filter_not (matchings G S) (fun M => ∀ e ∈ M, v ∉ e), sub_eq_add_neg]
  congr 1
  · -- matchings not covering v
    rw [mul_sum]
    refine sum_nbij' id id (fun M hM => ?_) (fun M hM => ?_) (fun _ _ => rfl) (fun _ _ => rfl) (fun M hM => ?_)
    · exact matchings_erase.1 (mem_filter.1 hM)
    · exact mem_filter.2 (matchings_erase.2 hM)
    · obtain ⟨_, hMv⟩ := mem_filter.1 hM
      simp only [id, unc_of_uncovered hv hMv, pow_succ]
      ring
  · -- matchings covering v: M = insert s(v, u) M' with M' a matching of S - v - u
    have avoid : ∀ {u : V} {M' : Finset (Sym2 V)}, M' ∈ matchings G ((S.erase v).erase u) →
        ∀ f ∈ M', v ∉ f ∧ u ∉ f := fun {u M'} hM' f hf => by
      have h := ((mem_matchings.1 hM').1 f hf).1
      refine ⟨fun hvf => ?_, fun huf => ?_⟩
      · have := h v hvf; simp at this
      · have := h u huf; simp at this
    simp_rw [← sum_neg_distrib]
    rw [sum_sigma']
    symm
    refine sum_bij (fun p _ => insert s(v, p.1) p.2) ?_ ?_ ?_ ?_
    · rintro ⟨u, M'⟩ hp
      obtain ⟨hu, hM'⟩ := mem_sigma.1 hp
      have hu' := mem_filter.1 hu
      obtain ⟨hm, ⟨e, he, hve⟩⟩ := insert_mem_matchings hv hu'.1 hu'.2 hM'
      exact mem_filter.2 ⟨hm, fun h => h e he hve⟩
    · rintro ⟨u, M'⟩ hp ⟨u', M''⟩ hq heq
      have hM' := (mem_sigma.1 hp).2
      have hM'' := (mem_sigma.1 hq).2
      simp only at heq
      have hmem : s(v, u) ∈ insert s(v, u') M'' := heq ▸ mem_insert_self _ _
      rcases mem_insert.1 hmem with h | h
      · have huu : u = u' := Sym2.congr_right.1 h
        subst huu
        have hn' : s(v, u) ∉ M' := fun h => (avoid hM' _ h).1 (Sym2.mem_mk_left _ _)
        have hn'' : s(v, u) ∉ M'' := fun h => (avoid hM'' _ h).1 (Sym2.mem_mk_left _ _)
        have := congrArg (fun M => M.erase s(v, u)) heq
        simp only [erase_insert hn', erase_insert hn''] at this
        rw [this]
      · exact absurd (Sym2.mem_mk_left v u) (avoid hM'' _ h).1
    · intro M hM
      obtain ⟨hMm, hcov⟩ := mem_filter.1 hM
      push Not at hcov
      obtain ⟨e, he, hve⟩ := hcov
      obtain ⟨u, rfl⟩ := Sym2.mem_iff_exists.1 hve
      have hm := mem_matchings.1 hMm
      have hadj : G.Adj v u := (SimpleGraph.mem_edgeSet G).1 ((hm.1 _ he).2)
      have huS : u ∈ S := (hm.1 _ he).1 u (Sym2.mem_mk_right _ _)
      have hu : u ∈ nbr G v (S.erase v) := mem_filter.2 ⟨mem_erase.2 ⟨hadj.ne.symm, huS⟩, hadj⟩
      have hM' : M.erase s(v, u) ∈ matchings G ((S.erase v).erase u) := by
        rw [mem_matchings]
        refine ⟨fun f hf => ⟨fun w hw => ?_, (hm.1 f (mem_of_mem_erase hf)).2⟩, fun f hf g hg hfg w hw => ?_⟩
        · have hfne := (mem_erase.1 hf).1
          have hwS := (hm.1 f (mem_of_mem_erase hf)).1 w hw
          refine mem_erase.2 ⟨fun hwu => ?_, mem_erase.2 ⟨fun hwv => ?_, hwS⟩⟩
          · subst hwu; exact hm.2 _ he f (mem_of_mem_erase hf) (Ne.symm hfne) _ huS (Sym2.mem_mk_right _ _) hw
          · subst hwv; exact hm.2 _ he f (mem_of_mem_erase hf) (Ne.symm hfne) _ hv (Sym2.mem_mk_left _ _) hw
        · exact hm.2 f (mem_of_mem_erase hf) g (mem_of_mem_erase hg) hfg w
            (mem_of_mem_erase (mem_of_mem_erase hw))
      exact ⟨⟨u, M.erase s(v, u)⟩, mem_sigma.2 ⟨hu, hM'⟩, insert_erase he⟩
    · rintro ⟨u, M'⟩ hp
      have hM' := (mem_sigma.1 hp).2
      have hu := mem_filter.1 (mem_sigma.1 hp).1
      have huv : u ≠ v := (mem_erase.1 hu.1).1
      have hn' : s(v, u) ∉ M' := fun h => (avoid hM' _ h).1 (Sym2.mem_mk_left _ _)
      have hunc : unc S (insert s(v, u) M') = unc ((S.erase v).erase u) M' := by
        ext w
        simp only [unc, mem_filter, mem_insert, mem_erase, forall_eq_or_imp, Sym2.mem_iff]
        tauto
      simp only [card_insert_of_notMem hn', hunc, pow_succ]
      ring

lemma matchingSum_empty (x : ℂ) : matchingSum G ∅ x = 1 := by
  classical
  have : matchings G (∅ : Finset V) = {∅} := by
    ext M
    simp only [mem_matchings, notMem_empty, mem_singleton]
    constructor
    · rintro ⟨h1, -⟩
      ext e
      simp only [notMem_empty, iff_false]
      intro he
      obtain ⟨w, hw⟩ : ∃ w, w ∈ e := ⟨e.out.1, Sym2.out_fst_mem e⟩
      exact (h1 e he).1 w hw
    · rintro rfl; simp
  simp [matchingSum, this, unc]

/-- **`mu` is the matching sum.** -/
theorem mu_eq_matchingSum (S : Finset V) (x : ℂ) : mu G S x = matchingSum G S x := by
  suffices H : ∀ n (S : Finset V), S.card = n → mu G S x = matchingSum G S x from H _ S rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro S hS
  by_cases hne : S.Nonempty
  · have hm := S.min'_mem hne
    have hc : (S.erase (S.min' hne)).card < n := hS ▸ card_erase_lt_of_mem hm
    rw [mu_min S hne, matchingSum_rec S hm, ih _ hc _ rfl]
    congr 1
    refine sum_congr rfl (fun u hu => ?_)
    have hu : u ∈ S.erase (S.min' hne) := (mem_filter.1 hu).1
    exact ih _ (lt_trans (card_erase_lt_of_mem hu) hc) _ rfl
  · rw [not_nonempty_iff_eq_empty.1 hne, mu_empty, matchingSum_empty]

/-- **Heilmann–Lieb, matching-sum form**: every zero of `∑_M (-1)^{|M|} x^{#uncovered}` is real. -/
theorem heilmannLieb_matchingSum (S : Finset V) {x : ℂ} (h : matchingSum G S x = 0) : x.im = 0 :=
  heilmannLieb (G := G) S (by rw [mu_eq_matchingSum]; exact h)

/-- The same for the whole graph on a finite vertex type. -/
theorem heilmannLieb_matchingSum_univ [Fintype V] {x : ℂ} (h : matchingSum G Finset.univ x = 0) : x.im = 0 :=
  heilmannLieb_matchingSum Finset.univ h

end LeanClassics.HeilmannLieb
