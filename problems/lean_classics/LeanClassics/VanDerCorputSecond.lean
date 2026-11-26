import LeanClassics.VanDerCorput

/-!
# Van der Corput estimates, rung V2: the second-derivative test

`van_der_corput_second`: let `f` have derivative `f'` and `f'` have derivative `f''` on `[m, m + N − 1]`
(`m : ℤ`), with `λ ≤ f'' ≤ αλ` there and `λ > 0`. Then
`‖∑_{n<N} e(f(m + n))‖ ≤ 4 α N √λ + 7/√λ`.

`van_der_corput_second_delta` is the form with a free cut-off `0 < δ ≤ 1/2`: for `N ≥ 1`,
`‖∑_{n<N} e(f(m + n))‖ ≤ (αλ(N − 1) + 2) · (2δ/λ + 1 + 1/δ)`.

This is Graham–Kolesnik, *Van der Corput's method of exponential sums*, Theorem 2.2
(`∑ e(f(n)) ≪ α (b − a) λ^{1/2} + λ^{−1/2}`), with explicit constants.

Proof. Put `w = f' + δ` and cut `[m, m + N − 1]` into maximal blocks of integers on which `⌊w⌋` is a
constant `j`; there are at most `⌊w(end)⌋ − ⌊w(m)⌋ + 1 ≤ αλ(N − 1) + 2` of them. Inside a block `f'` rises
through `[j − δ, j + 1 − δ)`. Its first part, where `f' < j + δ`, has fewer than `2δ/λ + 1` points (`f'` grows
by at least `λ` per step and the part spans less than `2δ`), and is bounded trivially. On the rest
`j + δ ≤ f' ≤ j + 1 − δ` on the whole real interval (since `f'` is monotone), so Kusmin–Landau
(`kusmin_landau_inv`) bounds it by `1/δ`. Taking `δ = √λ` (when `λ ≤ 1/4`; otherwise the trivial bound `N`
already suffices, as `α ≥ 1`) gives the stated form.
-/

namespace LeanClassics.VanDerCorput

open Real Finset

/-- The trivial bound `‖∑_{n<N} e(xₙ)‖ ≤ N`. -/
theorem norm_sum_e_le (x : ℕ → ℝ) (N : ℕ) : ‖∑ n ∈ range N, e (x n)‖ ≤ N := by
  refine (norm_sum_le _ _).trans ?_
  simp [norm_e]

/-- Splitting `∑_{n<N} g(m + n)` at `r ≤ N`. -/
theorem sum_split (g : ℝ → ℂ) (m : ℤ) (N r : ℕ) (hr : r ≤ N) :
    ∑ n ∈ range N, g (m + n) =
      ∑ n ∈ range r, g (m + n) + ∑ n ∈ range (N - r), g (((m + r : ℤ) : ℝ) + n) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hr
  rw [Nat.add_sub_cancel_left, sum_range_add]
  congr 1
  refine sum_congr rfl fun n _ => ?_
  congr 1
  push_cast
  ring

/-- A sub-block `[m + s, m + s + q − 1]` of `[m, m + N − 1]` when `s + q ≤ N`. -/
theorem Icc_sub (m : ℤ) (N s q : ℕ) (h : s + q ≤ N) :
    Set.Icc ((m + s : ℤ) : ℝ) ((m + s : ℤ) + (q : ℝ) - 1) ⊆ Set.Icc (m : ℝ) (m + N - 1) := by
  intro t ⟨h1, h2⟩
  have hsq : (s : ℝ) + q ≤ N := by exact_mod_cast h
  have hs : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  push_cast at h1 h2
  exact ⟨by linarith, by linarith⟩

/-- The mean value theorem for `f'`: `a ≤ f'' ≤ b` on `I = [m, m + N − 1]` gives
`a (t − s) ≤ f' t − f' s ≤ b (t − s)` for `s ≤ t` in `I`. -/
theorem mvt_bounds (f' f'' : ℝ → ℝ) (lo hi : ℝ) (a b : ℝ)
    (hf' : ∀ t ∈ Set.Icc lo hi, HasDerivAt f' (f'' t) t)
    (ha : ∀ t ∈ Set.Icc lo hi, a ≤ f'' t) (hb : ∀ t ∈ Set.Icc lo hi, f'' t ≤ b)
    (s t : ℝ) (hs : s ∈ Set.Icc lo hi) (ht : t ∈ Set.Icc lo hi) (hst : s ≤ t) :
    a * (t - s) ≤ f' t - f' s ∧ f' t - f' s ≤ b * (t - s) := by
  rcases hst.eq_or_lt with h | h
  · subst h; simp
  have hsub : Set.Icc s t ⊆ Set.Icc lo hi := Set.Icc_subset_Icc hs.1 ht.2
  obtain ⟨ξ, hξ, hξe⟩ := exists_hasDerivAt_eq_slope f' f'' h
    (fun x hx => (hf' x (hsub hx)).continuousAt.continuousWithinAt)
    (fun x hx => hf' x (hsub (Set.Ioo_subset_Icc_self hx)))
  have hξI := hsub (Set.Ioo_subset_Icc_self hξ)
  have hpos : 0 < t - s := by linarith
  have key : f' t - f' s = f'' ξ * (t - s) := by
    rw [hξe]; field_simp
  rw [key]
  exact ⟨mul_le_mul_of_nonneg_right (ha ξ hξI) hpos.le,
    mul_le_mul_of_nonneg_right (hb ξ hξI) hpos.le⟩

/-- One block. With `j = ⌊f'(m) + δ⌋` there is `1 ≤ r ≤ N` such that the first `r` terms have
`‖∑_{n<r} e(f(m + n))‖ ≤ 2δ/λ + 1 + 1/δ`, and if `r < N` then `f'(m + r) + δ ≥ j + 1`. -/
theorem block (f f' : ℝ → ℝ) (lam δ : ℝ) (hlam : 0 < lam) (hδ : 0 < δ) (hδ' : δ ≤ 1 / 2)
    (m : ℤ) (N : ℕ) (hN : 1 ≤ N)
    (hf : ∀ t ∈ Set.Icc (m : ℝ) (m + N - 1), HasDerivAt f (f' t) t)
    (hg : ∀ s ∈ Set.Icc (m : ℝ) (m + N - 1), ∀ t ∈ Set.Icc (m : ℝ) (m + N - 1), s ≤ t →
      lam * (t - s) ≤ f' t - f' s) :
    ∃ r : ℕ, 1 ≤ r ∧ r ≤ N ∧
      (r < N → (⌊f' m + δ⌋ : ℝ) + 1 ≤ f' (m + r) + δ) ∧
      ‖∑ n ∈ range r, e (f (m + n))‖ ≤ 2 * δ / lam + 1 + 1 / δ := by
  classical
  set j : ℤ := ⌊f' m + δ⌋ with hj
  have hj1 : (j : ℝ) ≤ f' m + δ := Int.floor_le _
  have hj2 : f' m + δ < j + 1 := Int.lt_floor_add_one _
  have hmem : ∀ n : ℕ, n < N → ((m : ℝ) + n) ∈ Set.Icc (m : ℝ) (m + N - 1) := by
    intro n hn
    have : (n : ℝ) + 1 ≤ N := by exact_mod_cast hn
    exact ⟨by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)], by linarith⟩
  have hmono : ∀ s ∈ Set.Icc (m : ℝ) (m + N - 1), ∀ t ∈ Set.Icc (m : ℝ) (m + N - 1), s ≤ t →
      f' s ≤ f' t := by
    intro s hs t ht hst
    have := hg s hs t ht hst
    nlinarith
  -- the block end `r`
  obtain ⟨r, hrN, hrspec, hrmin⟩ : ∃ r : ℕ, r ≤ N ∧ (r = N ∨ (j : ℝ) + 1 ≤ f' (m + r) + δ) ∧
      ∀ n < r, f' (m + n) + δ < j + 1 := by
    have hex : ∃ n : ℕ, n = N ∨ (j : ℝ) + 1 ≤ f' (m + n) + δ := ⟨N, Or.inl rfl⟩
    refine ⟨Nat.find hex, Nat.find_min' hex (Or.inl rfl), Nat.find_spec hex, fun n hn => ?_⟩
    have := Nat.find_min hex hn
    push Not at this
    exact this.2
  have hr1 : 1 ≤ r := by
    rcases Nat.eq_zero_or_pos r with h | h
    · subst h
      rcases hrspec with h | h
      · omega
      · simp at h; linarith
    · exact h
  -- the end `s` of the near-integer part
  obtain ⟨s, hsr, hsspec, hsmin⟩ : ∃ s : ℕ, s ≤ r ∧ (s = r ∨ (j : ℝ) + δ ≤ f' (m + s)) ∧
      ∀ n < s, f' (m + n) < j + δ := by
    have hex : ∃ n : ℕ, n = r ∨ (j : ℝ) + δ ≤ f' (m + n) := ⟨r, Or.inl rfl⟩
    refine ⟨Nat.find hex, Nat.find_min' hex (Or.inl rfl), Nat.find_spec hex, fun n hn => ?_⟩
    have := Nat.find_min hex hn
    push Not at this
    exact this.2
  refine ⟨r, hr1, hrN, fun h => (hrspec.resolve_left (by omega)), ?_⟩
  rw [sum_split (fun x => e (f x)) m r s hsr]
  refine (norm_add_le _ _).trans ?_
  have hpart1 : ‖∑ n ∈ range s, e (f (m + n))‖ ≤ 2 * δ / lam + 1 := by
    refine (norm_sum_e_le (fun n => f (m + n)) s).trans ?_
    rcases Nat.eq_zero_or_pos s with h | h
    · subst h; simp; positivity
    obtain ⟨s', rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
    have h1 := hsmin s' (by omega)
    have h2 := hg m (by simpa using hmem 0 (by omega)) (m + s') (hmem s' (by omega))
      (by linarith [(Nat.cast_nonneg s' : (0 : ℝ) ≤ s')])
    have hlt : lam * s' < 2 * δ := by
      have : (m : ℝ) + s' - m = s' := by ring
      rw [this] at h2
      linarith
    have : (s' : ℝ) ≤ 2 * δ / lam := by
      rw [le_div_iff₀ hlam]; linarith
    push_cast
    linarith
  have hpart2 : ‖∑ n ∈ range (r - s), e (f (((m + s : ℤ) : ℝ) + n))‖ ≤ 1 / δ := by
    rcases hsr.eq_or_lt with h | h
    · rw [h, Nat.sub_self]; simp; positivity
    have hsub := Icc_sub m N s (r - s) (by omega)
    have hcast : ((m + s : ℤ) : ℝ) + ((r - s : ℕ) : ℝ) - 1 = m + ((r - 1 : ℕ) : ℝ) := by
      push_cast [Nat.cast_sub hsr, Nat.cast_sub hr1]
      ring
    have hlast := hrmin (r - 1) (by omega)
    have hfirst : (j : ℝ) + δ ≤ f' (m + s) := hsspec.resolve_left (by omega)
    refine kusmin_landau_inv f f' (m + s) (r - s) j δ hδ hδ' (fun t ht => hf t (hsub ht))
      (Or.inl fun a ha b hb hab => hmono a (hsub ha) b (hsub hb) hab) ?_
    intro t ht
    have htI := hsub ht
    constructor
    · have hsI := hmem s (by omega)
      have := hmono (m + s) hsI t htI (by have := ht.1; push_cast at this; linarith)
      linarith
    · have hlI := hmem (r - 1) (by omega)
      have := hmono t htI (m + ((r - 1 : ℕ) : ℝ)) hlI (by rw [← hcast]; exact ht.2)
      linarith
  linarith

/-- The block decomposition, by induction on the number `K` of integers crossed by `f' + δ`. -/
theorem blocks (f f' : ℝ → ℝ) (lam δ : ℝ) (hlam : 0 < lam) (hδ : 0 < δ) (hδ' : δ ≤ 1 / 2) (K : ℕ) :
    ∀ (m : ℤ) (N : ℕ), 1 ≤ N →
      (∀ t ∈ Set.Icc (m : ℝ) (m + N - 1), HasDerivAt f (f' t) t) →
      (∀ s ∈ Set.Icc (m : ℝ) (m + N - 1), ∀ t ∈ Set.Icc (m : ℝ) (m + N - 1), s ≤ t →
        lam * (t - s) ≤ f' t - f' s) →
      ⌊f' (m + N - 1) + δ⌋ ≤ ⌊f' m + δ⌋ + K →
      ‖∑ n ∈ range N, e (f (m + n))‖ ≤ (K + 1) * (2 * δ / lam + 1 + 1 / δ) := by
  have hC : 0 ≤ 2 * δ / lam + 1 + 1 / δ := by positivity
  induction K with
  | zero =>
    intro m N hN hf hg hK
    obtain ⟨r, hr1, hrN, hrnext, hr⟩ := block f f' lam δ hlam hδ hδ' m N hN hf hg
    rcases hrN.eq_or_lt with h | h
    · subst h; simpa using hr
    · exfalso
      have h1 := hrnext h
      have hrI : ((m : ℝ) + r) ∈ Set.Icc (m : ℝ) (m + N - 1) := by
        have : (r : ℝ) + 1 ≤ N := by exact_mod_cast h
        exact ⟨by linarith [(Nat.cast_nonneg r : (0 : ℝ) ≤ r)], by linarith⟩
      have hNI : ((m : ℝ) + N - 1) ∈ Set.Icc (m : ℝ) (m + N - 1) := ⟨hrI.1.trans hrI.2, le_rfl⟩
      have h2 := hg _ hrI _ hNI hrI.2
      have h2' : 0 ≤ lam * ((m : ℝ) + N - 1 - (m + r)) := mul_nonneg hlam.le (by linarith [hrI.2])
      have h3 : (⌊f' m + δ⌋ : ℝ) + 1 ≤ f' (m + N - 1) + δ := by linarith
      have h4 : ⌊f' m + δ⌋ + 1 ≤ ⌊f' (m + N - 1) + δ⌋ := by
        rw [Int.le_floor]; push_cast; exact h3
      push_cast at hK
      omega
  | succ K ih =>
    intro m N hN hf hg hK
    obtain ⟨r, hr1, hrN, hrnext, hr⟩ := block f f' lam δ hlam hδ hδ' m N hN hf hg
    rcases hrN.eq_or_lt with h | h
    · subst h
      refine hr.trans ?_
      have : (1 : ℝ) ≤ ((K + 1 : ℕ) : ℝ) + 1 := by push_cast; linarith [(Nat.cast_nonneg K : (0 : ℝ) ≤ K)]
      nlinarith
    rw [sum_split (fun x => e (f x)) m N r hrN]
    refine (norm_add_le _ _).trans ?_
    have hsub := Icc_sub m N r (N - r) (by omega)
    have hend : ((m + r : ℤ) : ℝ) + ((N - r : ℕ) : ℝ) - 1 = m + N - 1 := by
      push_cast [Nat.cast_sub hrN]
      ring
    have hstart : ((m + r : ℤ) : ℝ) = m + r := by push_cast; ring
    have h1 := hrnext h
    have hfl : ⌊f' m + δ⌋ + 1 ≤ ⌊f' ((m + r : ℤ) : ℝ) + δ⌋ := by
      rw [Int.le_floor, hstart]; push_cast; exact h1
    have hrest := ih (m + r) (N - r) (by omega) (fun t ht => hf t (hsub ht))
      (fun s hs t ht hst => hg s (hsub hs) t (hsub ht) hst)
      (by rw [hend]; push_cast at hK; omega)
    have hrest' : ‖∑ n ∈ range (N - r), e (f (((m + r : ℤ) : ℝ) + n))‖ ≤
        (K + 1) * (2 * δ / lam + 1 + 1 / δ) := hrest
    have hc : ((K + 1 : ℕ) : ℝ) + 1 = (K + 1) + 1 := by push_cast; ring
    rw [hc]
    linarith

/-- **Van der Corput's second-derivative test, with a free cut-off `δ`.** If `f' = f′` and `f'' = f′′` on
`[m, m + N − 1]`, `N ≥ 1`, and `λ ≤ f'' ≤ αλ` there (`λ > 0`), then for every `0 < δ ≤ 1/2`,
`‖∑_{n<N} e(f(m + n))‖ ≤ (αλ(N − 1) + 2)(2δ/λ + 1 + 1/δ)`. -/
theorem van_der_corput_second_delta (f f' f'' : ℝ → ℝ) (m : ℤ) (N : ℕ) (hN : 1 ≤ N)
    (lam alpha δ : ℝ) (hlam : 0 < lam) (hδ : 0 < δ) (hδ' : δ ≤ 1 / 2)
    (hf : ∀ t ∈ Set.Icc (m : ℝ) (m + N - 1), HasDerivAt f (f' t) t)
    (hf' : ∀ t ∈ Set.Icc (m : ℝ) (m + N - 1), HasDerivAt f' (f'' t) t)
    (hlo : ∀ t ∈ Set.Icc (m : ℝ) (m + N - 1), lam ≤ f'' t)
    (hhi : ∀ t ∈ Set.Icc (m : ℝ) (m + N - 1), f'' t ≤ alpha * lam) :
    ‖∑ n ∈ range N, e (f (m + n))‖ ≤ (alpha * lam * (N - 1) + 2) * (2 * δ / lam + 1 + 1 / δ) := by
  have hg : ∀ s ∈ Set.Icc (m : ℝ) (m + N - 1), ∀ t ∈ Set.Icc (m : ℝ) (m + N - 1), s ≤ t →
      lam * (t - s) ≤ f' t - f' s :=
    fun s hs t ht hst => (mvt_bounds f' f'' _ _ lam (alpha * lam) hf' hlo hhi s t hs ht hst).1
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hmI : (m : ℝ) ∈ Set.Icc (m : ℝ) (m + N - 1) := ⟨le_rfl, by linarith⟩
  have heI : ((m : ℝ) + N - 1) ∈ Set.Icc (m : ℝ) (m + N - 1) := ⟨by linarith, le_rfl⟩
  have hS := (mvt_bounds f' f'' _ _ lam (alpha * lam) hf' hlo hhi _ _ hmI heI (by linarith)).2
  have hS0 := hg _ hmI _ heI (by linarith)
  set D : ℤ := ⌊f' (m + N - 1) + δ⌋ - ⌊f' m + δ⌋ with hD
  have hD0 : 0 ≤ D := by
    rw [hD, sub_nonneg]
    exact Int.floor_mono (by nlinarith)
  have hDr : (D : ℝ) ≤ f' (m + N - 1) - f' m + 1 := by
    rw [hD]; push_cast
    have := Int.floor_le (f' (m + N - 1) + δ)
    have := Int.sub_one_lt_floor (f' m + δ)
    linarith
  have hK := blocks f f' lam δ hlam hδ hδ' D.toNat m N hN hf hg
    (by have := Int.self_le_toNat D; omega)
  have hKr : ((D.toNat : ℕ) : ℝ) = D := by
    have := Int.toNat_of_nonneg hD0
    exact_mod_cast this
  rw [hKr] at hK
  refine hK.trans ?_
  have hC : 0 ≤ 2 * δ / lam + 1 + 1 / δ := by positivity
  apply mul_le_mul_of_nonneg_right _ hC
  have : (m : ℝ) + N - 1 - m = N - 1 := by ring
  rw [this] at hS
  linarith

/-- **Van der Corput's second-derivative test** (Graham–Kolesnik Theorem 2.2, explicit). If `f' = f′` and
`f'' = f′′` on `[m, m + N − 1]` and `λ ≤ f'' ≤ αλ` there (`λ > 0`), then
`‖∑_{n<N} e(f(m + n))‖ ≤ 4 α N √λ + 7/√λ`. -/
theorem van_der_corput_second (f f' f'' : ℝ → ℝ) (m : ℤ) (N : ℕ) (lam alpha : ℝ) (hlam : 0 < lam)
    (hf : ∀ t ∈ Set.Icc (m : ℝ) (m + N - 1), HasDerivAt f (f' t) t)
    (hf' : ∀ t ∈ Set.Icc (m : ℝ) (m + N - 1), HasDerivAt f' (f'' t) t)
    (hlo : ∀ t ∈ Set.Icc (m : ℝ) (m + N - 1), lam ≤ f'' t)
    (hhi : ∀ t ∈ Set.Icc (m : ℝ) (m + N - 1), f'' t ≤ alpha * lam) :
    ‖∑ n ∈ range N, e (f (m + n))‖ ≤ 4 * alpha * N * √lam + 7 / √lam := by
  have hsq : 0 < √lam := Real.sqrt_pos.mpr hlam
  rcases Nat.eq_zero_or_pos N with hN0 | hN
  · subst hN0; simp; positivity
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hmI : (m : ℝ) ∈ Set.Icc (m : ℝ) (m + N - 1) := ⟨le_rfl, by linarith⟩
  have halpha : 1 ≤ alpha := by
    have := (hlo m hmI).trans (hhi m hmI)
    nlinarith
  rcases le_or_gt lam (1 / 4) with hl | hl
  · set δ := √lam with hδdef
    have hδsq : δ ^ 2 = lam := Real.sq_sqrt hlam.le
    have hδ' : δ ≤ 1 / 2 := by nlinarith
    have h := van_der_corput_second_delta f f' f'' m N hN lam alpha δ hlam hsq hδ' hf hf' hlo hhi
    refine h.trans ?_
    rw [← hδsq]
    have hP : 0 ≤ alpha * δ ^ 2 * (N - 1) := by
      have : (0 : ℝ) ≤ N - 1 := by linarith
      positivity
    have e1 : (alpha * δ ^ 2 * (N - 1) + 2) * (2 * δ / δ ^ 2 + 1 + 1 / δ) =
        (alpha * δ ^ 2 * (N - 1) + 2) * (3 + δ) / δ := by
      field_simp
      ring
    have e2 : 4 * alpha * N * δ + 7 / δ = (4 * alpha * N * δ ^ 2 + 7) / δ := by
      field_simp
    rw [e1, e2]
    apply div_le_div_of_nonneg_right _ hsq.le
    have hPd : alpha * δ ^ 2 * (N - 1) * δ ≤ alpha * δ ^ 2 * (N - 1) * (1 / 2) :=
      mul_le_mul_of_nonneg_left hδ' hP
    have hN' : alpha * δ ^ 2 * (N - 1) ≤ alpha * δ ^ 2 * N := by
      have : 0 ≤ alpha * δ ^ 2 := by positivity
      nlinarith
    nlinarith
  · refine (norm_sum_e_le (fun n => f (m + n)) N).trans ?_
    have hs : 1 / 2 < √lam := by
      rw [show (1 : ℝ) / 2 = √((1 / 2) ^ 2) by rw [Real.sqrt_sq]; norm_num]
      exact Real.sqrt_lt_sqrt (by norm_num) (by linarith)
    have h7 : 0 ≤ 7 / √lam := by positivity
    have : (N : ℝ) ≤ 4 * alpha * N * √lam := by
      have : 2 ≤ 4 * alpha * √lam := by nlinarith
      nlinarith
    linarith

end LeanClassics.VanDerCorput
