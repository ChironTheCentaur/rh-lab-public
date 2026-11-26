import ConnesCvS.TailBoundX3
import ConnesCvS.CountGram

/-!
# Connes x = 3, rung XL-6 part b: the count `n_−(O_N − 4/5) ≤ m` for every `N` from one 100 × 100 low block

Indices `1 ≤ j ≤ 100` form the low block
`L`, `100 < k ≤ N` the tail `T`. With `ν = 4/5`, `s = 97/100 − ν = 17/100`:

* tail: `Σ_{T×T} O z z ≥ (97/100) Σ_T z²` (`TailBoundX3.tail_bound`, `NU3_100`);
* cross: `2 z_k u_k ≥ −u_k²/s − s z_k²`, `u_k = Σ_{j∈L} O_jk y_j` (AM-GM, no inverse);
* coupling: for `k > 100 ≥ j`, `O_jk = −2 g_k(j) b_j + 2 b_k h_k(j)` (`oddM_cross`), `|b_k| ≤ B_MAX`, and
  `(a + b)² ≤ (17/10) a² + (17/7) b²`, so by `CountGram.gram_g`, `gram_h`:
  `Σ_{k∈T} u_k² ≤ s Σ_{i,j∈L} (40 b_i b_j gG_ij + C2 hH_ij) y_i y_j`, `C2 = (400/7) B_MAX²`, for every `N`.

So `Σ O x x − ν Σ x² + Σ_r (w_r·x)² ≥ Σ_{L×L} Yr y y + Σ_r (w_r·y)²` with
`Yr_ij = O_ij − ν[i=j] − 40 b_i b_j gG_ij − C2 hH_ij`, a fixed 100 × 100 matrix. `LowPD w` (that form plus the rank-`m`
term is positive definite on `L`) is the only input; part c (the integer certificate) proves it for the concrete `w`.

| Lean name | statement |
|---|---|
| `oddM_symm` | `O_jk = O_kj` for `j, k ≥ 1` |
| `oddM_cross` | `O_jk = −2 g_k(j) b_j + 2 b_k h_k(j)` for `1 ≤ j ≤ 100 < k` |
| `coupling` | `Σ_{100<k≤N} (Σ_{j≤100} O_jk y_j)² ≤ (17/100) Σ_{i,j≤100} (40 b_i b_j gG_ij + C2 hH_ij) y_i y_j`, every `N` |
| `Yr`, `LowPD` | the low-block matrix and the named Prop (positive definiteness of `Yr + Σ_r w_r w_rᵀ` on `L`) |
| **`count_nat`** | `LowPD w` ⇒ for every `N` and `x ≠ 0` on `{1..N}`: `0 < Σ O x x − (4/5) Σ x² + Σ_r (w_r·x)²` (C1 of `Lehmann.lehmann`) |
| **`count_int`** | the same over `WindowSign.pos N ⊆ ℤ`, the indexing of `OddPD` |

No `sorry`, no new axiom.
-/

open Real Finset

noncomputable section

namespace ConnesCvS.CountX3

open ConnesCvS WindowSign WeilCvSX3 EntryBoundsX3 TailBoundX3 CountGram

/-! ## The odd block on `ℕ` indices -/

theorem oddM_symm {j k : ℕ} (hj : 1 ≤ j) (hk : 1 ≤ k) : oddM aW3 bW3 j k = oddM aW3 bW3 k j := by
  rw [oddM_nat hj hk, oddM_nat hk hj]
  by_cases h : j = k
  · subst h; rfl
  · rw [if_neg h, if_neg (Ne.symm h)]
    have h1 : (j : ℝ) - k ≠ 0 := sub_ne_zero.2 (by exact_mod_cast h)
    have h2 : (k : ℝ) - j ≠ 0 := sub_ne_zero.2 (by exact_mod_cast (Ne.symm h))
    have h3 : (j : ℝ) + k ≠ 0 := by have : (1 : ℝ) ≤ j := by exact_mod_cast hj
                                    have : (1 : ℝ) ≤ k := by exact_mod_cast hk
                                    linarith
    have h4 : (k : ℝ) + j ≠ 0 := by rw [add_comm]; exact h3
    field_simp
    ring

lemma kk_cast {k : ℕ} (hk : 100 < k) : kk 100 (k - 101) = (k : ℝ) := by
  unfold kk; rw [Nat.cast_sub (by omega)]; push_cast; ring

theorem oddM_cross {j k : ℕ} (hj1 : 1 ≤ j) (hj : j ≤ 100) (hk : 100 < k) :
    oddM aW3 bW3 j k = -2 * cg 100 (k - 101) j * bPos3 j + 2 * bPos3 k * ch 100 (k - 101) j := by
  rw [oddM_nat hj1 (by omega), if_neg (by omega)]
  unfold cg ch
  rw [kk_cast hk]
  have hjr : (1 : ℝ) ≤ j := by exact_mod_cast hj1
  have hjk : (j : ℝ) < k := by exact_mod_cast (show j < k by omega)
  have h1 : (j : ℝ) - k ≠ 0 := by linarith
  have h3 : (j : ℝ) + k ≠ 0 := by linarith
  have h5 : (k : ℝ) ^ 2 - (j : ℝ) ^ 2 ≠ 0 := by nlinarith
  field_simp
  ring

/-! ## The coupling -/

/-- `C2 = (400/7) B_MAX²` (`= (1 + 1/η) 4 B_MAX²/s` at `η = 7/10`, `s = 17/100`). -/
def C2 : ℝ := 400 / 7 * BMAX3 ^ 2

lemma amgm7 (a b : ℝ) : (a + b) ^ 2 ≤ 17 / 10 * a ^ 2 + 17 / 7 * b ^ 2 := by
  nlinarith [sq_nonneg (7 * a - 10 * b)]

lemma sum_Ioc_shift (N : ℕ) (F : ℕ → ℝ) : ∑ k ∈ Ioc 100 N, F k = ∑ t ∈ range (N - 100), F (t + 101) := by
  symm
  refine sum_nbij' (fun t => t + 101) (fun k => k - 101) ?_ ?_ ?_ ?_ ?_
  · intro t ht; simp only [mem_coe, mem_range, mem_Ioc] at ht ⊢; omega
  · intro k hk; simp only [mem_coe, mem_range, mem_Ioc] at hk ⊢; omega
  · intro t _; simp
  · intro k hk; simp only [mem_coe, mem_Ioc] at hk; omega
  · intro t _; rfl

theorem coupling (N : ℕ) (y : ℕ → ℝ) :
    ∑ k ∈ Ioc (100 : ℕ) N, (∑ j ∈ Icc (1 : ℕ) 100, oddM aW3 bW3 j k * y j) ^ 2 ≤
      17 / 100 * ∑ i ∈ Icc (1 : ℕ) 100, ∑ j ∈ Icc (1 : ℕ) 100,
        (40 * bPos3 i * bPos3 j * gG 100 i j + C2 * hH 100 i j) * y i * y j := by
  rw [sum_Ioc_shift]
  set v : ℕ → ℝ := fun j => bPos3 j * y j
  have hb : ∀ t : ℕ, bPos3 (t + 101) ^ 2 ≤ BMAX3 ^ 2 := by
    intro t
    have h := abs_bW3_le ((t + 101 : ℕ) : ℤ)
    rw [bW3_nat] at h
    have h0 : 0 ≤ BMAX3 := by unfold BMAX3; norm_num
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h 2
  have hterm : ∀ t : ℕ, (∑ j ∈ Icc (1 : ℕ) 100, oddM aW3 bW3 j ((t + 101 : ℕ) : ℤ) * y j) ^ 2 ≤
      68 / 10 * (∑ j ∈ Icc (1 : ℕ) 100, cg 100 t j * v j) ^ 2 + 68 / 7 * BMAX3 ^ 2 * (∑ j ∈ Icc (1 : ℕ) 100, ch 100 t j * y j) ^ 2 := by
    intro t
    have e : ∑ j ∈ Icc (1 : ℕ) 100, oddM aW3 bW3 j ((t + 101 : ℕ) : ℤ) * y j =
        -2 * (∑ j ∈ Icc (1 : ℕ) 100, cg 100 t j * v j) + 2 * bPos3 (t + 101) * (∑ j ∈ Icc (1 : ℕ) 100, ch 100 t j * y j) := by
      rw [mul_sum, mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun j hj => ?_
      obtain ⟨h1, h2⟩ := mem_Icc.1 hj
      rw [oddM_cross h1 h2 (by omega), show t + 101 - 101 = t by omega]
      simp only [v]; ring
    rw [e]
    have := amgm7 (-2 * (∑ j ∈ Icc (1 : ℕ) 100, cg 100 t j * v j)) (2 * bPos3 (t + 101) * (∑ j ∈ Icc (1 : ℕ) 100, ch 100 t j * y j))
    have hq := mul_le_mul_of_nonneg_right (hb t) (sq_nonneg (∑ j ∈ Icc (1 : ℕ) 100, ch 100 t j * y j))
    nlinarith
  have hg := gram_g (J := 100) v (N - 100)
  have hh := gram_h (J := 100) y (N - 100)
  calc ∑ t ∈ range (N - 100), (∑ j ∈ Icc (1 : ℕ) 100, oddM aW3 bW3 j ((t + 101 : ℕ) : ℤ) * y j) ^ 2
      ≤ ∑ t ∈ range (N - 100), (68 / 10 * (∑ j ∈ Icc (1 : ℕ) 100, cg 100 t j * v j) ^ 2 +
          68 / 7 * BMAX3 ^ 2 * (∑ j ∈ Icc (1 : ℕ) 100, ch 100 t j * y j) ^ 2) := sum_le_sum fun t _ => hterm t
    _ = 68 / 10 * ∑ t ∈ range (N - 100), (∑ j ∈ Icc (1 : ℕ) 100, cg 100 t j * v j) ^ 2 +
          68 / 7 * BMAX3 ^ 2 * ∑ t ∈ range (N - 100), (∑ j ∈ Icc (1 : ℕ) 100, ch 100 t j * y j) ^ 2 := by
        rw [sum_add_distrib, mul_sum, mul_sum]
    _ ≤ 68 / 10 * ∑ i ∈ Icc (1 : ℕ) 100, ∑ j ∈ Icc (1 : ℕ) 100, v i * v j * gG 100 i j +
          68 / 7 * BMAX3 ^ 2 * ∑ i ∈ Icc (1 : ℕ) 100, ∑ j ∈ Icc (1 : ℕ) 100, y i * y j * hH 100 i j := by
        have h0 : 0 ≤ 68 / 7 * BMAX3 ^ 2 := by positivity
        nlinarith
    _ = _ := by
        rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib]
        refine sum_congr rfl fun i _ => ?_
        rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib]
        refine sum_congr rfl fun j _ => ?_
        simp only [v, C2]; ring

/-! ## The low block and the count -/

/-- The low-block matrix `Yr_ij = O_ij − ν[i=j] − 40 b_i b_j gG_ij − C2 hH_ij`, `1 ≤ i, j ≤ 100`. -/
def Yr (i j : ℕ) : ℝ :=
  oddM aW3 bW3 i j - (if i = j then 4 / 5 else 0) - 40 * bPos3 i * bPos3 j * gG 100 i j - C2 * hH 100 i j

/-- **The low-block certificate as a named Prop**: `Yr + Σ_r w_r w_rᵀ` is positive definite on `{1, …, 100}`. -/
def LowPD {m : ℕ} (w : Fin m → ℕ → ℝ) : Prop :=
  ∀ y : ℕ → ℝ, (∃ j ∈ Icc (1 : ℕ) 100, y j ≠ 0) →
    0 < ∑ i ∈ Icc (1 : ℕ) 100, ∑ j ∈ Icc (1 : ℕ) 100, Yr i j * y i * y j + ∑ r, (∑ j ∈ Icc (1 : ℕ) 100, w r j * y j) ^ 2

lemma sum_restrict (N : ℕ) (x : ℕ → ℝ) (f : ℕ → ℝ → ℝ) (hf : ∀ j, f j 0 = 0) :
    ∑ j ∈ Icc (1 : ℕ) N, f j (x j) = ∑ j ∈ Icc (1 : ℕ) 100 ∪ Ioc (100 : ℕ) N, f j (if j ≤ N then x j else 0) := by
  have hsub : Icc (1 : ℕ) N ⊆ Icc (1 : ℕ) 100 ∪ Ioc (100 : ℕ) N := by
    intro j hj; simp only [mem_union, mem_Icc, mem_Ioc] at hj ⊢; omega
  rw [← sum_subset hsub]
  · refine sum_congr rfl fun j hj => ?_
    rw [if_pos (mem_Icc.1 hj).2]
  · intro j _ hj
    have : ¬ j ≤ N := by
      intro h; apply hj; simp only [mem_Icc]
      simp only [mem_union, mem_Icc, mem_Ioc] at *; omega
    rw [if_neg this, hf]

lemma disj (N : ℕ) : Disjoint (Icc (1 : ℕ) 100) (Ioc (100 : ℕ) N) := by
  rw [Finset.disjoint_left]; intro j h1 h2; simp only [mem_Icc, mem_Ioc] at h1 h2; omega

/-- **The count at x = 3 for every `N` (ℕ indices), given `LowPD w`.** -/
theorem count_nat {m : ℕ} (w : Fin m → ℕ → ℝ) (hw : ∀ r j, 100 < j → w r j = 0) (hX : LowPD w)
    (N : ℕ) (x : ℕ → ℝ) (hx : ∃ j ∈ Icc (1 : ℕ) N, x j ≠ 0) :
    0 < ∑ j ∈ Icc (1 : ℕ) N, ∑ k ∈ Icc (1 : ℕ) N, oddM aW3 bW3 j k * x j * x k - 4 / 5 * ∑ j ∈ Icc (1 : ℕ) N, x j ^ 2 +
      ∑ r, (∑ j ∈ Icc (1 : ℕ) N, w r j * x j) ^ 2 := by
  set L := Icc (1 : ℕ) 100
  set T := Ioc (100 : ℕ) N
  set y : ℕ → ℝ := fun j => if j ≤ N then x j else 0 with hydef
  set K : ℕ → ℕ → ℝ := fun j k => oddM aW3 bW3 j k
  -- move everything to L ∪ T
  have e2 : ∑ j ∈ Icc (1 : ℕ) N, x j ^ 2 = ∑ j ∈ L, y j ^ 2 + ∑ j ∈ T, y j ^ 2 := by
    rw [sum_restrict N x (fun _ a => a ^ 2) (fun _ => by ring), sum_union (disj N)]
  have ew : ∀ r, ∑ j ∈ Icc (1 : ℕ) N, w r j * x j = ∑ j ∈ L, w r j * y j := by
    intro r
    rw [sum_restrict N x (fun j a => w r j * a) (fun _ => by ring), sum_union (disj N)]
    have : ∑ j ∈ T, w r j * y j = 0 :=
      sum_eq_zero fun j hj => by rw [hw r j (mem_Ioc.1 hj).1, zero_mul]
    rw [this, add_zero]
  have eQ : ∑ j ∈ Icc (1 : ℕ) N, ∑ k ∈ Icc (1 : ℕ) N, K j k * x j * x k =
      ∑ j ∈ L ∪ T, ∑ k ∈ L ∪ T, K j k * y j * y k := by
    rw [sum_restrict N x (fun j a => ∑ k ∈ Icc (1 : ℕ) N, K j k * a * x k) (fun _ => by simp)]
    refine sum_congr rfl fun j _ => ?_
    exact sum_restrict N x (fun k a => K j k * y j * a) (fun _ => by ring)
  have hd : Disjoint L T := disj N
  rw [eQ, e2]
  simp only [ew]
  simp only [sum_union hd, sum_add_distrib]
  -- the four blocks
  set A := ∑ j ∈ L, ∑ k ∈ L, K j k * y j * y k
  set D := ∑ j ∈ T, ∑ k ∈ T, K j k * y j * y k
  set u : ℕ → ℝ := fun k => ∑ j ∈ L, K j k * y j
  have hC1 : ∑ j ∈ L, ∑ k ∈ T, K j k * y j * y k = ∑ k ∈ T, y k * u k := by
    rw [sum_comm]; refine sum_congr rfl fun k _ => ?_
    simp only [u]; rw [mul_sum]; exact sum_congr rfl fun j _ => by ring
  have hC2 : ∑ j ∈ T, ∑ k ∈ L, K j k * y j * y k = ∑ k ∈ T, y k * u k := by
    refine sum_congr rfl fun k hk => ?_
    simp only [u]; rw [mul_sum]; refine sum_congr rfl fun j hj => ?_
    have h1 : 1 ≤ k := by have := (mem_Ioc.1 hk).1; omega
    have h2 : 1 ≤ j := (mem_Icc.1 hj).1
    simp only [K]; rw [oddM_symm h1 h2]; ring
  rw [hC1, hC2]
  -- tail
  have hD : 97 / 100 * ∑ j ∈ T, y j ^ 2 ≤ D := by
    have h := tail_bound (le_refl 100) T (fun j hj => (mem_Ioc.1 hj).1) y
    have h0 : 0 ≤ ∑ j ∈ T, y j ^ 2 := sum_nonneg fun j _ => sq_nonneg _
    nlinarith [NU3_100]
  -- AM-GM on the cross term
  have hAM : ∀ k, -(u k ^ 2) / (17 / 100) - 17 / 100 * y k ^ 2 ≤ 2 * (y k * u k) := by
    intro k; nlinarith [sq_nonneg (u k + 17 / 100 * y k)]
  have hcross : -(∑ k ∈ T, u k ^ 2) / (17 / 100) - 17 / 100 * ∑ k ∈ T, y k ^ 2 ≤ 2 * ∑ k ∈ T, y k * u k := by
    have := sum_le_sum fun k (_ : k ∈ T) => hAM k
    rw [sum_sub_distrib, ← sum_div, ← mul_sum, ← mul_sum, sum_neg_distrib] at this
    exact this
  -- coupling
  have hcp := coupling N y
  -- the low form
  set Gm := ∑ i ∈ L, ∑ j ∈ L, (40 * bPos3 i * bPos3 j * gG 100 i j + C2 * hH 100 i j) * y i * y j
  have hlow : ∑ i ∈ L, ∑ j ∈ L, Yr i j * y i * y j = A - 4 / 5 * ∑ j ∈ L, y j ^ 2 - Gm := by
    simp only [Yr, A, Gm, K]
    rw [mul_sum, ← sum_sub_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun i hi => ?_
    have hdiag : ∑ j ∈ L, (if i = j then (4 / 5 : ℝ) else 0) * y i * y j = 4 / 5 * y i ^ 2 := by
      rw [sum_eq_single_of_mem i hi (fun j _ hne => by rw [if_neg (Ne.symm hne)]; ring), if_pos rfl]; ring
    rw [← hdiag, ← sum_sub_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun j _ => by ring
  have hT0 : 0 ≤ ∑ j ∈ T, y j ^ 2 := sum_nonneg fun j _ => sq_nonneg _
  by_cases hy : ∃ j ∈ L, y j ≠ 0
  · have hX' := hX y hy
    rw [hlow] at hX'
    nlinarith
  · push Not at hy
    have hu : ∀ k, u k = 0 := fun k => sum_eq_zero fun j hj => by rw [hy j hj]; ring
    have hA : A = 0 := sum_eq_zero fun j hj => by rw [hy j hj]; simp
    have hW : ∀ r, ∑ j ∈ L, w r j * y j = 0 := fun r => sum_eq_zero fun j hj => by rw [hy j hj, mul_zero]
    have hL0 : ∑ j ∈ L, y j ^ 2 = 0 := sum_eq_zero fun j hj => by rw [hy j hj]; ring
    obtain ⟨j0, hj0, hxj0⟩ := hx
    have hj0T : j0 ∈ T := by
      obtain ⟨a1, a2⟩ := mem_Icc.1 hj0
      by_contra hn
      have : j0 ∈ L := by simp only [L, T, mem_Icc, mem_Ioc] at hn ⊢; omega
      have := hy j0 this
      simp only [y, if_pos a2] at this
      exact hxj0 this
    have hpos : 0 < ∑ j ∈ T, y j ^ 2 := by
      refine sum_pos' (fun j _ => sq_nonneg _) ⟨j0, hj0T, ?_⟩
      have : y j0 = x j0 := by simp only [y, if_pos (mem_Icc.1 hj0).2]
      rw [this]; positivity
    simp only [hu, hA, hW, hL0, mul_zero, sum_const_zero]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sum_const_zero]
    nlinarith

lemma pos_eq_map (N : ℕ) : pos N = (Icc (1 : ℕ) N).map ⟨Nat.cast, Nat.cast_injective⟩ := by
  ext j; simp only [pos, mem_Icc, mem_map, Function.Embedding.coeFn_mk]
  constructor
  · intro h; exact ⟨j.toNat, by omega, by omega⟩
  · rintro ⟨n, hn, rfl⟩; omega

/-- **The count at x = 3 for every `N` (the `ℤ` indexing of `WindowSign.OddPD`), given `LowPD w`.** -/
theorem count_int {m : ℕ} (w : Fin m → ℕ → ℝ) (hw : ∀ r j, 100 < j → w r j = 0) (hX : LowPD w)
    (N : ℕ) (x : ℤ → ℝ) (hx : ∃ j ∈ pos N, x j ≠ 0) :
    0 < ∑ j ∈ pos N, ∑ k ∈ pos N, oddM aW3 bW3 j k * x j * x k - 4 / 5 * ∑ j ∈ pos N, x j ^ 2 +
      ∑ r, (∑ j ∈ pos N, w r j.toNat * x j) ^ 2 := by
  have h := count_nat w hw hX N (fun n => x n) (by
    obtain ⟨j, hj, hxj⟩ := hx
    rw [pos_eq_map, mem_map] at hj
    obtain ⟨n, hn, rfl⟩ := hj
    exact ⟨n, hn, hxj⟩)
  simp only [pos_eq_map, sum_map, Function.Embedding.coeFn_mk, Int.toNat_natCast]
  exact h

end ConnesCvS.CountX3
