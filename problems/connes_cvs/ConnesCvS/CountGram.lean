import Mathlib

/-!
# Connes x = 3, rung XL-6 part a: the coupling Gram matrices in closed form (generic in the cutoff `J`)

Nothing here depends on Connes's
matrix. For a cutoff `J` and indices `1 ≤ j, l ≤ J`, with `k = t + J + 1` running over `k > J`:

* `g_k(j) = k/(k² − j²)`, `h_k(j) = j/(k² − j²)`;
* `T(j) = Σ_{k > J} 1/(k² − j²) = (1/2j) Σ_{m = J−j+1}^{J+j} 1/m` (`hasSum_rk`, telescoping with step `2j`);
* off the diagonal the Gram sums are exact: `Σ_k g_k(j) g_k(l) = (j² T(j) − l² T(l))/(j² − l²)` and
  `Σ_k h_k(j) h_k(l) = j l (T(j) − T(l))/(j² − l²)` (partial fractions);
* on the diagonal they are bounded: `Σ_k g_k(j)² ≤ T(j)/2 + zb(j)`, `Σ_k h_k(j)² ≤ zb(j) − T(j)/2`,
  `zb(j) = (1/(2J+1−2j) + 1/(2J+1+2j))/2` (from `1/m² ≤ 1/(m − 1/2) − 1/(m + 1/2)`).

| Lean name | statement |
|---|---|
| `tele` | `Σ_{t<n} (f t − f (t+p)) = Σ_{t<p} f t − Σ_{t<p} f (t+n)` |
| `hasSum_tele` | `f → 0`, terms `≥ 0`: `HasSum (f t − f (t+p)) (Σ_{t<p} f t)` |
| `gram_le` | generic: exact off-diagonal sums + bounded diagonal sums give `Σ_{t<n} (Σ_j c_t(j) v_j)² ≤ Σ_{j,l} v_j v_l Bd_jl` |
| **`gram_g`** | `Σ_{t<n} (Σ_{j=1}^J g_{t+J+1}(j) v_j)² ≤ Σ_{j,l} v_j v_l gG J j l`, every `n`, every `v` |
| **`gram_h`** | the same with `h` and `hH J j l` |

No `sorry`, no new axiom.
-/

open Finset Filter Topology

noncomputable section

namespace ConnesCvS.CountGram

/-! ## Telescoping -/

lemma tele (f : ℕ → ℝ) (p n : ℕ) :
    ∑ t ∈ range n, (f t - f (t + p)) = ∑ t ∈ range p, f t - ∑ t ∈ range p, f (t + n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih]
    have h1 := sum_range_succ (fun t => f (t + n)) p
    have h2 := sum_range_succ' (fun t => f (t + n)) p
    have e : ∀ t, f (t + 1 + n) = f (t + (n + 1)) := fun t => by rw [add_assoc, add_comm 1 n]
    simp only [e, zero_add] at h2
    rw [show p + n = n + p by ring] at h1
    linarith

lemma hasSum_tele {f : ℕ → ℝ} {p : ℕ} (hf : Tendsto f atTop (𝓝 0)) (hnn : ∀ t, 0 ≤ f t - f (t + p)) :
    HasSum (fun t => f t - f (t + p)) (∑ t ∈ range p, f t) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg hnn]
  simp_rw [tele]
  have h0 : Tendsto (fun n => ∑ t ∈ range p, f (t + n)) atTop (𝓝 0) := by
    have := tendsto_finsetSum (range p) (fun t _ => hf.comp (tendsto_add_atTop_nat t))
    simp only [sum_const_zero] at this
    refine this.congr fun n => ?_
    exact sum_congr rfl fun t _ => by simp [Function.comp, add_comm]
  simpa using (tendsto_const_nhds (x := ∑ t ∈ range p, f t)).sub h0

/-- `1/(t + c) → 0`. -/
lemma tendsto_inv_add {c : ℝ} : Tendsto (fun t : ℕ => 1 / ((t : ℝ) + c)) atTop (𝓝 0) := by
  have h := (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add (tendsto_const_nhds (x := c))
  refine (h.inv_tendsto_atTop).congr fun t => ?_
  simp [one_div]

/-! ## The sums `T(j)` -/

/-- `k = t + J + 1`. -/
def kk (J t : ℕ) : ℝ := (t : ℝ) + J + 1

/-- `1/(k² − j²)`. -/
def rk (J j t : ℕ) : ℝ := 1 / (kk J t ^ 2 - (j : ℝ) ^ 2)

/-- `T(j) = (1/2j) Σ_{m = J−j+1}^{J+j} 1/m`. -/
def Tg (J j : ℕ) : ℝ := (∑ t ∈ range (2 * j), 1 / ((t : ℝ) + J + 1 - j)) / (2 * j)

lemma kk_sub_pos {J j : ℕ} (hj : j ≤ J) (t : ℕ) : 1 ≤ kk J t - j := by
  have : (j : ℝ) ≤ J := by exact_mod_cast hj
  unfold kk; have := (Nat.cast_nonneg t : (0 : ℝ) ≤ t); linarith

lemma kk_add_pos {J j : ℕ} (t : ℕ) : 1 ≤ kk J t + j := by
  unfold kk; have := (Nat.cast_nonneg t : (0 : ℝ) ≤ t); have := (Nat.cast_nonneg j : (0 : ℝ) ≤ j)
  have := (Nat.cast_nonneg J : (0 : ℝ) ≤ J); linarith

lemma den_pos {J j : ℕ} (hj : j ≤ J) (t : ℕ) : 0 < kk J t ^ 2 - (j : ℝ) ^ 2 := by
  have h1 := kk_sub_pos hj t; have h2 := kk_add_pos (j := j) (J := J) t
  have : kk J t ^ 2 - (j : ℝ) ^ 2 = (kk J t - j) * (kk J t + j) := by ring
  rw [this]; positivity

lemma rk_nonneg {J j : ℕ} (hj : j ≤ J) (t : ℕ) : 0 ≤ rk J j t := by
  unfold rk; exact (one_div_pos.2 (den_pos hj t)).le

theorem hasSum_rk {J j : ℕ} (hj1 : 1 ≤ j) (hj : j ≤ J) : HasSum (rk J j) (Tg J j) := by
  set f : ℕ → ℝ := fun t => 1 / ((t : ℝ) + J + 1 - j)
  have hfpos : ∀ t : ℕ, 0 < (t : ℝ) + J + 1 - j := fun t => by
    have := kk_sub_pos hj t; unfold kk at this; linarith
  have hjpos : (0 : ℝ) < j := by exact_mod_cast hj1
  have key : ∀ t, f t - f (t + 2 * j) = 2 * j * rk J j t := by
    intro t
    have a1 := hfpos t
    have a2 := hfpos (t + 2 * j)
    have a3 := den_pos hj t
    simp only [f, rk]; push_cast at a2 ⊢
    rw [div_sub_div _ _ a1.ne' a2.ne', mul_one_div, div_eq_div_iff (mul_pos a1 a2).ne' a3.ne']
    unfold kk; ring
  have hf : Tendsto f atTop (𝓝 0) := by
    have := tendsto_inv_add (c := (J : ℝ) + 1 - j)
    refine this.congr fun t => ?_
    simp only [f]; ring_nf
  have hnn : ∀ t, 0 ≤ f t - f (t + 2 * j) := fun t => by
    rw [key t]; exact mul_nonneg (by positivity) (rk_nonneg hj t)
  have h := (hasSum_tele hf hnn).div_const (2 * j)
  have e : (fun t => (f t - f (t + 2 * j)) / (2 * j)) = rk J j := by
    funext t; rw [key t]; field_simp
  rw [e] at h
  exact h

/-! ## The diagonal majorant -/

/-- `1/((t + c)² − 1/4) = 1/(t + c − 1/2) − 1/(t + c + 1/2)` summed: `1/(c − 1/2)` for `c ≥ 1`. -/
theorem hasSum_quarter {c : ℝ} (hc : 1 ≤ c) :
    HasSum (fun t : ℕ => 1 / (((t : ℝ) + c) ^ 2 - 1 / 4)) (1 / (c - 1 / 2)) := by
  set f : ℕ → ℝ := fun t => 1 / ((t : ℝ) + (c - 1 / 2))
  have hp : ∀ t : ℕ, 0 < (t : ℝ) + (c - 1 / 2) := fun t => by
    have := (Nat.cast_nonneg t : (0 : ℝ) ≤ t); linarith
  have key : ∀ t, f t - f (t + 1) = 1 / (((t : ℝ) + c) ^ 2 - 1 / 4) := by
    intro t
    have a1 := hp t; have a2 := hp (t + 1)
    have a3 : 0 < ((t : ℝ) + c) ^ 2 - 1 / 4 := by
      have : ((t : ℝ) + c) ^ 2 - 1 / 4 = ((t : ℝ) + (c - 1 / 2)) * ((t : ℝ) + (c - 1 / 2) + 1) := by ring
      rw [this]; positivity
    simp only [f]; push_cast at a2 ⊢
    rw [div_sub_div _ _ a1.ne' a2.ne', div_eq_div_iff (mul_pos a1 a2).ne' a3.ne']
    ring
  have hnn : ∀ t, 0 ≤ f t - f (t + 1) := fun t => by
    rw [key t]
    have : 0 < ((t : ℝ) + c) ^ 2 - 1 / 4 := by
      have := (Nat.cast_nonneg t : (0 : ℝ) ≤ t); nlinarith
    positivity
  have h := hasSum_tele (tendsto_inv_add (c := c - 1 / 2)) hnn
  simp only [key, range_one, sum_singleton, f, Nat.cast_zero, zero_add] at h
  exact h

/-- `zb(j) = (1/(2J+1−2j) + 1/(2J+1+2j))/2`. -/
def zb (J j : ℕ) : ℝ := (1 / (2 * (J : ℝ) + 1 - 2 * j) + 1 / (2 * (J : ℝ) + 1 + 2 * j)) / 2

/-- The two telescoping majorants, summed: `Σ_t [1/((k−j)² − 1/4) + 1/((k+j)² − 1/4)]/4 = zb(j)`. -/
theorem hasSum_psi {J j : ℕ} (hj : j ≤ J) :
    HasSum (fun t => (1 / ((kk J t - j) ^ 2 - 1 / 4) + 1 / ((kk J t + j) ^ 2 - 1 / 4)) / 4) (zb J j) := by
  have hJ : (j : ℝ) ≤ J := by exact_mod_cast hj
  have h1 := hasSum_quarter (c := (J : ℝ) + 1 - j) (by linarith)
  have h2 := hasSum_quarter (c := (J : ℝ) + 1 + j) (by have := (Nat.cast_nonneg j : (0 : ℝ) ≤ j); linarith)
  have h := (h1.add h2).div_const 4
  have e : (1 / ((J : ℝ) + 1 - j - 1 / 2) + 1 / ((J : ℝ) + 1 + j - 1 / 2)) / 4 = zb J j := by
    unfold zb
    have a1 : (0 : ℝ) < 2 * J + 1 - 2 * j := by linarith
    have a2 : (0 : ℝ) < 2 * J + 1 + 2 * j := by have := (Nat.cast_nonneg j : (0 : ℝ) ≤ j); linarith
    have b1 : (J : ℝ) + 1 - j - 1 / 2 = (2 * J + 1 - 2 * j) / 2 := by ring
    have b2 : (J : ℝ) + 1 + j - 1 / 2 = (2 * J + 1 + 2 * j) / 2 := by ring
    rw [b1, b2]; field_simp; ring
  rw [e] at h
  refine h.congr_fun ?_
  · intro t; simp only [kk]; ring_nf

/-! ## The generic Gram bound -/

/-- **Generic Gram bound.** Exact off-diagonal sums and bounded diagonal sums give, for every `n` and `v`,
`Σ_{t<n} (Σ_{j∈I} c_t(j) v_j)² ≤ Σ_{j,l∈I} v_j v_l Bd_jl`. -/
theorem gram_le (I : Finset ℕ) (c : ℕ → ℕ → ℝ) (Bd : ℕ → ℕ → ℝ)
    (hoff : ∀ j ∈ I, ∀ l ∈ I, j ≠ l → HasSum (fun t => c t j * c t l) (Bd j l))
    (hdiag : ∀ j ∈ I, ∃ s, HasSum (fun t => c t j * c t j) s ∧ s ≤ Bd j j)
    (v : ℕ → ℝ) (n : ℕ) :
    ∑ t ∈ range n, (∑ j ∈ I, c t j * v j) ^ 2 ≤ ∑ j ∈ I, ∑ l ∈ I, v j * v l * Bd j l := by
  classical
  -- the actual sums
  have hS : ∀ j ∈ I, ∀ l ∈ I, ∃ s, HasSum (fun t => c t j * c t l) s ∧ v j * v l * s ≤ v j * v l * Bd j l := by
    intro j hj l hl
    by_cases h : j = l
    · subst h
      obtain ⟨s, hs, hle⟩ := hdiag j hj
      exact ⟨s, hs, by nlinarith [mul_self_nonneg (v j)]⟩
    · exact ⟨Bd j l, hoff j hj l hl h, le_refl _⟩
  choose! s hs hle using hS
  have expand : ∀ t, (∑ j ∈ I, c t j * v j) ^ 2 = ∑ j ∈ I, ∑ l ∈ I, v j * v l * (c t j * c t l) := by
    intro t
    rw [sq, sum_mul_sum]
    exact sum_congr rfl fun j _ => sum_congr rfl fun l _ => by ring
  have hsum : HasSum (fun t => (∑ j ∈ I, c t j * v j) ^ 2) (∑ j ∈ I, ∑ l ∈ I, v j * v l * s j l) := by
    simp_rw [expand]
    exact hasSum_sum fun j hj => hasSum_sum fun l hl => (hs j hj l hl).mul_left _
  calc ∑ t ∈ range n, (∑ j ∈ I, c t j * v j) ^ 2 ≤ ∑ j ∈ I, ∑ l ∈ I, v j * v l * s j l :=
        sum_le_hasSum _ (fun t _ => sq_nonneg _) hsum
    _ ≤ _ := sum_le_sum fun j hj => sum_le_sum fun l hl => hle j hj l hl

/-! ## The two Gram matrices -/

/-- `g_k(j) = k/(k² − j²)`. -/
def cg (J t j : ℕ) : ℝ := kk J t / (kk J t ^ 2 - (j : ℝ) ^ 2)

/-- `h_k(j) = j/(k² − j²)`. -/
def ch (J t j : ℕ) : ℝ := (j : ℝ) / (kk J t ^ 2 - (j : ℝ) ^ 2)

/-- The Gram bound for `g`: exact off the diagonal, `T/2 + zb` on it. -/
def gG (J j l : ℕ) : ℝ :=
  if j = l then Tg J j / 2 + zb J j else ((j : ℝ) ^ 2 * Tg J j - (l : ℝ) ^ 2 * Tg J l) / ((j : ℝ) ^ 2 - (l : ℝ) ^ 2)

/-- The Gram bound for `h`: exact off the diagonal, `zb − T/2` on it. -/
def hH (J j l : ℕ) : ℝ :=
  if j = l then zb J j - Tg J j / 2 else (j : ℝ) * l * (Tg J j - Tg J l) / ((j : ℝ) ^ 2 - (l : ℝ) ^ 2)

lemma sq_ne {j l : ℕ} (h : j ≠ l) : (j : ℝ) ^ 2 - (l : ℝ) ^ 2 ≠ 0 := by
  intro h0
  have : (j : ℝ) ^ 2 = (l : ℝ) ^ 2 := by linarith
  have := (sq_eq_sq₀ (Nat.cast_nonneg j) (Nat.cast_nonneg l)).1 this
  exact h (by exact_mod_cast this)

/-- The diagonal identity: `(k/(k²−j²))² = (1/2)/(k²−j²) + (1/(k−j)² + 1/(k+j)²)/4`. -/
lemma diag_id {J j : ℕ} (hj : j ≤ J) (t : ℕ) :
    cg J t j * cg J t j = rk J j t / 2 + (1 / (kk J t - j) ^ 2 + 1 / (kk J t + j) ^ 2) / 4 ∧
    ch J t j * ch J t j = (1 / (kk J t - j) ^ 2 + 1 / (kk J t + j) ^ 2) / 4 - rk J j t / 2 := by
  have a1 := kk_sub_pos hj t; have a2 := kk_add_pos (j := j) (J := J) t
  have e : kk J t ^ 2 - (j : ℝ) ^ 2 = (kk J t - j) * (kk J t + j) := by ring
  unfold cg ch rk
  rw [e]
  have b1 : kk J t - j ≠ 0 := by linarith
  have b2 : kk J t + j ≠ 0 := by linarith
  constructor <;> (field_simp; ring)

lemma quarter_le {a : ℝ} (ha : 1 ≤ a) : 1 / a ^ 2 ≤ 1 / (a ^ 2 - 1 / 4) := by
  apply one_div_le_one_div_of_le (by nlinarith) (by linarith)

theorem gram_g {J : ℕ} (v : ℕ → ℝ) (n : ℕ) :
    ∑ t ∈ range n, (∑ j ∈ Icc 1 J, cg J t j * v j) ^ 2 ≤ ∑ j ∈ Icc 1 J, ∑ l ∈ Icc 1 J, v j * v l * gG J j l := by
  refine gram_le _ (cg J) (gG J) ?_ ?_ v n
  · intro j hj l hl hne
    obtain ⟨hj1, hjJ⟩ := mem_Icc.1 hj
    obtain ⟨hl1, hlJ⟩ := mem_Icc.1 hl
    have h := (((hasSum_rk hj1 hjJ).mul_left ((j : ℝ) ^ 2)).sub ((hasSum_rk hl1 hlJ).mul_left ((l : ℝ) ^ 2))).div_const
      ((j : ℝ) ^ 2 - (l : ℝ) ^ 2)
    rw [gG, if_neg hne]
    refine h.congr_fun fun t => ?_
    have d1 := den_pos hjJ t; have d2 := den_pos hlJ t; have d3 := sq_ne hne
    unfold cg rk
    field_simp
    ring
  · intro j hj
    obtain ⟨hj1, hjJ⟩ := mem_Icc.1 hj
    have hmaj := ((hasSum_rk hj1 hjJ).div_const 2).add (hasSum_psi hjJ)
    have hsumm : Summable fun t => cg J t j * cg J t j := by
      refine Summable.of_nonneg_of_le (fun t => mul_self_nonneg _) (fun t => ?_) hmaj.summable
      rw [(diag_id hjJ t).1]
      have := quarter_le (kk_sub_pos hjJ t); have := quarter_le (kk_add_pos (j := j) (J := J) t)
      linarith
    refine ⟨_, hsumm.hasSum, ?_⟩
    rw [gG, if_pos rfl]
    refine hasSum_le (fun t => ?_) hsumm.hasSum hmaj
    rw [(diag_id hjJ t).1]
    have := quarter_le (kk_sub_pos hjJ t); have := quarter_le (kk_add_pos (j := j) (J := J) t)
    linarith

theorem gram_h {J : ℕ} (v : ℕ → ℝ) (n : ℕ) :
    ∑ t ∈ range n, (∑ j ∈ Icc 1 J, ch J t j * v j) ^ 2 ≤ ∑ j ∈ Icc 1 J, ∑ l ∈ Icc 1 J, v j * v l * hH J j l := by
  refine gram_le _ (ch J) (hH J) ?_ ?_ v n
  · intro j hj l hl hne
    obtain ⟨hj1, hjJ⟩ := mem_Icc.1 hj
    obtain ⟨hl1, hlJ⟩ := mem_Icc.1 hl
    have h := (((hasSum_rk hj1 hjJ).sub (hasSum_rk hl1 hlJ)).mul_left ((j : ℝ) * l)).div_const
      ((j : ℝ) ^ 2 - (l : ℝ) ^ 2)
    rw [hH, if_neg hne]
    refine h.congr_fun fun t => ?_
    have d1 := den_pos hjJ t; have d2 := den_pos hlJ t; have d3 := sq_ne hne
    unfold ch rk
    field_simp
    ring
  · intro j hj
    obtain ⟨hj1, hjJ⟩ := mem_Icc.1 hj
    have hmaj := (hasSum_psi hjJ).sub ((hasSum_rk hj1 hjJ).div_const 2)
    have hsumm : Summable fun t => ch J t j * ch J t j := by
      refine Summable.of_nonneg_of_le (fun t => mul_self_nonneg _) (fun t => ?_) hmaj.summable
      rw [(diag_id hjJ t).2]
      have := quarter_le (kk_sub_pos hjJ t); have := quarter_le (kk_add_pos (j := j) (J := J) t)
      linarith
    refine ⟨_, hsumm.hasSum, ?_⟩
    rw [hH, if_pos rfl]
    refine hasSum_le (fun t => ?_) hsumm.hasSum hmaj
    rw [(diag_id hjJ t).2]
    have := quarter_le (kk_sub_pos hjJ t); have := quarter_le (kk_add_pos (j := j) (J := J) t)
    linarith

end ConnesCvS.CountGram
