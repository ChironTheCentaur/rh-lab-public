import Mathlib

open Real Finset

namespace HardyC1

/-- `‖k‖²` for a lattice point, as a natural number. -/
def nn (k : ℤ × ℤ) : ℕ := k.1.natAbs ^ 2 + k.2.natAbs ^ 2

theorem nn_cast (k : ℤ × ℤ) : (nn k : ℝ) = (k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2 := by
  unfold nn; push_cast
  rw [Nat.cast_natAbs, Nat.cast_natAbs, Int.cast_abs, Int.cast_abs, sq_abs, sq_abs]

theorem nn_eq_zero {k : ℤ × ℤ} : nn k = 0 ↔ k = 0 := by
  simp [nn, Prod.ext_iff]

/-- The square box `[-s, s]²`. -/
def box (s : ℕ) : Finset (ℤ × ℤ) := Icc (-(s:ℤ)) s ×ˢ Icc (-(s:ℤ)) s

theorem mem_box {s : ℕ} {k : ℤ × ℤ} : k ∈ box s ↔ k.1.natAbs ≤ s ∧ k.2.natAbs ≤ s := by
  simp only [box, mem_product, mem_Icc]; omega

theorem card_box (s : ℕ) : (box s).card = (2 * s + 1) ^ 2 := by
  rw [box, card_product, Int.card_Icc]
  have : ((s:ℤ) + 1 - -(s:ℤ)).toNat = 2 * s + 1 := by omega
  rw [this]; ring

theorem mem_box_of_nn_le {s : ℕ} {k : ℤ × ℤ} (h : nn k ≤ s ^ 2) : k ∈ box s := by
  rw [mem_box]; unfold nn at h
  constructor
  · by_contra h'; push Not at h'
    have : (s + 1) ^ 2 ≤ k.1.natAbs ^ 2 := Nat.pow_le_pow_left h' 2
    nlinarith
  · by_contra h'; push Not at h'
    have : (s + 1) ^ 2 ≤ k.2.natAbs ^ 2 := Nat.pow_le_pow_left h' 2
    nlinarith

theorem mem_box_sqrt {X : ℕ} {k : ℤ × ℤ} (h : nn k ≤ X) : k ∈ box (Nat.sqrt X) := by
  rw [mem_box]; unfold nn at h
  constructor <;> rw [Nat.le_sqrt'] <;> omega

/-- At most `9X` lattice points with `‖k‖² < X`, `X ≥ 1`. -/
theorem card_filter_lt_le (F : Finset (ℤ × ℤ)) {X : ℕ} (hX : 1 ≤ X) :
    ((F.filter fun k => nn k < X).card : ℝ) ≤ 9 * X := by
  have hsub : F.filter (fun k => nn k < X) ⊆ box (Nat.sqrt X) := by
    intro k hk; rw [mem_filter] at hk; exact mem_box_sqrt hk.2.le
  have h1 := card_le_card hsub
  rw [card_box] at h1
  have hs1 : 1 ≤ Nat.sqrt X := Nat.le_sqrt'.mpr (by simpa using hX)
  have hs2 := Nat.sqrt_le' X
  have : (2 * Nat.sqrt X + 1) ^ 2 ≤ 9 * X := by nlinarith
  exact_mod_cast h1.trans this

/-- The weight `‖k‖^{-3/2} e^{-π δ² ‖k‖²}` (zero at `k = 0`). -/
noncomputable def v (δ : ℝ) (k : ℤ × ℤ) : ℝ :=
  if k = 0 then 0 else (nn k : ℝ) ^ (-(3/4 : ℝ)) * exp (-π * δ ^ 2 * nn k)

theorem v_nonneg (δ : ℝ) (k : ℤ × ℤ) : 0 ≤ v δ k := by
  unfold v; split_ifs
  · exact le_rfl
  · exact mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (Real.exp_pos _).le

/-- weight is antitone in `‖k‖²`. -/
theorem v_le_of_le {δ : ℝ} {k : ℤ × ℤ} (hk : k ≠ 0) {y : ℝ} (hy : 0 < y) (hyk : y ≤ nn k) :
    v δ k ≤ y ^ (-(3/4 : ℝ)) * exp (-π * δ ^ 2 * y) := by
  unfold v; simp only [hk, ite_false]
  have hm := mul_le_mul_of_nonneg_left hyk (by positivity : 0 ≤ π * δ ^ 2)
  apply mul_le_mul (Real.rpow_le_rpow_of_nonpos hy hyk (by norm_num))
    (Real.exp_le_exp.mpr (by linarith))
    (Real.exp_pos _).le (Real.rpow_nonneg hy.le _)

theorem geom_aux (j : ℕ) : (4:ℝ) ^ j * exp (-(4 * π) * 2 ^ j) ≤ exp (-(4 * π)) := by
  have hj : (j : ℝ) ≤ 2 ^ j - 1 := by
    have : j + 1 ≤ 2 ^ j := Nat.lt_two_pow_self
    have : ((j + 1 : ℕ) : ℝ) ≤ ((2 ^ j : ℕ) : ℝ) := by exact_mod_cast this
    push_cast at this; linarith
  have h4 : (4:ℝ) ≤ exp (4 * π) := by
    have := Real.add_one_le_exp (4 * π); nlinarith [Real.pi_gt_three]
  have hpow : (4:ℝ) ^ j ≤ exp (4 * π) ^ j := pow_le_pow_left₀ (by norm_num) h4 j
  rw [← Real.exp_nat_mul] at hpow
  have : exp ((j:ℝ) * (4 * π)) ≤ exp ((2 ^ j - 1) * (4 * π)) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hj (by positivity))
  calc (4:ℝ) ^ j * exp (-(4 * π) * 2 ^ j) ≤ exp ((2 ^ j - 1) * (4 * π)) * exp (-(4 * π) * 2 ^ j) :=
        mul_le_mul_of_nonneg_right (hpow.trans this) (Real.exp_pos _).le
    _ = exp (-(4 * π)) := by rw [← Real.exp_add]; congr 1; ring

/-- One dyadic shell `M 2^j ≤ ‖k‖² < M 2^{j+1}` contributes at most `18 M^{1/4} e^{-4π} 2^{-j}`. -/
theorem shell_le {δ : ℝ} {M : ℕ} (hM : 1 ≤ M) (hδM : δ ^ 2 * M = 4) (F : Finset (ℤ × ℤ)) (j : ℕ)
    (hF : ∀ k ∈ F, k ≠ 0 ∧ M * 2 ^ j ≤ nn k ∧ nn k < M * 2 ^ (j + 1)) :
    ∑ k ∈ F, v δ k ≤ 18 * (M : ℝ) ^ (1/4 : ℝ) * exp (-(4 * π)) * (1/2) ^ j := by
  set y : ℝ := (M : ℝ) * 2 ^ j with hy
  have hM0 : (0:ℝ) < M := by exact_mod_cast hM
  have hy0 : 0 < y := by positivity
  have hcard : (F.card : ℝ) ≤ 9 * (M * 2 ^ (j + 1) : ℕ) := by
    have hF' : F.filter (fun k => nn k < M * 2 ^ (j + 1)) = F := filter_true_of_mem (fun k hk => (hF k hk).2.2)
    have := card_filter_lt_le F (X := M * 2 ^ (j + 1)) (Nat.one_le_iff_ne_zero.mpr (by positivity))
    rwa [hF'] at this
  have hterm : ∀ k ∈ F, v δ k ≤ y ^ (-(3/4 : ℝ)) * exp (-(4 * π) * 2 ^ j) := by
    intro k hk
    obtain ⟨hk0, hlo, -⟩ := hF k hk
    have hlo' : y ≤ nn k := by rw [hy]; exact_mod_cast hlo
    refine (v_le_of_le hk0 hy0 hlo').trans (le_of_eq ?_)
    congr 1; congr 1; rw [hy, ← hδM]; ring
  have hsum := sum_le_card_nsmul F (v δ) _ hterm
  rw [nsmul_eq_mul] at hsum
  have hpos : 0 ≤ y ^ (-(3/4 : ℝ)) * exp (-(4 * π) * 2 ^ j) := by positivity
  have h1 : ∑ k ∈ F, v δ k ≤ 9 * (M * 2 ^ (j + 1) : ℕ) * (y ^ (-(3/4 : ℝ)) * exp (-(4 * π) * 2 ^ j)) :=
    hsum.trans (mul_le_mul_of_nonneg_right hcard hpos)
  -- 9 · M 2^{j+1} · y^{-3/4} = 18 y^{1/4}, and y^{1/4} = M^{1/4} (2^j)^{1/4} ≤ M^{1/4} 2^j
  have hy14 : (M * 2 ^ (j + 1) : ℕ) * y ^ (-(3/4 : ℝ)) = 2 * y ^ (1/4 : ℝ) := by
    have : ((M * 2 ^ (j + 1) : ℕ) : ℝ) = 2 * y := by rw [hy]; push_cast; ring
    rw [this, mul_assoc]
    congr 1
    rw [show y * y ^ (-(3/4:ℝ)) = y ^ (1 + -(3/4:ℝ)) by rw [Real.rpow_add hy0, Real.rpow_one]]
    norm_num
  have h2j : ((2:ℝ) ^ j) ^ (1/4 : ℝ) ≤ 2 ^ j := by
    conv_rhs => rw [← Real.rpow_one ((2:ℝ) ^ j)]
    exact Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ (by norm_num)) (by norm_num)
  have hysplit : y ^ (1/4 : ℝ) = (M:ℝ) ^ (1/4 : ℝ) * ((2:ℝ) ^ j) ^ (1/4 : ℝ) := by
    rw [hy, Real.mul_rpow hM0.le (by positivity)]
  have hg := geom_aux j
  have h4 : (4:ℝ) ^ j = 2 ^ j * 2 ^ j := by rw [← mul_pow]; norm_num
  have hhalf : (1/2 : ℝ) ^ j * 2 ^ j = 1 := by rw [← mul_pow]; norm_num
  have hM14 : 0 ≤ (M:ℝ) ^ (1/4 : ℝ) := Real.rpow_nonneg hM0.le _
  have he : 0 ≤ exp (-(4 * π) * 2 ^ j) := (Real.exp_pos _).le
  calc ∑ k ∈ F, v δ k ≤ 9 * (M * 2 ^ (j + 1) : ℕ) * (y ^ (-(3/4 : ℝ)) * exp (-(4 * π) * 2 ^ j)) := h1
    _ = 18 * y ^ (1/4 : ℝ) * exp (-(4 * π) * 2 ^ j) := by
        rw [← mul_assoc, mul_assoc 9, hy14]; ring
    _ ≤ 18 * ((M:ℝ) ^ (1/4 : ℝ) * 2 ^ j) * exp (-(4 * π) * 2 ^ j) := by
        rw [hysplit]; gcongr
    _ = 18 * (M:ℝ) ^ (1/4 : ℝ) * (1/2) ^ j * ((4:ℝ) ^ j * exp (-(4 * π) * 2 ^ j)) := by
        rw [h4]
        linear_combination (-(18 * (M:ℝ) ^ (1/4:ℝ) * exp (-(4 * π) * 2 ^ j) * 2 ^ j)) * hhalf
    _ ≤ 18 * (M:ℝ) ^ (1/4 : ℝ) * (1/2) ^ j * exp (-(4 * π)) := by gcongr
    _ = 18 * (M : ℝ) ^ (1/4 : ℝ) * exp (-(4 * π)) * (1/2) ^ j := by ring

/-- **Tail.** With `δ² M = 4`, the lattice points with `‖k‖² > M` carry total weight `≤ 36 M^{1/4} e^{-4π}`. -/
theorem tail_le {δ : ℝ} {M : ℕ} (hM : 1 ≤ M) (hδM : δ ^ 2 * M = 4) (F : Finset (ℤ × ℤ)) :
    ∑ k ∈ F.filter (fun k => M < nn k), v δ k ≤ 36 * (M : ℝ) ^ (1/4 : ℝ) * exp (-(4 * π)) := by
  set G := F.filter (fun k => M < nn k)
  set g : ℤ × ℤ → ℕ := fun k => Nat.log 2 (nn k / M)
  rw [← sum_fiberwise_of_maps_to (g := g) (t := G.image g) (fun k hk => mem_image_of_mem g hk)]
  have hshell : ∀ j ∈ G.image g, ∑ k ∈ G.filter (fun k => g k = j), v δ k ≤
      18 * (M : ℝ) ^ (1/4 : ℝ) * exp (-(4 * π)) * (1/2) ^ j := by
    intro j _
    apply shell_le hM hδM
    intro k hk
    simp only [G, mem_filter] at hk
    obtain ⟨⟨-, hMk⟩, hj⟩ := hk
    have hk0 : k ≠ 0 := by
      intro h; rw [h] at hMk; simp [nn] at hMk
    have hq : 1 ≤ nn k / M := (Nat.one_le_div_iff (by omega)).mpr hMk.le
    have hlo : 2 ^ j ≤ nn k / M := by
      rw [← hj]; exact Nat.pow_log_le_self 2 (by omega)
    have hhi : nn k / M < 2 ^ (j + 1) := by
      rw [← hj]; exact Nat.lt_pow_succ_log_self (by norm_num) _
    refine ⟨hk0, ?_, ?_⟩
    · calc M * 2 ^ j ≤ M * (nn k / M) := Nat.mul_le_mul_left _ hlo
        _ ≤ nn k := Nat.mul_div_le (nn k) M
    · have h1 := Nat.lt_div_mul_add (a := nn k) (b := M) (by omega)
      have h2 : nn k / M + 1 ≤ 2 ^ (j + 1) := hhi
      nlinarith
  calc ∑ j ∈ G.image g, ∑ k ∈ G.filter (fun k => g k = j), v δ k
      ≤ ∑ j ∈ G.image g, 18 * (M : ℝ) ^ (1/4 : ℝ) * exp (-(4 * π)) * (1/2) ^ j := sum_le_sum hshell
    _ = 18 * (M : ℝ) ^ (1/4 : ℝ) * exp (-(4 * π)) * ∑ j ∈ G.image g, (1/2 : ℝ) ^ j := by
        rw [mul_sum]
    _ ≤ 18 * (M : ℝ) ^ (1/4 : ℝ) * exp (-(4 * π)) * 2 := by
        gcongr
        set n := (G.image g).sup id + 1
        have hsub : G.image g ⊆ range n := by
          intro j hj; rw [mem_range]
          exact Nat.lt_succ_of_le (le_sup (f := id) hj)
        exact (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans
          (sum_geometric_two_le n)
    _ = 36 * (M : ℝ) ^ (1/4 : ℝ) * exp (-(4 * π)) := by ring

/-- `‖k‖` for a lattice point. -/
noncomputable def lnorm (k : ℤ × ℤ) : ℝ := √((k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2)

/-- The `k`-th term of the smoothed Voronoi series (zero at `k = 0`). -/
noncomputable def w (δ R : ℝ) (k : ℤ × ℤ) : ℝ :=
  if k = 0 then 0 else
    lnorm k ^ (-(3/2 : ℝ)) * exp (-π * δ ^ 2 * lnorm k ^ 2) * cos (2 * π * R * lnorm k - 3 * π / 4)

theorem w_eq (δ R : ℝ) (k : ℤ × ℤ) : w δ R k = v δ k * cos (2 * π * R * √(nn k) - 3 * π / 4) := by
  unfold w v
  by_cases hk : k = 0
  · simp [hk]
  · simp only [hk, ite_false]
    have hl : lnorm k = √(nn k) := by rw [lnorm, nn_cast]
    have h0 : (0:ℝ) ≤ nn k := Nat.cast_nonneg _
    rw [hl, Real.sq_sqrt h0, Real.sqrt_eq_rpow, ← Real.rpow_mul h0]
    norm_num

theorem abs_w_le (δ R : ℝ) (k : ℤ × ℤ) : |w δ R k| ≤ v δ k := by
  rw [w_eq, abs_mul, abs_of_nonneg (v_nonneg δ k)]
  exact mul_le_of_le_one_right (v_nonneg δ k) (abs_cos_le_one _)

/-- the aligned set: `0 < ‖k‖² ≤ M`. -/
def Aset (M : ℕ) : Finset (ℤ × ℤ) := (box (Nat.sqrt M)).filter (fun k => k ≠ 0 ∧ nn k ≤ M)

theorem not_mem_Aset {M : ℕ} {k : ℤ × ℤ} (h : k ∉ Aset M) : k = 0 ∨ M < nn k := by
  by_contra h'
  push Not at h'
  exact h (mem_filter.mpr ⟨mem_box_sqrt h'.2, h'.1, h'.2⟩)

theorem sum_v_le {δ : ℝ} {M : ℕ} (hM : 1 ≤ M) (hδM : δ ^ 2 * M = 4) (F : Finset (ℤ × ℤ)) :
    ∑ k ∈ F, v δ k ≤ ∑ k ∈ box (Nat.sqrt M), v δ k + 36 * (M : ℝ) ^ (1/4 : ℝ) * exp (-(4 * π)) := by
  rw [← sum_filter_add_sum_filter_not F (fun k => M < nn k)]
  have h1 := tail_le hM hδM F
  have h2 : ∑ k ∈ F.filter (fun k => ¬ M < nn k), v δ k ≤ ∑ k ∈ box (Nat.sqrt M), v δ k := by
    apply sum_le_sum_of_subset_of_nonneg
    · intro k hk; rw [mem_filter] at hk; exact mem_box_sqrt (not_lt.mp hk.2)
    · intro k _ _; exact v_nonneg δ k
  linarith

theorem summable_v {δ : ℝ} {M : ℕ} (hM : 1 ≤ M) (hδM : δ ^ 2 * M = 4) : Summable (v δ) :=
  summable_of_sum_le (v_nonneg δ) (sum_v_le hM hδM)

theorem summable_w {δ : ℝ} {M : ℕ} (hM : 1 ≤ M) (hδM : δ ^ 2 * M = 4) (R : ℝ) : Summable (w δ R) :=
  Summable.of_norm_bounded (summable_v hM hδM) (fun k => by rw [Real.norm_eq_abs]; exact abs_w_le δ R k)

/-- **Lower bound** for the aligned weight: `∑_{0<‖k‖²≤M} v ≥ e^{-π} (M/4)^{1/4}`. -/
theorem lower_sum {δ : ℝ} {M : ℕ} (hM : 8 ≤ M) (hδM : δ ^ 2 * M = 4) :
    exp (-π) * ((M:ℝ) / 4) ^ (1/4 : ℝ) ≤ ∑ k ∈ Aset M, v δ k := by
  set s := Nat.sqrt (M / 8) with hs
  have hM0 : (0:ℝ) < M := by exact_mod_cast (by omega : 0 < M)
  have hs1 : 1 ≤ s := Nat.le_sqrt'.mpr (by omega)
  have hs2 : s ^ 2 ≤ M / 8 := Nat.sqrt_le' _
  have hs3 : M / 8 < (s + 1) ^ 2 := Nat.lt_succ_sqrt' _
  set Sm := (box s).erase 0
  have hsub : Sm ⊆ Aset M := by
    intro k hk
    rw [mem_erase] at hk
    have hb := mem_box.mp hk.2
    have hnn : nn k ≤ M := by
      unfold nn
      have : k.1.natAbs ^ 2 ≤ s ^ 2 := Nat.pow_le_pow_left hb.1 2
      have : k.2.natAbs ^ 2 ≤ s ^ 2 := Nat.pow_le_pow_left hb.2 2
      omega
    exact mem_filter.mpr ⟨mem_box_sqrt hnn, hk.1, hnn⟩
  have hterm : ∀ k ∈ Sm, ((M:ℝ) / 4) ^ (-(3/4 : ℝ)) * exp (-π) ≤ v δ k := by
    intro k hk
    rw [mem_erase] at hk
    have hb := mem_box.mp hk.2
    have hnn4 : 4 * nn k ≤ M := by
      unfold nn
      have : k.1.natAbs ^ 2 ≤ s ^ 2 := Nat.pow_le_pow_left hb.1 2
      have : k.2.natAbs ^ 2 ≤ s ^ 2 := Nat.pow_le_pow_left hb.2 2
      omega
    have hnn1 : 1 ≤ nn k := Nat.one_le_iff_ne_zero.mpr (fun h => hk.1 (nn_eq_zero.mp h))
    have hr4 : (nn k : ℝ) ≤ M / 4 := by
      have : ((4 * nn k : ℕ) : ℝ) ≤ M := by exact_mod_cast hnn4
      push_cast at this; linarith
    have hr1 : (1:ℝ) ≤ nn k := by exact_mod_cast hnn1
    unfold v; simp only [hk.1, ite_false]
    apply mul_le_mul (Real.rpow_le_rpow_of_nonpos (by linarith) hr4 (by norm_num))
      (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le (Real.rpow_nonneg (by linarith) _)
    have : δ ^ 2 * nn k ≤ 1 := by
      have := mul_le_mul_of_nonneg_left hr4 (sq_nonneg δ)
      linarith
    nlinarith [Real.pi_pos]
  have hcard : (M:ℝ) / 4 ≤ Sm.card := by
    have hc : Sm.card = (2 * s + 1) ^ 2 - 1 := by
      rw [card_erase_of_mem (mem_box.mpr ⟨by simp, by simp⟩), card_box]
    have hM8 : M < 8 * (M / 8 + 1) := by omega
    have : M ≤ 4 * ((2 * s + 1) ^ 2 - 1) := by
      have h1 : 2 * (s + 1) ^ 2 ≤ (2 * s + 1) ^ 2 - 1 := by
        have : 2 * (s + 1) ^ 2 + 1 ≤ (2 * s + 1) ^ 2 := by nlinarith
        omega
      nlinarith
    rw [hc]
    have : (M:ℝ) ≤ ((4 * ((2 * s + 1) ^ 2 - 1) : ℕ) : ℝ) := by exact_mod_cast this
    push_cast [Nat.cast_mul] at this ⊢
    rw [Nat.cast_sub (by nlinarith)] at this ⊢
    push_cast at this ⊢
    linarith
  have hsum := card_nsmul_le_sum Sm (v δ) _ hterm
  rw [nsmul_eq_mul] at hsum
  have hpos : 0 ≤ ((M:ℝ) / 4) ^ (-(3/4 : ℝ)) * exp (-π) := by positivity
  have hx : ((M:ℝ) / 4) * ((M:ℝ) / 4) ^ (-(3/4 : ℝ)) = ((M:ℝ) / 4) ^ (1/4 : ℝ) := by
    rw [show ((M:ℝ) / 4) * ((M:ℝ) / 4) ^ (-(3/4:ℝ)) = ((M:ℝ) / 4) ^ (1 + -(3/4:ℝ)) by
      rw [Real.rpow_add (by positivity), Real.rpow_one]]
    norm_num
  calc exp (-π) * ((M:ℝ) / 4) ^ (1/4 : ℝ) = ((M:ℝ) / 4) * (((M:ℝ) / 4) ^ (-(3/4 : ℝ)) * exp (-π)) := by
        rw [← mul_assoc, hx, mul_comm]
    _ ≤ Sm.card * (((M:ℝ) / 4) ^ (-(3/4 : ℝ)) * exp (-π)) := mul_le_mul_of_nonneg_right hcard hpos
    _ ≤ ∑ k ∈ Sm, v δ k := hsum
    _ ≤ ∑ k ∈ Aset M, v δ k :=
        sum_le_sum_of_subset_of_nonneg hsub (fun k _ _ => v_nonneg δ k)

/-- `cos(2πx - 3π/4) ≤ -1/2` when `x` is within `1/64` of an integer. -/
theorem cos_aligned {x : ℝ} {m : ℤ} (h : |x - m| ≤ 1 / 64) : cos (2 * π * x - 3 * π / 4) ≤ -1 / 2 := by
  have hper : cos (2 * π * x - 3 * π / 4) = cos (2 * π * (x - m) - 3 * π / 4) := by
    rw [show 2 * π * x - 3 * π / 4 = (2 * π * (x - m) - 3 * π / 4) + (m : ℤ) * (2 * π) by ring]
    exact Real.cos_add_int_mul_two_pi _ m
  have h34 : cos (3 * π / 4) = -(√2 / 2) := by
    rw [show 3 * π / 4 = π - π / 4 by ring, Real.cos_pi_sub, Real.cos_pi_div_four]
  have hlip := Real.abs_cos_sub_cos_le (2 * π * (x - m) - 3 * π / 4) (-(3 * π / 4))
  rw [Real.cos_neg, h34] at hlip
  have hd : |2 * π * (x - m) - 3 * π / 4 - -(3 * π / 4)| ≤ 2 * π / 64 := by
    rw [show 2 * π * (x - m) - 3 * π / 4 - -(3 * π / 4) = 2 * π * (x - m) by ring, abs_mul,
      abs_of_pos (by positivity)]
    calc 2 * π * |x - m| ≤ 2 * π * (1 / 64) := mul_le_mul_of_nonneg_left h (by positivity)
      _ = 2 * π / 64 := by ring
  have hs2 : (1.4 : ℝ) ≤ √2 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have hpi := Real.pi_lt_four
  rw [hper]
  have := (abs_le.mp (hlip.trans hd)).2
  linarith

/-- **Main sum.** If `q R₂ √(i+1)` is within `1/64` of an integer for every `i < M`, then at `R = q R₂` the smoothed
Voronoi series is at most `-(1/120) (M/4)^{1/4}`. -/
theorem main_sum_le {M : ℕ} (hM : 8 ≤ M) {δ : ℝ} (hδM : δ ^ 2 * M = 4) {R₂ : ℝ} {q : ℕ}
    (hq : ∀ i < M, ∃ m : ℤ, |(q : ℝ) * (R₂ * √((i : ℝ) + 1)) - m| ≤ 1 / 64) :
    ∑' k, w δ (q * R₂) k ≤ -(1 / 120) * ((M : ℝ) / 4) ^ (1/4 : ℝ) := by
  have hM1 : 1 ≤ M := by omega
  set A := Aset M
  set R := (q : ℝ) * R₂
  -- split the series into the aligned part and the rest
  have hsw := summable_w hM1 hδM R
  set g : ℤ × ℤ → ℝ := fun k => if k ∈ A then 0 else w δ R k
  set f : ℤ × ℤ → ℝ := fun k => if k ∈ A then w δ R k else 0
  have hfg : w δ R = f + g := by
    funext k; simp only [f, g, Pi.add_apply]; split_ifs <;> simp
  have hsf : Summable f := summable_of_ne_finset_zero (s := A) (fun k hk => by simp [f, hk])
  have hsg : Summable g := by
    have : g = w δ R - f := by rw [hfg]; abel
    rw [this]; exact hsw.sub hsf
  have htf : ∑' k, f k = ∑ k ∈ A, w δ R k := by
    rw [tsum_eq_sum (s := A) (fun k hk => by simp [f, hk])]
    exact sum_congr rfl (fun k hk => by simp [f, hk])
  -- aligned terms are ≤ -v/2
  have halign : ∀ k ∈ A, w δ R k ≤ -(1/2) * v δ k := by
    intro k hk
    have hk' := (mem_filter.mp hk).2
    have hn1 : 1 ≤ nn k := Nat.one_le_iff_ne_zero.mpr (fun h => hk'.1 (nn_eq_zero.mp h))
    obtain ⟨m, hm⟩ := hq (nn k - 1) (by omega)
    have hcast : ((nn k - 1 : ℕ) : ℝ) + 1 = nn k := by
      rw [Nat.cast_sub hn1]; push_cast; ring
    rw [hcast] at hm
    have hc := cos_aligned (x := R * √(nn k)) (m := m) (by
      simpa [R, mul_assoc] using hm)
    rw [w_eq, show 2 * π * R * √(nn k) = 2 * π * (R * √(nn k)) by ring]
    have := mul_le_mul_of_nonneg_left hc (v_nonneg δ k)
    linarith
  have hA : ∑ k ∈ A, w δ R k ≤ -(1/2) * ∑ k ∈ A, v δ k := by
    rw [mul_sum]; exact sum_le_sum halign
  -- the rest is bounded by the tail
  have htg : ∑' k, g k ≤ 36 * (M : ℝ) ^ (1/4 : ℝ) * exp (-(4 * π)) := by
    refine hsg.tsum_le_of_sum_le (fun F => ?_)
    refine le_trans ?_ (tail_le hM1 hδM F)
    rw [sum_filter]
    refine sum_le_sum (fun k _ => ?_)
    simp only [g]
    by_cases hkA : k ∈ A
    · simp only [hkA, ite_true]; split_ifs
      · exact v_nonneg δ k
      · exact le_rfl
    · simp only [hkA, ite_false]
      rcases not_mem_Aset hkA with h0 | hlt
      · simp [h0, w]
        split_ifs <;> simp [v_nonneg]
      · simp only [hlt, ite_true]
        exact (le_abs_self _).trans (abs_w_le δ R k)
  have hlow := lower_sum (δ := δ) hM hδM
  -- numerics
  have hM0 : (0:ℝ) < M := by exact_mod_cast (by omega : 0 < M)
  have hM14 : (M : ℝ) ^ (1/4 : ℝ) ≤ 2 * ((M : ℝ) / 4) ^ (1/4 : ℝ) := by
    rw [Real.div_rpow hM0.le (by norm_num)]
    have h4 : (4:ℝ) ^ (1/4 : ℝ) ≤ 2 := by
      have h2 : (4:ℝ) ^ (1/2 : ℝ) = 2 := by
        rw [← Real.sqrt_eq_rpow, show (4:ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [← h2]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    have h40 : 0 < (4:ℝ) ^ (1/4 : ℝ) := by positivity
    rw [mul_div_assoc', le_div_iff₀ h40]
    have := Real.rpow_nonneg hM0.le (1/4 : ℝ)
    nlinarith
  have he1 : 1 / 55 ≤ exp (-π) := by
    have h1 : exp π ≤ 55 := by
      have := Real.exp_one_lt_d9
      have h4 : exp π ≤ exp 4 := Real.exp_le_exp.mpr Real.pi_lt_four.le
      have h5 : exp (4:ℝ) = exp 1 ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
      have h6 : exp 1 ^ 4 ≤ (2.7182818286:ℝ) ^ 4 := pow_le_pow_left₀ (Real.exp_pos 1).le this.le 4
      norm_num at h6
      linarith
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (Real.exp_pos π) h1
  have he4 : exp (-(4 * π)) ≤ 1 / 150000 := by
    have h1 : 150000 ≤ exp (4 * π) := by
      have := Real.exp_one_gt_d9
      have h4 : exp 12 ≤ exp (4 * π) := Real.exp_le_exp.mpr (by linarith [Real.pi_gt_three])
      have h5 : exp (12:ℝ) = exp 1 ^ 12 := by rw [← Real.exp_nat_mul]; norm_num
      have h6 : (2.7182818283:ℝ) ^ 12 ≤ exp 1 ^ 12 := pow_le_pow_left₀ (by norm_num) this.le 12
      norm_num at h6
      linarith
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by norm_num) h1
  have hX : 0 ≤ ((M : ℝ) / 4) ^ (1/4 : ℝ) := by positivity
  rw [hfg]; simp only [Pi.add_apply]; rw [hsf.tsum_add hsg, htf]
  nlinarith [Real.exp_pos (-(4 * π))]

end HardyC1
