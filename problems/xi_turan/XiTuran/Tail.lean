import XiTuran.Cells

/-!
# `N3 < 0` for `u ≥ 3/10`: the first theta term dominates

With `x = πe^{4u}` (`= Y 0 u`), write `Φ^{(k)} = A_k + T_k` where `A_k = e^u q_k(x) e^{−x}` is the
`n = 1` term and `T_k` the rest. Exactly (a polynomial identity checked by `ring`),

  `N3(A) = e^{3u} e^{−3x} P(x)`,  `P(x) = q_3 q_0² − 3q_2q_1q_0 + 2q_1³ = −64x⁴(8x³ − 36x² + 42x − 45)`,

and `−P(x) ≥ 64x⁷` for `x ≥ 10`. With `M_k = e^u e^{−x} S_k x^{k+2}` (`S_k` the sum of `|coefficients|`
of `q_k`), `|A_k| ≤ M_k` and `|T_k| ≤ ε M_k` for `ε = 2048 e^{−3x}` (terms `n ≥ 2` decay like
`n^{10} e^{−n²x}`). A cubic perturbation bound then gives
`N3(Φ) ≤ e^{3u}e^{−3x}(P(x) + 7ε Σ x⁹)`, `Σ = S_3S_0² + 3S_2S_1S_0 + 2S_1³ = 1059374`, and
`7 · 2048 · 1059374 · x² e^{−3x} < 64` for `x ≥ 10` (from `e^{3x} ≥ (3x)^{30}/30!`).
-/

open Real Set

namespace XiTuran

open DeBruijnNewman

/-! ### Polynomial facts -/

lemma abs_pev_le_pow : ∀ (p : List ℤ) {x : ℝ}, 1 ≤ x → |pev p x| ≤ pabs p * x ^ (p.length - 1)
  | [], x, _ => by simp
  | [c], x, _ => by simp [pabs, Nat.cast_natAbs]
  | c :: d :: cs, x, hx => by
    have ih := abs_pev_le_pow (d :: cs) hx
    simp only [pev_cons, pabs, List.map_cons, List.sum_cons, List.length_cons] at ih ⊢
    have hx0 : 0 ≤ x := by linarith
    have hpow : (1 : ℝ) ≤ x ^ (cs.length + 1) := one_le_pow₀ hx
    have e3 : x * |(d : ℝ) + x * pev cs x| ≤
        x * (((d.natAbs + (cs.map Int.natAbs).sum : ℕ) : ℝ) * x ^ (cs.length + 1 - 1)) := by
      gcongr
    rw [Nat.add_sub_cancel] at e3
    rw [Nat.add_sub_cancel]
    have e4 : ((c.natAbs : ℕ) : ℝ) = |(c : ℝ)| := by rw [Nat.cast_natAbs, Int.cast_abs]
    calc |(c : ℝ) + x * ((d : ℝ) + x * pev cs x)| ≤ |(c : ℝ)| + x * |(d : ℝ) + x * pev cs x| := by
          refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_of_nonneg hx0]
      _ ≤ |(c : ℝ)| * x ^ (cs.length + 1) +
          x * (((d.natAbs + (cs.map Int.natAbs).sum : ℕ) : ℝ) * x ^ cs.length) :=
          add_le_add (le_mul_of_one_le_right (abs_nonneg _) hpow) e3
      _ = _ := by rw [pow_succ]; push_cast; rw [e4]; ring

lemma q0_eq : q 0 = [0, -3, 2] := rfl
lemma q1_eq : q 1 = [0, -15, 30, -8] := by decide
lemma q2_eq : q 2 = [0, -75, 330, -224, 32] := by decide
lemma q3_eq : q 3 = [0, -375, 3270, -4232, 1440, -128] := by decide

lemma pabs_q : pabs (q 0) = 5 ∧ pabs (q 1) = 53 ∧ pabs (q 2) = 661 ∧ pabs (q 3) = 9445 := by
  decide

lemma length_q (k : ℕ) (hk : k ≤ 3) : (q k).length - 1 = k + 2 := by
  interval_cases k <;> decide

/-- `P(x) = q_3 q_0² − 3 q_2 q_1 q_0 + 2 q_1³ = −64x⁴(8x³ − 36x² + 42x − 45)`. -/
lemma P_eq (x : ℝ) :
    pev (q 3) x * pev (q 0) x ^ 2 - 3 * pev (q 2) x * pev (q 1) x * pev (q 0) x + 2 * pev (q 1) x ^ 3 =
      -64 * x ^ 4 * (8 * x ^ 3 - 36 * x ^ 2 + 42 * x - 45) := by
  rw [q0_eq, q1_eq, q2_eq, q3_eq]; simp only [pev_cons, pev_nil]; push_cast; ring

lemma neg_P_ge {x : ℝ} (hx : 10 ≤ x) : 64 * x ^ 7 ≤ 64 * x ^ 4 * (8 * x ^ 3 - 36 * x ^ 2 + 42 * x - 45) := by
  obtain ⟨t, ht, rfl⟩ : ∃ t, 0 ≤ t ∧ x = 10 + t := ⟨x - 10, by linarith, by ring⟩
  have : 0 ≤ 448 * t ^ 7 + 29056 * t ^ 6 + 805248 * t ^ 5 + 12355520 * t ^ 4 + 113292800 * t ^ 3 +
      620352000 * t ^ 2 + 1876480000 * t + 2416000000 := by positivity
  nlinarith [this]

/-! ### The cubic perturbation bound -/

lemma triple_perturb {a b c x y z A B C ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (ha : |a| ≤ A) (hb : |b| ≤ B) (hc : |c| ≤ C)
    (hx : |x - a| ≤ ε * A) (hy : |y - b| ≤ ε * B) (hz : |z - c| ≤ ε * C) :
    |x * y * z - a * b * c| ≤ 7 * ε * (A * B * C) := by
  have hA : 0 ≤ A := (abs_nonneg _).trans ha
  have hB : 0 ≤ B := (abs_nonneg _).trans hb
  have hC : 0 ≤ C := (abs_nonneg _).trans hc
  have hy2 : |y| ≤ 2 * B := by
    have := abs_sub_abs_le_abs_sub y b; nlinarith
  have hz2 : |z| ≤ 2 * C := by
    have := abs_sub_abs_le_abs_sub z c; nlinarith
  have e : x * y * z - a * b * c = (x - a) * y * z + a * (y - b) * z + a * b * (z - c) := by ring
  rw [e]
  refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
  simp only [abs_mul]
  have t1 : |x - a| * |y| * |z| ≤ (ε * A) * (2 * B) * (2 * C) := by gcongr
  have t2 : |a| * |y - b| * |z| ≤ A * (ε * B) * (2 * C) := by gcongr
  have t3 : |a| * |b| * |z - c| ≤ A * B * (ε * C) := by gcongr
  nlinarith [t1, t2, t3]

/-! ### The omitted terms `n ≥ 2` -/

lemma Y_eq (n : ℕ) (u : ℝ) : Y n u = ((n : ℝ) + 1) ^ 2 * Y 0 u := by
  unfold Y; push_cast; ring

/-- `m^{10} e^{−m² x} ≤ 1024 e^{−4x} 2^{−(m−2)}` for `m = n + 2`, `x ≥ 10`. -/
lemma pow_ten_mul_exp_le (n : ℕ) {x : ℝ} (hx : 10 ≤ x) :
    ((n : ℝ) + 2) ^ 10 * exp (-(((n : ℝ) + 2) ^ 2 * x)) ≤ 1024 * exp (-(4 * x)) * (1 / 2) ^ n := by
  have hn : (0 : ℝ) ≤ n := n.cast_nonneg
  -- (m/2)^10 ≤ e^{5n}
  have h1 : ((n : ℝ) + 2) / 2 ≤ exp (n / 2) := by
    have := add_one_le_exp ((n : ℝ) / 2); linarith
  have h2 : ((n : ℝ) + 2) ^ 10 ≤ 1024 * exp (5 * n) := by
    have := pow_le_pow_left₀ (by positivity) h1 10
    rw [div_pow, ← exp_nat_mul] at this
    have e : ((10 : ℕ) : ℝ) * (n / 2) = 5 * n := by push_cast; ring
    rw [e] at this
    norm_num at this ⊢
    linarith
  -- e^{−m² x} ≤ e^{−4x} e^{−40 n}
  have h3 : exp (-(((n : ℝ) + 2) ^ 2 * x)) ≤ exp (-(4 * x)) * exp (-(40 * n)) := by
    rw [← exp_add, exp_le_exp]
    nlinarith [mul_nonneg hn (by linarith : (0 : ℝ) ≤ x - 10), mul_nonneg (mul_nonneg hn hn) (by linarith : (0 : ℝ) ≤ x)]
  -- e^{−35 n} ≤ 2^{−n}
  have h4 : exp (-(35 * (n : ℝ))) ≤ (1 / 2) ^ n := by
    have : exp (-(35 * (n : ℝ))) = exp (-35) ^ n := by rw [← exp_nat_mul]; ring_nf
    rw [this]
    refine pow_le_pow_left₀ (exp_pos _).le ?_ n
    have := add_one_le_exp (35 : ℝ)
    rw [exp_neg, inv_le_comm₀ (exp_pos _) (by norm_num)]; linarith
  calc ((n : ℝ) + 2) ^ 10 * exp (-(((n : ℝ) + 2) ^ 2 * x))
      ≤ (1024 * exp (5 * n)) * (exp (-(4 * x)) * exp (-(40 * n))) := by
        gcongr
    _ = 1024 * exp (-(4 * x)) * exp (-(35 * (n : ℝ))) := by
        rw [mul_assoc 1024, mul_comm (exp (5 * (n : ℝ))), mul_assoc, ← exp_add]; ring_nf
    _ ≤ 1024 * exp (-(4 * x)) * (1 / 2) ^ n := by gcongr

/-- `|Φ^{(k)} − A_k| ≤ 2048 e^{−3x} · e^u e^{−x} S_k x^{k+2}` for `k ≤ 3`, `x = Y 0 u ≥ 10`. -/
lemma abs_G_sub_term_le (k : ℕ) (hk : k ≤ 3) {u : ℝ} (hx : 10 ≤ Y 0 u) :
    |phiD k u - term (q k) 0 u| ≤
      2048 * exp (-(3 * Y 0 u)) * (exp u * exp (-Y 0 u) * (pabs (q k) * Y 0 u ^ (k + 2))) := by
  set x := Y 0 u
  set S : ℝ := ((pabs (q k) : ℕ) : ℝ)
  have hS : 0 ≤ S := by positivity
  have hx1 : 1 ≤ x := by linarith
  have hsplit := (summable_term (q k) u).sum_add_tsum_nat_add 1
  unfold phiD G
  rw [← hsplit, Finset.sum_range_one, add_sub_cancel_left]
  set c := exp u * S * x ^ (k + 2) * 1024 * exp (-(4 * x))
  have hb : ∀ n, ‖term (q k) (n + 1) u‖ ≤ c * (1 / 2) ^ n := fun n => by
    rw [Real.norm_eq_abs]
    unfold term
    rw [abs_mul, abs_mul, abs_of_pos (exp_pos _), abs_of_pos (exp_pos _)]
    have hYn : Y (n + 1) u = ((n : ℝ) + 2) ^ 2 * x := by rw [Y_eq]; push_cast; ring
    have hm1 : (1 : ℝ) ≤ ((n : ℝ) + 2) ^ 2 := by nlinarith [n.cast_nonneg (α := ℝ)]
    have hY1 : 1 ≤ Y (n + 1) u := by rw [hYn]; nlinarith
    have hp := abs_pev_le_pow (q k) hY1
    rw [length_q k hk, hYn] at hp
    rw [hYn]
    have hm : ((n : ℝ) + 2) ^ (2 * (k + 2)) ≤ ((n : ℝ) + 2) ^ 10 :=
      pow_le_pow_right₀ (by have := n.cast_nonneg (α := ℝ); linarith) (by omega)
    have hpt := pow_ten_mul_exp_le n hx
    calc exp u * |pev (q k) (((n : ℝ) + 2) ^ 2 * x)| * exp (-(((n : ℝ) + 2) ^ 2 * x))
        ≤ exp u * (S * (((n : ℝ) + 2) ^ 2 * x) ^ (k + 2)) * exp (-(((n : ℝ) + 2) ^ 2 * x)) := by
          gcongr
      _ = exp u * S * x ^ (k + 2) * (((n : ℝ) + 2) ^ (2 * (k + 2)) *
            exp (-(((n : ℝ) + 2) ^ 2 * x))) := by rw [mul_pow, ← pow_mul]; ring
      _ ≤ exp u * S * x ^ (k + 2) * (((n : ℝ) + 2) ^ 10 * exp (-(((n : ℝ) + 2) ^ 2 * x))) := by
          gcongr
      _ ≤ exp u * S * x ^ (k + 2) * (1024 * exp (-(4 * x)) * (1 / 2) ^ n) := by gcongr
      _ = c * (1 / 2) ^ n := by simp only [c]; ring
  have hgs : Summable fun n : ℕ => c * (1 / 2 : ℝ) ^ n :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left c
  have hsn : Summable fun n => ‖term (q k) (n + 1) u‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hb hgs
  have h1 := norm_tsum_le_tsum_norm hsn
  have h2 := Summable.tsum_le_tsum hb hsn hgs
  rw [tsum_mul_left, tsum_geometric_two] at h2
  rw [← Real.norm_eq_abs]
  refine h1.trans (h2.trans (le_of_eq ?_))
  simp only [c]
  have : exp (-(4 * x)) = exp (-(3 * x)) * exp (-x) := by rw [← exp_add]; ring_nf
  rw [this]; ring

/-! ### Assembly -/

lemma Y0_ge_ten {u : ℝ} (hu : 3 / 10 ≤ u) : 10 ≤ Y 0 u := by
  unfold Y
  have h1 : exp (6 / 5 : ℝ) ≤ exp (4 * u) := exp_le_exp.mpr (by linarith)
  have h2 : (3.29 : ℝ) ≤ exp (6 / 5) := by
    have := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 6 / 5) 5
    norm_num [Finset.sum_range_succ, Nat.factorial] at this
    linarith
  have := pi_gt_d2
  push_cast
  nlinarith

lemma x_sq_mul_exp_le {x : ℝ} (hx : 10 ≤ x) :
    7 * 2048 * 1059374 * (x ^ 2 * exp (-(3 * x))) < 64 := by
  have hE := pow_div_factorial_le_exp (3 * x) (by linarith) 30
  have hEpos := exp_pos (3 * x)
  have hx0 : 0 < x := by linarith
  have hf : (0 : ℝ) < (30 : ℕ).factorial := by exact_mod_cast Nat.factorial_pos 30
  have h28 : (10 : ℝ) ^ 28 ≤ x ^ 28 := pow_le_pow_left₀ (by norm_num) hx 28
  have hx2 : 0 < x ^ 2 := by positivity
  have hnum : (7 * 2048 * 1059374 : ℝ) * (30 : ℕ).factorial < 64 * 3 ^ 30 * 10 ^ 28 := by
    norm_num [Nat.factorial]
  have key : (7 * 2048 * 1059374 : ℝ) * x ^ 2 * (30 : ℕ).factorial < 64 * (3 * x) ^ 30 := by
    calc (7 * 2048 * 1059374 : ℝ) * x ^ 2 * (30 : ℕ).factorial
        = x ^ 2 * ((7 * 2048 * 1059374 : ℝ) * (30 : ℕ).factorial) := by ring
      _ < x ^ 2 * (64 * 3 ^ 30 * 10 ^ 28) := by gcongr
      _ ≤ x ^ 2 * (64 * 3 ^ 30 * x ^ 28) := by gcongr
      _ = 64 * (3 * x) ^ 30 := by ring
  rw [div_le_iff₀ hf] at hE
  rw [exp_neg, ← div_eq_mul_inv, mul_div_assoc', div_lt_iff₀ hEpos]
  nlinarith

/-- **`N3 < 0` for `u ≥ 3/10`.** -/
theorem N3_neg_of_ge {u : ℝ} (hu : 3 / 10 ≤ u) : N3 u < 0 := by
  have hx := Y0_ge_ten hu
  set x := Y 0 u with hxdef
  have hx1 : 1 ≤ x := by linarith
  set w := exp u * exp (-x)
  have hw : 0 < w := by positivity
  set ε := 2048 * exp (-(3 * x))
  have hε0 : 0 ≤ ε := by positivity
  have hε1 : ε ≤ 1 := by
    have : exp (-(3 * x)) ≤ exp (-30) := exp_le_exp.mpr (by linarith)
    have h2 := pow_div_factorial_le_exp (30 : ℝ) (by norm_num) 3
    norm_num [Nat.factorial] at h2
    have : exp (-30 : ℝ) ≤ 1 / 4500 := by
      rw [exp_neg, inv_le_comm₀ (exp_pos _) (by norm_num)]; linarith
    simp only [ε]; linarith
  obtain ⟨S0, S1, S2, S3⟩ := pabs_q
  -- bounds for each k ≤ 3
  have hA : ∀ k, k ≤ 3 → |term (q k) 0 u| ≤ w * (pabs (q k) * x ^ (k + 2)) := fun k hk => by
    unfold term
    rw [abs_mul, abs_mul, abs_of_pos (exp_pos _), abs_of_pos (exp_pos _)]
    have := abs_pev_le_pow (q k) hx1
    rw [length_q k hk] at this
    simp only [w]
    calc exp u * |pev (q k) (Y 0 u)| * exp (-Y 0 u) = exp u * exp (-x) * |pev (q k) x| := by ring
      _ ≤ exp u * exp (-x) * (pabs (q k) * x ^ (k + 2)) := by gcongr
  have hT : ∀ k, k ≤ 3 → |phiD k u - term (q k) 0 u| ≤ ε * (w * (pabs (q k) * x ^ (k + 2))) :=
    fun k hk => by
      have := abs_G_sub_term_le k hk hx
      simp only [ε, w]; linarith
  set M : ℕ → ℝ := fun k => w * (pabs (q k) * x ^ (k + 2))
  have t1 := triple_perturb hε0 hε1 (hA 3 le_rfl) (hA 0 (by norm_num)) (hA 0 (by norm_num))
    (hT 3 le_rfl) (hT 0 (by norm_num)) (hT 0 (by norm_num))
  have t2 := triple_perturb hε0 hε1 (hA 2 (by norm_num)) (hA 1 (by norm_num)) (hA 0 (by norm_num))
    (hT 2 (by norm_num)) (hT 1 (by norm_num)) (hT 0 (by norm_num))
  have t3 := triple_perturb hε0 hε1 (hA 1 (by norm_num)) (hA 1 (by norm_num)) (hA 1 (by norm_num))
    (hT 1 (by norm_num)) (hT 1 (by norm_num)) (hT 1 (by norm_num))
  set a0 := term (q 0) 0 u
  set a1 := term (q 1) 0 u
  set a2 := term (q 2) 0 u
  set a3 := term (q 3) 0 u
  have hNA : a3 * a0 * a0 - 3 * (a2 * a1 * a0) + 2 * (a1 * a1 * a1) =
      w ^ 3 * (pev (q 3) x * pev (q 0) x ^ 2 - 3 * pev (q 2) x * pev (q 1) x * pev (q 0) x +
        2 * pev (q 1) x ^ 3) := by
    simp only [a0, a1, a2, a3, term, w, ← hxdef]; ring
  rw [P_eq] at hNA
  have hP := neg_P_ge hx
  have hsmall := x_sq_mul_exp_le hx
  rw [S3, S0] at t1
  rw [S2, S1, S0] at t2
  rw [S1] at t3
  have hN : N3 u = phiD 3 u * phiD 0 u * phiD 0 u - 3 * (phiD 2 u * phiD 1 u * phiD 0 u) +
      2 * (phiD 1 u * phiD 1 u * phiD 1 u) := by unfold N3; ring
  have b1 := (abs_le.mp t1).2
  have b2 := (abs_le.mp t2).1
  have b3 := (abs_le.mp t3).2
  set B1 := 7 * ε * (w * (((9445 : ℕ) : ℝ) * x ^ (3 + 2)) * (w * (((5 : ℕ) : ℝ) * x ^ (0 + 2))) *
    (w * (((5 : ℕ) : ℝ) * x ^ (0 + 2))))
  set B2 := 7 * ε * (w * (((661 : ℕ) : ℝ) * x ^ (2 + 2)) * (w * (((53 : ℕ) : ℝ) * x ^ (1 + 2))) *
    (w * (((5 : ℕ) : ℝ) * x ^ (0 + 2))))
  set B3 := 7 * ε * (w * (((53 : ℕ) : ℝ) * x ^ (1 + 2)) * (w * (((53 : ℕ) : ℝ) * x ^ (1 + 2))) *
    (w * (((53 : ℕ) : ℝ) * x ^ (1 + 2))))
  have hsum : B1 + 3 * B2 + 2 * B3 = w ^ 3 * x ^ 7 * (7 * 2048 * 1059374 * (x ^ 2 * exp (-(3 * x)))) := by
    simp only [B1, B2, B3, ε]; push_cast; ring
  have hw3 : 0 < w ^ 3 * x ^ 7 := by positivity
  have hlt : w ^ 3 * x ^ 7 * (7 * 2048 * 1059374 * (x ^ 2 * exp (-(3 * x)))) < w ^ 3 * x ^ 7 * 64 :=
    mul_lt_mul_of_pos_left hsmall hw3
  have hP' : w ^ 3 * (-64 * x ^ 4 * (8 * x ^ 3 - 36 * x ^ 2 + 42 * x - 45)) ≤ -(w ^ 3 * x ^ 7 * 64) := by
    have := mul_le_mul_of_nonneg_left hP (pow_pos hw 3).le
    have e : w ^ 3 * (-64 * x ^ 4 * (8 * x ^ 3 - 36 * x ^ 2 + 42 * x - 45)) =
        -(w ^ 3 * (64 * x ^ 4 * (8 * x ^ 3 - 36 * x ^ 2 + 42 * x - 45))) := by ring
    have e' : w ^ 3 * (64 * x ^ 7) = w ^ 3 * x ^ 7 * 64 := by ring
    linarith
  rw [hN]
  linarith [b1, b2, b3, hNA, hsum, hlt, hP']

end XiTuran
