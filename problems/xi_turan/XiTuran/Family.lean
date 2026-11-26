import XiTaylor

/-!
# Riemann's Φ and its derivatives as one family of series

Every derivative of Riemann's kernel has the same shape as `Φ` itself:
`Φ^{(k)}(u) = ∑_{n ≥ 1} e^u q_k(Y_n(u)) e^{−Y_n(u)}`, `Y_n(u) = πn²e^{4u}`, with integer polynomials
`q_0(Y) = 2Y² − 3Y` (`DeBruijnNewman.phiTerm_eq`) and `q_{k+1} = q_k + 4Y(q_k' − q_k)`.

Polynomials are coefficient lists (lowest degree first), so that `q_k` can also be computed by the
kernel in the interval certificate (`XiTuran.Certificate`). `G p u = ∑_n e^u p(Y_n u) e^{−Y_n u}`;
`hasDerivAt_G : (G p)' = G (D p)`; `phiD k = G (D^[k] q0)` is `Φ^{(k)}`, with `phiD 0 = Φ`.
-/

open Real MeasureTheory Set Filter Topology

noncomputable section

namespace XiTuran

open DeBruijnNewman

/-! ### Integer polynomials as coefficient lists -/

/-- Evaluation of a coefficient list (lowest degree first) at `y` (Horner). -/
def pev : List ℤ → ℝ → ℝ
  | [], _ => 0
  | c :: cs, y => c + y * pev cs y

/-- Sum of coefficient lists. -/
def padd : List ℤ → List ℤ → List ℤ
  | [], q => q
  | p@(_ :: _), [] => p
  | a :: p, b :: q => (a + b) :: padd p q

/-- Scalar multiple of a coefficient list. -/
def psmul (c : ℤ) (p : List ℤ) : List ℤ := p.map (c * ·)

/-- Derivative of a coefficient list: `(c + y q)' = q + y q'`. -/
def pder : List ℤ → List ℤ
  | [] => []
  | _ :: cs => padd cs (0 :: pder cs)

/-- `D p = p + 4Y(p' − p)`: `(e^u p(Y) e^{−Y})' = e^u (D p)(Y) e^{−Y}` since `Y' = 4Y`. -/
def D (p : List ℤ) : List ℤ := padd p (0 :: psmul 4 (padd (pder p) (psmul (-1) p)))

/-- `q_0(Y) = 2Y² − 3Y`, the polynomial of Riemann's kernel. -/
def q0 : List ℤ := [0, -3, 2]

/-- Sum of absolute values of the coefficients. -/
def pabs (p : List ℤ) : ℕ := (p.map Int.natAbs).sum

@[simp] lemma pev_nil (y : ℝ) : pev [] y = 0 := rfl
@[simp] lemma pev_cons (c : ℤ) (cs : List ℤ) (y : ℝ) : pev (c :: cs) y = c + y * pev cs y := rfl

lemma pev_padd : ∀ (p q : List ℤ) (y : ℝ), pev (padd p q) y = pev p y + pev q y
  | [], q, y => by simp [padd]
  | _ :: _, [], y => by simp [padd]
  | a :: p, b :: q, y => by simp [padd, pev_padd p q y]; ring

lemma pev_psmul (c : ℤ) : ∀ (p : List ℤ) (y : ℝ), pev (psmul c p) y = c * pev p y
  | [], y => by simp [psmul]
  | a :: p, y => by
    have := pev_psmul c p y
    simp only [psmul, List.map_cons] at this ⊢
    simp only [pev_cons, this]; push_cast; ring

lemma hasDerivAt_pev : ∀ (p : List ℤ) (y : ℝ), HasDerivAt (pev p) (pev (pder p) y) y
  | [], y => by
    change HasDerivAt (fun _ : ℝ => (0 : ℝ)) 0 y
    exact hasDerivAt_const y 0
  | c :: cs, y => by
    have h : HasDerivAt (fun x => (c : ℝ) + x * pev cs x) (1 * pev cs y + y * pev (pder cs) y) y :=
      ((hasDerivAt_id' y).mul (hasDerivAt_pev cs y)).const_add (c : ℝ)
    rw [show pev (c :: cs) = fun x => (c : ℝ) + x * pev cs x from rfl]
    convert h using 1
    simp [pder, pev_padd]

lemma pev_D (p : List ℤ) (y : ℝ) :
    pev (D p) y = pev p y + 4 * y * (pev (pder p) y - pev p y) := by
  simp only [D, pev_padd, pev_cons, pev_psmul]; push_cast; ring

lemma abs_pev_le : ∀ (p : List ℤ) {y : ℝ}, 0 ≤ y → |pev p y| ≤ pabs p * (1 + y) ^ p.length
  | [], y, _ => by simp
  | c :: cs, y, hy => by
    have ih := abs_pev_le cs hy
    simp only [pev_cons, pabs, List.map_cons, List.sum_cons, List.length_cons] at ih ⊢
    have h1 : (1 : ℝ) ≤ (1 + y) ^ cs.length := one_le_pow₀ (by linarith)
    have hS : (0 : ℝ) ≤ ((cs.map Int.natAbs).sum : ℝ) := by positivity
    calc |(c : ℝ) + y * pev cs y| ≤ |(c : ℝ)| + y * |pev cs y| := by
          refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_of_nonneg hy]
      _ ≤ (c.natAbs : ℝ) * (1 + y) ^ (cs.length + 1) +
            ((cs.map Int.natAbs).sum : ℝ) * (1 + y) ^ (cs.length + 1) := by
          refine add_le_add ?_ ?_
          · rw [Nat.cast_natAbs, Int.cast_abs]
            calc |(c : ℝ)| = |(c : ℝ)| * 1 := by ring
              _ ≤ |(c : ℝ)| * (1 + y) ^ (cs.length + 1) := by
                gcongr; exact one_le_pow₀ (by linarith)
          · calc y * |pev cs y| ≤ y * (((cs.map Int.natAbs).sum : ℝ) * (1 + y) ^ cs.length) :=
                  mul_le_mul_of_nonneg_left ih hy
              _ ≤ (1 + y) * (((cs.map Int.natAbs).sum : ℝ) * (1 + y) ^ cs.length) := by
                  gcongr; linarith
              _ = ((cs.map Int.natAbs).sum : ℝ) * (1 + y) ^ (cs.length + 1) := by ring
      _ = _ := by push_cast; ring

/-! ### The terms and their sums -/

/-- `term p n u = e^u p(Y_n u) e^{−Y_n u}` (with `Y n u = π (n+1)² e^{4u}`). -/
def term (p : List ℤ) (n : ℕ) (u : ℝ) : ℝ := exp u * pev p (Y n u) * exp (-Y n u)

lemma hasDerivAt_term (p : List ℤ) (n : ℕ) (u : ℝ) :
    HasDerivAt (term p n) (term (D p) n u) u := by
  have hY := hasDerivAt_Y n u
  have h : HasDerivAt (term p n) (((exp u * pev p (Y n u) + exp u * (pev (pder p) (Y n u) *
      (4 * Y n u))) * exp (-Y n u) + exp u * pev p (Y n u) * (exp (-Y n u) * -(4 * Y n u)))) u :=
    ((hasDerivAt_exp u).mul ((hasDerivAt_pev p (Y n u)).comp u hY)).mul hY.neg.exp
  convert h using 1
  unfold term; rw [pev_D]; ring

/-- `(1 + y)^m e^{−y} ≤ 2^{m+1} m! e^{−y/2}` for `y ≥ 0`. -/
lemma pow_mul_exp_neg_le (m : ℕ) {y : ℝ} (hy : 0 ≤ y) :
    (1 + y) ^ m * exp (-y) ≤ 2 ^ (m + 1) * m.factorial * exp (-y / 2) := by
  have h := pow_div_factorial_le_exp ((1 + y) / 2) (by positivity) m
  have hf : (0 : ℝ) < m.factorial := by exact_mod_cast m.factorial_pos
  have he : exp ((1 + y) / 2) = exp (1 / 2) * exp (y / 2) := by rw [← exp_add]; ring_nf
  have h12 : exp (1 / 2 : ℝ) ≤ 2 := by
    have := exp_one_lt_d9
    have h1 : exp (1 / 2 : ℝ) ^ 2 = exp 1 := by rw [← exp_nat_mul]; norm_num
    nlinarith [exp_pos (1 / 2 : ℝ)]
  rw [div_pow, div_div, div_le_iff₀ (by positivity), he] at h
  have hsplit : exp (-y / 2) = exp (y / 2) * exp (-y) := by rw [← exp_add]; ring_nf
  rw [hsplit]
  have hey := exp_pos (-y)
  have hey2 := exp_pos (y / 2)
  calc (1 + y) ^ m * exp (-y) ≤ (exp (1 / 2) * exp (y / 2) * (2 ^ m * m.factorial)) * exp (-y) := by
        gcongr
    _ ≤ (2 * exp (y / 2) * (2 ^ m * m.factorial)) * exp (-y) := by gcongr
    _ = _ := by ring

/-- The summable majorant constant of `term p`. -/
def K (p : List ℤ) : ℝ := pabs p * (2 ^ (p.length + 2) * (p.length + 1).factorial)

lemma K_nonneg (p : List ℤ) : 0 ≤ K p := by unfold K; positivity

lemma abs_term_le (p : List ℤ) (n : ℕ) (u : ℝ) : |term p n u| ≤ K p * exp (-Y n u / 2) := by
  have hY := Y_nonneg n u
  unfold term
  rw [abs_mul, abs_mul, abs_of_pos (exp_pos _), abs_of_pos (exp_pos _)]
  have he := exp_le_one_add_Y n u
  have hp := abs_pev_le p hY
  have h2 := pow_mul_exp_neg_le (p.length + 1) hY
  calc exp u * |pev p (Y n u)| * exp (-Y n u)
      ≤ (1 + Y n u) * (pabs p * (1 + Y n u) ^ p.length) * exp (-Y n u) := by gcongr
    _ = pabs p * ((1 + Y n u) ^ (p.length + 1) * exp (-Y n u)) := by ring
    _ ≤ pabs p * (2 ^ (p.length + 1 + 1) * ((p.length + 1).factorial : ℝ) * exp (-Y n u / 2)) := by
        gcongr
    _ = K p * exp (-Y n u / 2) := by unfold K; push_cast; ring

lemma summable_term (p : List ℤ) (u : ℝ) : Summable fun n => term p n u :=
  summable_of_bound (c := u) (abs_term_le p) le_rfl

/-- `G p u = ∑_{n ≥ 1} e^u p(πn²e^{4u}) e^{−πn²e^{4u}}`. -/
def G (p : List ℤ) (u : ℝ) : ℝ := ∑' n, term p n u

theorem hasDerivAt_G (p : List ℤ) (u : ℝ) : HasDerivAt (G p) (G (D p) u) u :=
  hasDerivAt_tsum_of_bound (hasDerivAt_term p) (abs_term_le (D p)) (summable_term p) u

lemma continuous_G (p : List ℤ) : Continuous (G p) :=
  continuous_iff_continuousAt.mpr fun u => (hasDerivAt_G p u).continuousAt

/-- `|G p u| ≤ 2 K e^{−π e^{4u}/2}` for `u ≥ 0`. -/
lemma abs_G_le (p : List ℤ) {u : ℝ} (hu : 0 ≤ u) :
    |G p u| ≤ 2 * K p * exp (-(π * exp (4 * u)) / 2) := by
  set r := exp (-(π * exp (4 * u)) / 2)
  have hr0 : 0 ≤ r := (exp_pos _).le
  have hr1 : r ≤ 1 / 2 := by
    have : r ≤ exp (-(π * 1) / 2) := by
      apply exp_le_exp.mpr
      have := one_le_exp (by linarith : (0 : ℝ) ≤ 4 * u)
      nlinarith [pi_pos]
    refine this.trans ?_
    have h := pi_gt_three
    have : exp (-(π * 1) / 2) ≤ exp (-(3 / 2)) := exp_le_exp.mpr (by linarith)
    refine this.trans ?_
    have := add_one_le_exp (3 / 2 : ℝ)
    rw [exp_neg]; rw [inv_le_comm₀ (exp_pos _) (by norm_num)]; linarith
  have hs := summable_geom_shift u (K p)
  have hb : ∀ n, ‖term p n u‖ ≤ K p * r ^ (n + 1) := fun n => by
    rw [Real.norm_eq_abs]
    exact (abs_term_le p n u).trans (by gcongr; exact K_nonneg p; exact exp_neg_Y_le le_rfl n)
  have hsn : Summable fun n => ‖term p n u‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hb hs
  have h1 := norm_tsum_le_tsum_norm hsn
  have h2 := Summable.tsum_le_tsum hb hsn hs
  have hgeo : ∑' n : ℕ, K p * r ^ (n + 1) = K p * (r / (1 - r)) := by
    rw [tsum_mul_left]; congr 1
    simp_rw [pow_succ]; rw [tsum_mul_right, tsum_geometric_of_lt_one hr0 (by linarith)]
    field_simp
  have h3 : K p * (r / (1 - r)) ≤ 2 * K p * r := by
    rw [mul_div_assoc', div_le_iff₀ (by linarith)]
    nlinarith [mul_nonneg (mul_nonneg (K_nonneg p) hr0) (by linarith : (0 : ℝ) ≤ 1 - 2 * r)]
  rw [← Real.norm_eq_abs]
  unfold G
  linarith [h1, h2, hgeo]

lemma exp_neg_decay_le {u : ℝ} (hu : 0 ≤ u) : exp (-(π * exp (4 * u)) / 2) ≤ exp (-u) := by
  apply exp_le_exp.mpr
  have := add_one_le_exp (4 * u)
  nlinarith [pi_gt_three]

lemma integrableOn_G_mul_pow (p : List ℤ) (k : ℕ) :
    IntegrableOn (fun u => G p u * u ^ k) (Ioi 0) := by
  have hint : IntegrableOn (fun u : ℝ => u ^ (k : ℝ) * exp (-1 * u ^ (1 : ℝ))) (Ioi 0) :=
    integrableOn_rpow_mul_exp_neg_mul_rpow (by have := k.cast_nonneg (α := ℝ); linarith)
      one_pos one_pos
  refine Integrable.mono' (hint.const_mul (2 * K p)) ?_ ?_
  · exact ((continuous_G p).mul (continuous_pow k)).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu' : (0 : ℝ) < u := hu
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (pow_pos hu' k), rpow_natCast, rpow_one]
    have := abs_G_le p hu'.le
    have h2 := exp_neg_decay_le hu'.le
    have hK := K_nonneg p
    calc |G p u| * u ^ k ≤ (2 * K p * exp (-(π * exp (4 * u)) / 2)) * u ^ k := by gcongr
      _ ≤ (2 * K p * exp (-u)) * u ^ k := by gcongr
      _ = 2 * K p * (u ^ k * exp (-1 * u)) := by ring_nf

lemma tendsto_pow_mul_G (p : List ℤ) (k : ℕ) :
    Tendsto (fun u => u ^ k * G p u) atTop (𝓝 0) := by
  have h := (tendsto_pow_mul_exp_neg_atTop_nhds_zero k).const_mul (2 * K p)
  rw [mul_zero] at h
  refine squeeze_zero_norm' ?_ h
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with u hu
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hu k)]
  have := abs_G_le p hu
  have h2 := exp_neg_decay_le hu
  have hK := K_nonneg p
  calc u ^ k * |G p u| ≤ u ^ k * (2 * K p * exp (-(π * exp (4 * u)) / 2)) := by gcongr
    _ ≤ u ^ k * (2 * K p * exp (-u)) := by gcongr
    _ = 2 * K p * (u ^ k * exp (-u)) := by ring

/-! ### Φ and its derivatives -/

/-- `q k = D^[k] q0`, the polynomial of `Φ^{(k)}`. -/
def q (k : ℕ) : List ℤ := D^[k] q0

/-- `phiD k = Φ^{(k)}`. -/
def phiD (k : ℕ) : ℝ → ℝ := G (q k)

lemma q_succ (k : ℕ) : q (k + 1) = D (q k) := by
  unfold q; rw [Function.iterate_succ_apply']

theorem hasDerivAt_phiD (k : ℕ) (u : ℝ) : HasDerivAt (phiD k) (phiD (k + 1) u) u := by
  unfold phiD; rw [q_succ]; exact hasDerivAt_G _ u

theorem phiD_zero : phiD 0 = Φ := by
  funext u
  unfold phiD G Φ q
  congr 1; funext n
  rw [phiTerm_eq]; unfold term q0; simp only [Function.iterate_zero, id, pev_cons, pev_nil]
  push_cast; ring

/-- Even-order derivatives of `Φ` are even, odd-order ones odd. -/
theorem phiD_neg (k : ℕ) (u : ℝ) : phiD k (-u) = (-1) ^ k * phiD k u := by
  induction k generalizing u with
  | zero => simp [phiD_zero, Φ_neg]
  | succ k ih =>
    rcases neg_one_pow_eq_or ℝ k with h | h
    · have he : ∀ v, phiD k (-v) = phiD k v := fun v => by rw [ih, h, one_mul]
      rw [deriv_odd_of_even he (hasDerivAt_phiD k) u, pow_succ, h]; ring
    · have ho : ∀ v, phiD k (-v) = -phiD k v := fun v => by rw [ih, h]; ring
      rw [deriv_even_of_odd ho (hasDerivAt_phiD k) u, pow_succ, h]; ring

lemma phiD_odd_zero (k : ℕ) (hk : Odd k) : phiD k 0 = 0 := by
  have := phiD_neg k 0
  rw [neg_zero, hk.neg_one_pow] at this
  linarith

end XiTuran
