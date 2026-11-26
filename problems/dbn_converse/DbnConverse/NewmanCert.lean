/-
A certified zero of `f(X) = ∑_{n ≥ 1} (2n⁴X² − 3n²X) e^{−n²X}` near `X ≈ 0.9364 + 5.1541 i`.

Route (no argument principle): minimum modulus (`Hurwitz.le_norm_center_of_forall_ne_zero`). On the
circle `|z − c| = r`,
`‖f z‖ ≥ ‖f(c + r) − f(c)‖ − 2Br² − ‖f c‖` with `B = 8M/R²` and `M ≥ sup_{|z−c| ≤ R} ‖f‖`
(two Cauchy estimates and the mean value inequality, `norm_ge_on_sphere`). If that exceeds `‖f c‖`,
`f` has a zero in the closed disc. `f(c)` and `f(c + r)` are enclosed by rational interval
arithmetic (LeanCert's `IntervalRat` and its proved membership lemmas; rectangles for complex
numbers; outward rounding to `2^{-64}`), with an explicit bound for the omitted terms; `M` by the
same closed-form majorant. The whole numeric condition is one `Bool`, checked by `decide +kernel`.
-/
import LeanCert.Core.IntervalRat.Taylor
import DbnConverse.NewmanSeries

open Complex Set Metric Filter Topology
open scoped Real

noncomputable section

namespace DbnConverse.Newman

/-! ### Analytic part: a lower bound on a small circle -/

/-- **Lower bound on a circle from two values and a sup bound.** If `f` is holomorphic on an
open `U ⊇ closedBall c R`, `‖f‖ ≤ M` there and `0 < r ≤ R/4`, then on `|z − c| = r`,
`‖f z‖ ≥ ‖f(c + r) − f(c)‖ − 2(8M/R²)r² − ‖f c‖`. -/
theorem norm_ge_on_sphere {f : ℂ → ℂ} {U : Set ℂ} {c : ℂ} {R r M : ℝ} (hU : IsOpen U)
    (hd : DifferentiableOn ℂ f U) (hR : 0 < R) (hr : 0 < r) (hrR : r ≤ R / 4)
    (hsub : closedBall c R ⊆ U) (hM : ∀ z ∈ closedBall c R, ‖f z‖ ≤ M) :
    ∀ z ∈ sphere c r,
      ‖f (c + r) - f c‖ - 2 * (8 * M / R ^ 2) * r ^ 2 - ‖f c‖ ≤ ‖f z‖ := by
  set B := 8 * M / R ^ 2
  have hdd : DifferentiableOn ℂ (deriv f) U := hd.deriv hU
  -- first Cauchy step: ‖f'‖ ≤ 2M/R on closedBall c (R/2)
  have h1 : ∀ η ∈ closedBall c (R / 2), ‖deriv f η‖ ≤ M / (R / 2) := by
    intro η hη
    have hsub' : closedBall η (R / 2) ⊆ closedBall c R := by
      intro z hz; rw [mem_closedBall] at hz hη ⊢
      linarith [dist_triangle z η c]
    apply Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by positivity)
    · apply DifferentiableOn.diffContOnCl
      rw [closure_ball η (by positivity : R / 2 ≠ 0)]
      exact hd.mono (hsub'.trans hsub)
    · exact fun z hz => hM z (hsub' (sphere_subset_closedBall hz))
  -- second Cauchy step: ‖f''‖ ≤ B on closedBall c r
  have h2 : ∀ ξ ∈ closedBall c r, ‖deriv (deriv f) ξ‖ ≤ B := by
    intro ξ hξ
    have hsub' : closedBall ξ (R / 4) ⊆ closedBall c (R / 2) := by
      intro z hz; rw [mem_closedBall] at hz hξ ⊢
      linarith [dist_triangle z ξ c]
    have hB : B = M / (R / 2) / (R / 4) := by simp only [B]; field_simp; ring
    rw [hB]
    apply Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by positivity)
    · apply DifferentiableOn.diffContOnCl
      rw [closure_ball ξ (by positivity : R / 4 ≠ 0)]
      exact hdd.mono (hsub'.trans ((closedBall_subset_closedBall (by linarith)).trans hsub))
    · exact fun z hz => h1 z (hsub' (sphere_subset_closedBall hz))
  have hcr : closedBall c r ⊆ U := (closedBall_subset_closedBall (by linarith)).trans hsub
  -- f' is B-Lipschitz on closedBall c r
  have hlip : ∀ ζ ∈ closedBall c r, ‖deriv f ζ - deriv f c‖ ≤ B * r := by
    intro ζ hζ
    have := (convex_closedBall c r).norm_image_sub_le_of_norm_deriv_le
      (fun x hx => hdd.differentiableAt (hU.mem_nhds (hcr hx))) h2
      (mem_closedBall_self hr.le) hζ
    rw [mem_closedBall, dist_eq_norm] at hζ
    have hB0 : 0 ≤ B := le_trans (norm_nonneg _) (h2 c (mem_closedBall_self hr.le))
    calc ‖deriv f ζ - deriv f c‖ ≤ B * ‖ζ - c‖ := this
      _ ≤ B * r := mul_le_mul_of_nonneg_left hζ hB0
  -- Taylor: ‖f z − f c − f'(c)(z − c)‖ ≤ B r² on closedBall c r
  have htay : ∀ z ∈ closedBall c r, ‖f z - f c - deriv f c * (z - c)‖ ≤ B * r * r := by
    intro z hz
    set g : ℂ → ℂ := fun ζ => f ζ - deriv f c * ζ
    have hg : ∀ ζ ∈ closedBall c r, HasDerivAt g (deriv f ζ - deriv f c) ζ := fun ζ hζ => by
      have h1 := (hd.differentiableAt (hU.mem_nhds (hcr hζ))).hasDerivAt
      have h2 : HasDerivAt (fun y : ℂ => deriv f c * y) (deriv f c) ζ := by
        simpa using (hasDerivAt_id ζ).const_mul (deriv f c)
      exact h1.sub h2
    have := (convex_closedBall c r).norm_image_sub_le_of_norm_deriv_le
      (fun x hx => (hg x hx).differentiableAt)
      (fun x hx => by rw [(hg x hx).deriv]; exact hlip x hx)
      (mem_closedBall_self hr.le) hz
    rw [mem_closedBall, dist_eq_norm] at hz
    have hBr : 0 ≤ B * r := le_trans (norm_nonneg _) (hlip c (mem_closedBall_self hr.le))
    calc ‖f z - f c - deriv f c * (z - c)‖ = ‖g z - g c‖ := by simp only [g]; ring_nf
      _ ≤ B * r * ‖z - c‖ := this
      _ ≤ B * r * r := mul_le_mul_of_nonneg_left hz hBr
  intro z hz
  have hzr : ‖z - c‖ = r := by rw [mem_sphere, dist_eq_norm] at hz; exact hz
  have hcr' : c + (r : ℂ) ∈ closedBall c r := by
    rw [mem_closedBall, dist_eq_norm]; simp [abs_of_pos hr]
  have t1 := htay (c + r) hcr'
  have t2 := htay z (sphere_subset_closedBall hz)
  rw [add_sub_cancel_left] at t1
  have hn1 : ‖f (c + r) - f c‖ ≤ ‖deriv f c‖ * r + B * r * r := by
    have := norm_sub_norm_le (f (c + r) - f c) (deriv f c * r)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr] at this
    linarith
  have hn2 : ‖deriv f c‖ * r - ‖f c‖ - B * r * r ≤ ‖f z‖ := by
    have e : deriv f c * (z - c) = f z - (f z - f c - deriv f c * (z - c)) - f c := by ring
    have := norm_mul (deriv f c) (z - c)
    rw [hzr] at this
    have h3 : ‖deriv f c * (z - c)‖ ≤ ‖f z‖ + B * r * r + ‖f c‖ := by
      rw [e]
      calc ‖f z - (f z - f c - deriv f c * (z - c)) - f c‖
          ≤ ‖f z - (f z - f c - deriv f c * (z - c))‖ + ‖f c‖ := norm_sub_le _ _
        _ ≤ ‖f z‖ + ‖f z - f c - deriv f c * (z - c)‖ + ‖f c‖ := by
            gcongr; exact norm_sub_le _ _
        _ ≤ ‖f z‖ + B * r * r + ‖f c‖ := by linarith
    linarith
  nlinarith

/-! ### Majorants -/

lemma sq_mul_exp_neg_le {x : ℝ} (hx : 0 ≤ x) : x ^ 2 * Real.exp (-x) ≤ 4 / Real.exp 1 ^ 2 := by
  have h := Real.add_one_le_exp (x / 2 - 1)
  have h' : Real.exp 1 * (x / 2) ≤ Real.exp (x / 2) := by
    have := Real.exp_pos 1
    have e : Real.exp (x / 2) = Real.exp 1 * Real.exp (x / 2 - 1) := by
      rw [← Real.exp_add]; ring_nf
    rw [e]; nlinarith
  have hsq : (Real.exp 1 * (x / 2)) ^ 2 ≤ Real.exp x := by
    have : Real.exp x = Real.exp (x / 2) ^ 2 := by rw [← Real.exp_nat_mul]; ring_nf
    rw [this]; exact pow_le_pow_left₀ (by positivity) h' 2
  have he := Real.exp_pos 1
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
  nlinarith

/-- `a² e^{−aσ} ≤ 16/(e²σ²) · e^{−aσ/2}`. -/
lemma sq_mul_exp_le {a σ : ℝ} (ha : 0 ≤ a) (hσ : 0 < σ) :
    a ^ 2 * Real.exp (-(a * σ)) ≤ 16 / (Real.exp 1 ^ 2 * σ ^ 2) * Real.exp (-(a * σ / 2)) := by
  have h := sq_mul_exp_neg_le (show 0 ≤ a * σ / 2 by positivity)
  have e : Real.exp (-(a * σ)) = Real.exp (-(a * σ / 2)) * Real.exp (-(a * σ / 2)) := by
    rw [← Real.exp_add]; ring_nf
  rw [e]
  have hE := Real.exp_pos (-(a * σ / 2))
  have key : a ^ 2 * Real.exp (-(a * σ / 2)) ≤ 16 / (Real.exp 1 ^ 2 * σ ^ 2) := by
    have : a ^ 2 = (a * σ / 2) ^ 2 * (4 / σ ^ 2) := by field_simp; ring
    rw [this, mul_assoc, mul_comm (4 / σ ^ 2), ← mul_assoc]
    calc (a * σ / 2) ^ 2 * Real.exp (-(a * σ / 2)) * (4 / σ ^ 2)
        ≤ 4 / Real.exp 1 ^ 2 * (4 / σ ^ 2) := by gcongr
      _ = 16 / (Real.exp 1 ^ 2 * σ ^ 2) := by field_simp; ring
  calc a ^ 2 * (Real.exp (-(a * σ / 2)) * Real.exp (-(a * σ / 2)))
      = (a ^ 2 * Real.exp (-(a * σ / 2))) * Real.exp (-(a * σ / 2)) := by ring
    _ ≤ _ := by gcongr

/-- **Tail majorant.** For `A ≥ 0`, `σ > 0`, `0 < E ≤ e`, `e^{−(K+1)σ/2} ≤ s < 1`:
`∑_{n ≥ 0} fB A σ (n + K) ≤ (2A² + 3A)·16/(E²σ²)·s^{K+1}/(1 − s)`. -/
theorem tsum_fB_tail_le {A σ E s : ℝ} (K : ℕ) (hA : 0 ≤ A) (hσ : 0 < σ) (hE : 0 < E)
    (hEe : E ≤ Real.exp 1) (hs : Real.exp (-((K + 1) * σ / 2)) ≤ s) (hs1 : s < 1) :
    ∑' n, fB A σ (n + K) ≤ (2 * A ^ 2 + 3 * A) * (16 / (E ^ 2 * σ ^ 2)) * (s ^ (K + 1) / (1 - s)) := by
  have hs0 : 0 ≤ s := le_trans (Real.exp_pos _).le hs
  set C := (2 * A ^ 2 + 3 * A) * (16 / (E ^ 2 * σ ^ 2))
  have hC : 0 ≤ C := by positivity
  have hterm : ∀ n : ℕ, fB A σ (n + K) ≤ C * s ^ (K + 1) * s ^ n := by
    intro n
    have ha1 := one_le_a (n + K)
    have ha0 : 0 ≤ a (n + K) := by linarith
    have hpoly : 2 * a (n + K) ^ 2 * A ^ 2 + 3 * a (n + K) * A ≤ (2 * A ^ 2 + 3 * A) * a (n + K) ^ 2 := by
      have : a (n + K) ≤ a (n + K) ^ 2 := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_right this (show 0 ≤ 3 * A by positivity)]
    have hsq := sq_mul_exp_le ha0 hσ
    have hEE : 16 / (Real.exp 1 ^ 2 * σ ^ 2) ≤ 16 / (E ^ 2 * σ ^ 2) := by
      apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
      gcongr
    -- e^{−aσ/2} ≤ s^{n+K+1}
    have hgeo : Real.exp (-(a (n + K) * σ / 2)) ≤ s ^ (K + 1) * s ^ n := by
      rw [← pow_add]
      have h1 : Real.exp (-(a (n + K) * σ / 2)) ≤ Real.exp (-((K + 1) * σ / 2)) ^ (n + K + 1) := by
        rw [← Real.exp_nat_mul]
        apply Real.exp_le_exp.mpr
        have hk : ((K : ℝ) + 1) * ((n + K + 1 : ℕ) : ℝ) ≤ a (n + K) := by
          unfold a; push_cast
          have := n.cast_nonneg (α := ℝ)
          nlinarith
        push_cast at hk ⊢
        nlinarith
      calc Real.exp (-(a (n + K) * σ / 2)) ≤ Real.exp (-((K + 1) * σ / 2)) ^ (n + K + 1) := h1
        _ ≤ s ^ (n + K + 1) := pow_le_pow_left₀ (Real.exp_pos _).le hs _
        _ = s ^ (K + 1 + n) := by ring_nf
    unfold fB
    calc (2 * a (n + K) ^ 2 * A ^ 2 + 3 * a (n + K) * A) * Real.exp (-(a (n + K) * σ))
        ≤ (2 * A ^ 2 + 3 * A) * (a (n + K) ^ 2 * Real.exp (-(a (n + K) * σ))) := by
          rw [← mul_assoc]; gcongr
      _ ≤ (2 * A ^ 2 + 3 * A) * (16 / (E ^ 2 * σ ^ 2) * Real.exp (-(a (n + K) * σ / 2))) :=
          mul_le_mul_of_nonneg_left (hsq.trans (mul_le_mul_of_nonneg_right hEE (Real.exp_pos _).le))
            (by positivity)
      _ ≤ (2 * A ^ 2 + 3 * A) * (16 / (E ^ 2 * σ ^ 2) * (s ^ (K + 1) * s ^ n)) := by gcongr
      _ = C * s ^ (K + 1) * s ^ n := by simp only [C]; ring
  have hgeom : Summable fun n : ℕ => C * s ^ (K + 1) * s ^ n :=
    (summable_geometric_of_lt_one hs0 hs1).mul_left _
  calc ∑' n, fB A σ (n + K) ≤ ∑' n : ℕ, C * s ^ (K + 1) * s ^ n :=
        Summable.tsum_le_tsum hterm
          (Summable.of_nonneg_of_le (fun n => fB_nonneg hA σ _) hterm hgeom) hgeom
    _ = C * s ^ (K + 1) * (1 - s)⁻¹ := by rw [tsum_mul_left, tsum_geometric_of_lt_one hs0 hs1]
    _ = C * (s ^ (K + 1) / (1 - s)) := by ring

/-- `‖f X − ∑_{n<K} fT n X‖ ≤ ∑' fB A σ (n + K)` when `‖X‖ ≤ A`, `0 < σ ≤ Re X`. -/
lemma norm_fX_sub_head_le {X : ℂ} {A σ : ℝ} (K : ℕ) (hA : ‖X‖ ≤ A) (hσ : σ ≤ X.re) (hσ0 : 0 < σ) :
    ‖fX X - ∑ n ∈ Finset.range K, fT n X‖ ≤ ∑' n, fB A σ (n + K) := by
  have hs := summable_fT (lt_of_lt_of_le hσ0 hσ)
  have e := hs.sum_add_tsum_nat_add K
  unfold fX
  rw [← e, add_sub_cancel_left]
  exact tsum_of_norm_bounded ((summable_nat_add_iff K).mpr (summable_fB A hσ0)).hasSum
    (fun n => norm_fT_le hA hσ)

/-! ### Interval arithmetic -/

open LeanCert.Core LeanCert.Core.IntervalRat

lemma floor_div_le (q : ℚ) (p : ℕ) : ((⌊q * 2 ^ p⌋ : ℚ) / 2 ^ p) ≤ q := by
  rw [div_le_iff₀ (by positivity)]; exact Int.floor_le _

lemma le_ceil_div (q : ℚ) (p : ℕ) : q ≤ ((⌈q * 2 ^ p⌉ : ℚ) / 2 ^ p) := by
  rw [le_div_iff₀ (by positivity)]; exact Int.le_ceil _

/-- Outward rounding of both endpoints to multiples of `2^{-p}`. -/
def roundI (p : ℕ) (I : IntervalRat) : IntervalRat :=
  ⟨(⌊I.lo * 2 ^ p⌋ : ℚ) / 2 ^ p, (⌈I.hi * 2 ^ p⌉ : ℚ) / 2 ^ p,
    (floor_div_le _ _).trans (I.le.trans (le_ceil_div _ _))⟩

lemma mem_roundI {x : ℝ} {I : IntervalRat} (p : ℕ) (hx : x ∈ I) : x ∈ roundI p I := by
  rw [mem_def] at hx ⊢
  constructor
  · have h0 : (roundI p I).lo ≤ I.lo := floor_div_le I.lo p
    have h : ((roundI p I).lo : ℝ) ≤ I.lo := by exact_mod_cast h0
    exact le_trans h hx.1
  · have h0 : I.hi ≤ (roundI p I).hi := le_ceil_div I.hi p
    have h : (I.hi : ℝ) ≤ (roundI p I).hi := by exact_mod_cast h0
    exact le_trans hx.2 h

/-- Working precision (bits). -/
def prec : ℕ := 64

def sqIter : ℕ → IntervalRat → IntervalRat
  | 0, I => I
  | j + 1, I => sqIter j (roundI prec (mul I I))

lemma mem_sqIter : ∀ (j : ℕ) {x : ℝ} {I : IntervalRat}, x ∈ I → x ^ (2 ^ j) ∈ sqIter j I
  | 0, x, I, hx => by simpa [sqIter] using hx
  | j + 1, x, I, hx => by
    have h := mem_sqIter j (mem_roundI prec (mem_mul hx hx))
    rw [← sq, ← pow_mul, ← pow_succ'] at h
    exact h

/-- Reduction count for `exp`: only accuracy depends on it. -/
def redK (q : ℚ) : ℕ := Nat.log2 (Nat.ceil |q|) + 2

/-- Enclosure of `exp q` (`exp q = (exp (q/2^k))^{2^k}`, 20 Taylor terms). -/
def expPt (q : ℚ) : IntervalRat :=
  sqIter (redK q) (roundI prec (expPointComputable (q / 2 ^ redK q) 20))

lemma mem_expPt (q : ℚ) : Real.exp q ∈ expPt q := by
  have h := mem_sqIter (redK q) (mem_roundI prec (mem_expPointComputable (q / 2 ^ redK q) 20))
  have e : Real.exp (((q / 2 ^ redK q : ℚ)) : ℝ) ^ (2 ^ redK q) = Real.exp q := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; field_simp
  rw [e] at h; exact h

/-- A complex rectangle. -/
structure CI where
  re : IntervalRat
  im : IntervalRat

/-- `z ∈ B`: both parts in their intervals. -/
def CI.Mem (z : ℂ) (B : CI) : Prop := z.re ∈ B.re ∧ z.im ∈ B.im

def cpt (x y : ℚ) : CI := ⟨singleton x, singleton y⟩

def cadd (A B : CI) : CI := ⟨add A.re B.re, add A.im B.im⟩

def csub (A B : CI) : CI := ⟨sub A.re B.re, sub A.im B.im⟩

def cmul (A B : CI) : CI :=
  ⟨roundI prec (sub (mul A.re B.re) (mul A.im B.im)), roundI prec (add (mul A.re B.im) (mul A.im B.re))⟩

lemma mem_cpt (x y : ℚ) : CI.Mem ((x : ℂ) + (y : ℂ) * I) (cpt x y) :=
  ⟨by simpa [cpt] using IntervalRat.mem_singleton x, by simpa [cpt] using IntervalRat.mem_singleton y⟩

lemma mem_cadd {z w : ℂ} {A B : CI} (hz : CI.Mem z A) (hw : CI.Mem w B) : CI.Mem (z + w) (cadd A B) :=
  ⟨by show _ ∈ add A.re B.re; rw [Complex.add_re]; exact mem_add hz.1 hw.1,
   by show _ ∈ add A.im B.im; rw [Complex.add_im]; exact mem_add hz.2 hw.2⟩

lemma mem_csub {z w : ℂ} {A B : CI} (hz : CI.Mem z A) (hw : CI.Mem w B) : CI.Mem (z - w) (csub A B) :=
  ⟨by show _ ∈ sub A.re B.re; rw [Complex.sub_re]; exact mem_sub hz.1 hw.1,
   by show _ ∈ sub A.im B.im; rw [Complex.sub_im]; exact mem_sub hz.2 hw.2⟩

lemma mem_cmul {z w : ℂ} {A B : CI} (hz : CI.Mem z A) (hw : CI.Mem w B) : CI.Mem (z * w) (cmul A B) :=
  ⟨by show _ ∈ roundI prec _; rw [Complex.mul_re]
      exact mem_roundI prec (mem_sub (mem_mul hz.1 hw.1) (mem_mul hz.2 hw.2)),
   by show _ ∈ roundI prec _; rw [Complex.mul_im]
      exact mem_roundI prec (mem_add (mem_mul hz.1 hw.2) (mem_mul hz.2 hw.1))⟩

/-- `exp (x + iy)` for rationals `x, y` (40 Taylor terms for `cos y`, `sin y`). -/
def cexpPt (x y : ℚ) : CI :=
  ⟨roundI prec (mul (expPt x) (cosComputable (singleton y) 40)),
   roundI prec (mul (expPt x) (sinComputable (singleton y) 40))⟩

lemma mem_cexpPt (x y : ℚ) : CI.Mem (cexp ((x : ℂ) + (y : ℂ) * I)) (cexpPt x y) := by
  have hre : (cexp ((x : ℂ) + (y : ℂ) * I)).re = Real.exp x * Real.cos y := by
    rw [Complex.exp_re]; simp
  have him : (cexp ((x : ℂ) + (y : ℂ) * I)).im = Real.exp x * Real.sin y := by
    rw [Complex.exp_im]; simp
  constructor
  · rw [hre]
    exact mem_roundI prec (mem_mul (mem_expPt x) (mem_cosComputable (mem_singleton y) 40))
  · rw [him]
    exact mem_roundI prec (mem_mul (mem_expPt x) (mem_sinComputable (mem_singleton y) 40))

/-- The symmetric box `[−T, T]²` (contains every `z` with `‖z‖ ≤ T`). -/
def cbox (T : ℚ) : CI := ⟨⟨-|T|, |T|, by linarith [abs_nonneg T]⟩, ⟨-|T|, |T|, by linarith [abs_nonneg T]⟩⟩

lemma mem_cbox {z : ℂ} {T : ℚ} (h : ‖z‖ ≤ T) : CI.Mem z (cbox T) := by
  have h1 := Complex.abs_re_le_norm z
  have h2 := Complex.abs_im_le_norm z
  have hT : (T : ℝ) ≤ |(T : ℝ)| := le_abs_self _
  constructor <;> rw [mem_def] <;> simp only [cbox] <;> push_cast <;> constructor <;>
    first
    | linarith [neg_abs_le z.re, le_abs_self z.re]
    | linarith [neg_abs_le z.im, le_abs_self z.im]

/-- The coefficient `2a²c² − 3ac` of `fT n c`, `a = (n+1)²`, `c = x + iy`, exactly. -/
def coefC (x y : ℚ) (n : ℕ) : CI :=
  let a : ℚ := ((n : ℚ) + 1) ^ 2
  cpt (2 * a ^ 2 * (x ^ 2 - y ^ 2) - 3 * a * x) (2 * a ^ 2 * (2 * x * y) - 3 * a * y)

lemma mem_coefC (x y : ℚ) (n : ℕ) :
    CI.Mem (2 * (a n : ℂ) ^ 2 * ((x : ℂ) + (y : ℂ) * I) ^ 2 - 3 * (a n : ℂ) * ((x : ℂ) + (y : ℂ) * I))
      (coefC x y n) := by
  set u : ℚ := 2 * (((n : ℚ) + 1) ^ 2) ^ 2 * (x ^ 2 - y ^ 2) - 3 * ((n : ℚ) + 1) ^ 2 * x
  set v : ℚ := 2 * (((n : ℚ) + 1) ^ 2) ^ 2 * (2 * x * y) - 3 * ((n : ℚ) + 1) ^ 2 * y
  have e : 2 * (a n : ℂ) ^ 2 * ((x : ℂ) + (y : ℂ) * I) ^ 2 - 3 * (a n : ℂ) * ((x : ℂ) + (y : ℂ) * I) =
      (u : ℂ) + (v : ℂ) * I := by
    simp only [u, v, a]; push_cast; ring_nf; rw [Complex.I_sq]; ring
  rw [e]; exact mem_cpt u v

/-- Head of the series: `(∑_{k<n} fT k c, p^{n²}, p^{2n+1})` with `p ∋ e^{−c}`, `p2 ∋ e^{−2c}`. -/
def headC (x y : ℚ) (p p2 : CI) : ℕ → CI × CI × CI
  | 0 => (cpt 0 0, cpt 1 0, p)
  | n + 1 =>
    let t := headC x y p p2 n
    let P := cmul t.2.1 t.2.2
    (cadd t.1 (cmul (coefC x y n) P), P, cmul t.2.2 p2)

lemma fT_eq_pow (n : ℕ) (c : ℂ) :
    fT n c = (2 * (a n : ℂ) ^ 2 * c ^ 2 - 3 * (a n : ℂ) * c) * cexp (-c) ^ ((n + 1) ^ 2) := by
  unfold fT
  rw [← Complex.exp_nat_mul]
  congr 2
  unfold a; push_cast; ring

lemma mem_headC (x y : ℚ) {p p2 : CI}
    (hp : CI.Mem (cexp (-((x : ℂ) + (y : ℂ) * I))) p)
    (hp2 : CI.Mem (cexp (-((x : ℂ) + (y : ℂ) * I)) ^ 2) p2) :
    ∀ n : ℕ, CI.Mem (∑ k ∈ Finset.range n, fT k ((x : ℂ) + (y : ℂ) * I)) (headC x y p p2 n).1 ∧
      CI.Mem (cexp (-((x : ℂ) + (y : ℂ) * I)) ^ (n ^ 2)) (headC x y p p2 n).2.1 ∧
      CI.Mem (cexp (-((x : ℂ) + (y : ℂ) * I)) ^ (2 * n + 1)) (headC x y p p2 n).2.2
  | 0 => by
    refine ⟨?_, ?_, ?_⟩
    · simpa [headC] using mem_cpt 0 0
    · simpa [headC] using mem_cpt 1 0
    · simpa [headC] using hp
  | n + 1 => by
    obtain ⟨h1, h2, h3⟩ := mem_headC x y hp hp2 n
    set z := cexp (-((x : ℂ) + (y : ℂ) * I))
    have hP : CI.Mem (z ^ ((n + 1) ^ 2)) (cmul (headC x y p p2 n).2.1 (headC x y p p2 n).2.2) := by
      have := mem_cmul h2 h3
      rwa [← pow_add, show n ^ 2 + (2 * n + 1) = (n + 1) ^ 2 by ring] at this
    refine ⟨?_, hP, ?_⟩
    · rw [Finset.sum_range_succ, fT_eq_pow]
      exact mem_cadd h1 (mem_cmul (mem_coefC x y n) hP)
    · have := mem_cmul h3 hp2
      rwa [← pow_add, show 2 * n + 1 + 2 = 2 * (n + 1) + 1 by ring] at this

/-! ### The certificate -/

/-- Number of explicit terms. -/
def NK : ℕ := 8

/-- A rational lower bound for `e`. -/
def eLo : ℚ := 2.7182818

lemma eLo_le : (eLo : ℝ) ≤ Real.exp 1 := by
  have := Real.exp_one_gt_d9; simp only [eLo]; push_cast; linarith

/-- The majorant `(2A² + 3A)·16/(E²σ²)·s^{K+1}/(1 − s)`, `s = hi(exp(−(K+1)σ/2))`. -/
def majorant (A σ : ℚ) (K : ℕ) : ℚ :=
  let s := (expPt (-(((K : ℚ) + 1) * σ / 2))).hi
  (2 * A ^ 2 + 3 * A) * (16 / (eLo ^ 2 * σ ^ 2)) * (s ^ (K + 1) / (1 - s))

def majorantOK (A σ : ℚ) (K : ℕ) : Bool :=
  decide (0 ≤ A) && decide (0 < σ) && decide ((expPt (-(((K : ℚ) + 1) * σ / 2))).hi < 1)

lemma tsum_fB_tail_le_majorant {A σ : ℚ} (K : ℕ) (h : majorantOK A σ K = true) :
    ∑' n, fB A σ (n + K) ≤ majorant A σ K := by
  simp only [majorantOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hA, hσ⟩, hs1⟩ := h
  have hs := (mem_def _ _).mp (mem_expPt (-(((K : ℚ) + 1) * σ / 2)))
  have hE : (0 : ℝ) < eLo := by simp only [eLo]; norm_num
  have := tsum_fB_tail_le (A := A) (σ := σ) (E := eLo)
    (s := (expPt (-(((K : ℚ) + 1) * σ / 2))).hi) K (by exact_mod_cast hA) (by exact_mod_cast hσ) hE
    eLo_le (by have := hs.2; push_cast at this ⊢; exact this) (by exact_mod_cast hs1)
  simp only [majorant]; push_cast; exact this

/-- Enclosure of `f(x + iy)`: `NK` terms plus the tail box. -/
def evalF (x y : ℚ) : CI :=
  let p := cexpPt (-x) (-y)
  cadd (headC x y p (cmul p p) NK).1 (cbox (majorant (|x| + |y|) x NK))

def evalFOK (x y : ℚ) : Bool := majorantOK (|x| + |y|) x NK

lemma mem_evalF {x y : ℚ} (h : evalFOK x y = true) : CI.Mem (fX ((x : ℂ) + (y : ℂ) * I)) (evalF x y) := by
  set c : ℂ := (x : ℂ) + (y : ℂ) * I
  have hp : CI.Mem (cexp (-c)) (cexpPt (-x) (-y)) := by
    have := mem_cexpPt (-x) (-y)
    have e : ((-x : ℚ) : ℂ) + ((-y : ℚ) : ℂ) * I = -c := by simp only [c]; push_cast; ring
    rwa [e] at this
  have hp2 : CI.Mem (cexp (-c) ^ 2) (cmul (cexpPt (-x) (-y)) (cexpPt (-x) (-y))) := by
    rw [sq]; exact mem_cmul hp hp
  have hhead := (mem_headC x y hp hp2 NK).1
  have hcre : c.re = x := by simp [c]
  have hcn : ‖c‖ ≤ ((|x| + |y| : ℚ) : ℝ) := by
    push_cast
    calc ‖c‖ ≤ ‖(x : ℂ)‖ + ‖(y : ℂ) * I‖ := norm_add_le _ _
      _ = |(x : ℝ)| + |(y : ℝ)| := by simp
  simp only [evalFOK, majorantOK, Bool.and_eq_true, decide_eq_true_eq] at h
  have hσ : (0 : ℝ) < x := by exact_mod_cast h.1.2
  have htail := norm_fX_sub_head_le NK hcn (le_of_eq hcre.symm) hσ
  have hmaj := tsum_fB_tail_le_majorant (A := |x| + |y|) (σ := x) NK
    (by simp only [majorantOK, Bool.and_eq_true, decide_eq_true_eq]; exact h)
  have hbox := mem_cbox (z := fX c - ∑ n ∈ Finset.range NK, fT n c) (htail.trans hmaj)
  have := mem_cadd hhead hbox
  rw [add_sub_cancel] at this
  exact this

/-- Lower bound for `|t|` on an interval that excludes `0` (`0` otherwise). -/
def absLo (I : IntervalRat) : ℚ := if 0 < I.lo then I.lo else if I.hi < 0 then -I.hi else 0

lemma absLo_le {t : ℝ} {I : IntervalRat} (h : t ∈ I) : (absLo I : ℝ) ≤ |t| := by
  rw [mem_def] at h
  unfold absLo
  split_ifs with h1 h2
  · have : (0 : ℝ) < I.lo := by exact_mod_cast h1
    rw [abs_of_pos (by linarith)]; exact h.1
  · have : (I.hi : ℝ) < 0 := by exact_mod_cast h2
    rw [abs_of_neg (by linarith)]; push_cast; linarith [h.2]
  · simp

/-- Upper bound for `|t|` on an interval. -/
def absHi (I : IntervalRat) : ℚ := max |I.lo| |I.hi|

lemma le_absHi {t : ℝ} {I : IntervalRat} (h : t ∈ I) : |t| ≤ (absHi I : ℝ) := by
  rw [mem_def] at h
  unfold absHi; push_cast
  rcases le_total 0 t with ht | ht
  · rw [abs_of_nonneg ht]; exact le_trans h.2 (le_trans (le_abs_self _) (le_max_right _ _))
  · rw [abs_of_nonpos ht]
    have : -(I.lo : ℝ) ≤ |(I.lo : ℝ)| := neg_le_abs _
    exact le_trans (by linarith [h.1]) (le_trans this (le_max_left _ _))

/-! ### The numbers -/

/-- Centre `c = cx + i cy` (a 40-bit rounding of the zero found numerically). -/
def cx : ℚ := 128694601835 / 137438953472
def cy : ℚ := 2833484178039 / 549755813888

/-- Circle radius `r` and outer radius `R`. -/
def rr : ℚ := 1 / 16384
def RR : ℚ := 1 / 2

/-- `δ₀ ≥ ‖f c‖`, for `c = x + iy`. -/
def delta0 (x y : ℚ) : ℚ := absHi (evalF x y).re + absHi (evalF x y).im

/-- `Δ ≤ ‖f(c + r) − f c‖` (via the imaginary part). -/
def Delta (x y : ℚ) : ℚ := absLo (csub (evalF (x + rr) y) (evalF x y)).im

/-- `M ≥ sup ‖f‖` on `closedBall c R`. -/
def Mbound (x y : ℚ) : ℚ := majorant (|x| + |y| + RR) (x - RR) 0

/-- The whole numeric condition at a centre `x + iy`. -/
def certOKAt (x y : ℚ) : Bool :=
  evalFOK x y && evalFOK (x + rr) y && majorantOK (|x| + |y| + RR) (x - RR) 0 &&
    decide (2 * delta0 x y < Delta x y - 2 * (8 * Mbound x y / RR ^ 2) * rr ^ 2)

/-- The condition at the chosen centre. -/
def certOK : Bool := certOKAt cx cy

theorem certOK_true : certOK = true := by decide +kernel

/-- **`f` has a zero `X₀` with `Re X₀ > 0` and `Im X₀ > 4`.** -/
theorem exists_zero_fX : ∃ X₀ : ℂ, fX X₀ = 0 ∧ 0 < X₀.re ∧ 4 < X₀.im := by
  have h := certOK_true
  simp only [certOK, certOKAt, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨h0, h1⟩, hM⟩, hineq⟩ := h
  set c : ℂ := (cx : ℂ) + (cy : ℂ) * I
  have hR : (0 : ℝ) < RR := by simp only [RR]; norm_num
  have hr : (0 : ℝ) < rr := by simp only [rr]; norm_num
  have hrR : (rr : ℝ) ≤ RR / 4 := by simp only [rr, RR]; norm_num
  have hcre : c.re = cx := by simp [c]
  have hcim : c.im = cy := by simp [c]
  -- the disc of radius R lies in Re > 0, with the bounds used by `Mbound`
  have hball : ∀ z ∈ closedBall c RR, ‖z‖ ≤ ((|cx| + |cy| + RR : ℚ) : ℝ) ∧
      ((cx - RR : ℚ) : ℝ) ≤ z.re := by
    intro z hz
    rw [mem_closedBall, dist_eq_norm] at hz
    have h1 : ‖c‖ ≤ |(cx : ℝ)| + |(cy : ℝ)| := by
      calc ‖c‖ ≤ ‖(cx : ℂ)‖ + ‖(cy : ℂ) * I‖ := norm_add_le _ _
        _ = |(cx : ℝ)| + |(cy : ℝ)| := by simp
    have h2 := Complex.abs_re_le_norm (z - c)
    simp only [Complex.sub_re, hcre] at h2
    constructor
    · push_cast
      calc ‖z‖ = ‖(z - c) + c‖ := by ring_nf
        _ ≤ ‖z - c‖ + ‖c‖ := norm_add_le _ _
        _ ≤ _ := by linarith
    · push_cast; linarith [neg_abs_le (z.re - (cx : ℝ))]
  have hσM : (0 : ℝ) < ((cx - RR : ℚ) : ℝ) := by
    simp only [majorantOK, Bool.and_eq_true, decide_eq_true_eq] at hM
    exact_mod_cast hM.1.2
  have hsubU : closedBall c RR ⊆ RHP := fun z hz => by
    show 0 < z.re; exact lt_of_lt_of_le hσM (hball z hz).2
  have hMb : ∀ z ∈ closedBall c RR, ‖fX z‖ ≤ (Mbound cx cy : ℝ) := by
    intro z hz
    obtain ⟨hA, hσ⟩ := hball z hz
    have := norm_fX_le hA hσ hσM
    have h0' := tsum_fB_tail_le_majorant (A := |cx| + |cy| + RR) (σ := cx - RR) 0 hM
    simp only [add_zero] at h0'
    simp only [Mbound]
    exact this.trans h0'
  have hsph := norm_ge_on_sphere isOpen_RHP differentiableOn_fX hR hr hrR hsubU hMb
  -- the two enclosures
  have hv0 := mem_evalF h0
  have hv1 := mem_evalF h1
  have hc1 : ((cx + rr : ℚ) : ℂ) + (cy : ℂ) * I = c + (rr : ℝ) := by
    simp only [c]; push_cast; ring
  rw [hc1] at hv1
  have hd := mem_csub hv1 hv0
  have hδ : ‖fX c‖ ≤ (delta0 cx cy : ℝ) := by
    simp only [delta0]; push_cast
    calc ‖fX c‖ ≤ |(fX c).re| + |(fX c).im| := Complex.norm_le_abs_re_add_abs_im _
      _ ≤ _ := add_le_add (le_absHi hv0.1) (le_absHi hv0.2)
  have hΔ : (Delta cx cy : ℝ) ≤ ‖fX (c + (rr : ℝ)) - fX c‖ := by
    simp only [Delta]
    exact (absLo_le hd.2).trans (Complex.abs_im_le_norm _)
  have hineq' : 2 * (delta0 cx cy : ℝ) < Delta cx cy - 2 * (8 * Mbound cx cy / RR ^ 2) * rr ^ 2 := by
    exact_mod_cast hineq
  -- minimum modulus
  by_contra hno
  simp only [not_exists, not_and, not_lt] at hno
  have hne : ∀ z ∈ closedBall c rr, fX z ≠ 0 := by
    intro z hz hz0
    have hzU : z ∈ closedBall c RR := closedBall_subset_closedBall (by linarith) hz
    have hzr : 0 < z.re := lt_of_lt_of_le hσM (hball z hzU).2
    have hzi : 4 < z.im := by
      rw [mem_closedBall, dist_eq_norm] at hz
      have h2 := Complex.abs_im_le_norm (z - c)
      simp only [Complex.sub_im, hcim] at h2
      have hcy : (4 : ℝ) + 1 < cy := by simp only [cy]; norm_num
      have : (rr : ℝ) ≤ 1 := by simp only [rr]; norm_num
      linarith [neg_abs_le (z.im - (cy : ℝ))]
    exact absurd (hno z hz0 hzr) (not_le.mpr hzi)
  set m : ℝ := Delta cx cy - 2 * (8 * Mbound cx cy / RR ^ 2) * rr ^ 2 - delta0 cx cy
  have hm : 0 < m := by
    have := le_trans (norm_nonneg _) hδ
    simp only [m]; linarith
  have hb : ∀ z ∈ sphere c rr, m ≤ ‖fX z‖ := fun z hz => by
    have := hsph z hz
    simp only [m]; linarith
  have hcen := Hurwitz.le_norm_center_of_forall_ne_zero hr
    (differentiableOn_fX.mono ((closedBall_subset_closedBall (by linarith)).trans hsubU)) hne hm hb
  simp only [m] at hcen
  linarith

end DbnConverse.Newman
