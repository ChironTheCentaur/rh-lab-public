import LeanCert.Core.IntervalRat.Taylor
import XiTuran.Family

/-!
# Kernel-checkable interval enclosures of `Φ^{(k)}`

Rational intervals and their soundness lemmas are LeanCert's (`LeanCert.Core.IntervalRat`, pinned
through PNT+); only its proved membership lemmas are used, never its tactics. Added here:

* `roundI p`: outward rounding to multiples of `2^{-p}` (keeps the kernel's rationals small);
* `expPt`, `expI`: `exp` by `exp q = (exp (q/2^k))^{2^k}` with LeanCert's Taylor enclosure for
  `exp (q/2^k)` and a rounded squaring loop;
* `piI`: `π` from Mathlib's 20-digit bounds;
* `pevI`, `termI`, `GI`: enclosures of `pev p y`, `term p n u` and `G p u` (the last with an explicit
  bound on the omitted terms `n ≥ N`), valid for `u ≥ 0`.
-/

open Real Set

namespace XiTuran

open LeanCert.Core LeanCert.Core.IntervalRat DeBruijnNewman

/-! ### Rounding -/

lemma floor_div_le (a : ℚ) (p : ℕ) : ((⌊a * 2 ^ p⌋ : ℚ) / 2 ^ p) ≤ a := by
  rw [div_le_iff₀ (by positivity)]; exact Int.floor_le _

lemma le_ceil_div (a : ℚ) (p : ℕ) : a ≤ ((⌈a * 2 ^ p⌉ : ℚ) / 2 ^ p) := by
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

/-! ### `exp` -/

/-- Repeated squaring with rounding: `x ∈ I → x^{2^j} ∈ sqIter p j I`. -/
def sqIter (p : ℕ) : ℕ → IntervalRat → IntervalRat
  | 0, I => I
  | j + 1, I => sqIter p j (roundI p (mul I I))

lemma mem_sqIter (p : ℕ) : ∀ (j : ℕ) {x : ℝ} {I : IntervalRat}, x ∈ I → x ^ (2 ^ j) ∈ sqIter p j I
  | 0, x, I, hx => by simpa [sqIter] using hx
  | j + 1, x, I, hx => by
    have h := mem_sqIter p j (mem_roundI p (mem_mul hx hx))
    rw [← sq, ← pow_mul, ← pow_succ'] at h
    exact h

/-- Reduction count: `|q| / 2^k < 1/2` (only accuracy depends on it, not soundness). -/
def redK (q : ℚ) : ℕ := Nat.log2 (Nat.ceil |q|) + 2

/-- Enclosure of `exp q` (`n` Taylor terms, rounding to `2^{-p}`). -/
def expPt (p n : ℕ) (q : ℚ) : IntervalRat :=
  sqIter p (redK q) (roundI p (expPointComputable (q / 2 ^ redK q) n))

lemma mem_expPt (p n : ℕ) (q : ℚ) : Real.exp q ∈ expPt p n q := by
  have h := mem_sqIter p (redK q) (mem_roundI p (mem_expPointComputable (q / 2 ^ redK q) n))
  have e : Real.exp (((q / 2 ^ redK q : ℚ)) : ℝ) ^ (2 ^ redK q) = Real.exp q := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; field_simp
  rw [e] at h; exact h

/-- Enclosure of `exp` on an interval (monotonicity: endpoints). -/
def expI (p n : ℕ) (I : IntervalRat) : IntervalRat := hull (expPt p n I.lo) (expPt p n I.hi)

lemma mem_expI {p n : ℕ} {x : ℝ} {I : IntervalRat} (hx : x ∈ I) : Real.exp x ∈ expI p n I := by
  rw [mem_def] at hx
  have h1 := mem_expPt p n I.lo
  have h2 := mem_expPt p n I.hi
  rw [mem_def] at h1 h2 ⊢
  simp only [expI, hull, Rat.cast_min, Rat.cast_max]
  constructor
  · exact le_trans (min_le_left _ _) (h1.1.trans (Real.exp_le_exp.mpr hx.1))
  · exact le_trans ((Real.exp_le_exp.mpr hx.2).trans h2.2) (le_max_right _ _)

/-! ### `π` -/

/-- `π ∈ [3.14159265358979323846, 3.14159265358979323847]` (Mathlib `pi_gt_d20`, `pi_lt_d20`). -/
def piI : IntervalRat := ⟨3.14159265358979323846, 3.14159265358979323847, by norm_num⟩

lemma mem_piI : π ∈ piI := by
  rw [mem_def]
  have h1 := Real.pi_gt_d20
  have h2 := Real.pi_lt_d20
  simp only [piI]
  constructor <;> push_cast <;> linarith

/-! ### Polynomials, terms and the series -/

/-- Horner enclosure of `pev p y`. -/
def pevI (r : ℕ) : List ℤ → IntervalRat → IntervalRat
  | [], _ => singleton 0
  | c :: cs, Y => roundI r (add (singleton c) (mul Y (pevI r cs Y)))

lemma mem_pevI (r : ℕ) : ∀ (p : List ℤ) {y : ℝ} {Y : IntervalRat}, y ∈ Y → pev p y ∈ pevI r p Y
  | [], y, Y, _ => by simpa [pevI] using IntervalRat.mem_singleton 0
  | c :: cs, y, Y, hy => by
    simp only [pev_cons, pevI]
    refine mem_roundI r (mem_add ?_ (mem_mul hy (mem_pevI r cs hy)))
    simpa using IntervalRat.mem_singleton (c : ℚ)

/-- Precision parameters: rounding to `2^{-prec}`, `taylorN` Taylor terms. -/
def prec : ℕ := 80
def taylorN : ℕ := 18

/-- Enclosure of `Y n u = π(n+1)²e^{4u}` for `u ∈ U`. -/
def YI (n : ℕ) (U : IntervalRat) : IntervalRat :=
  roundI prec (mul (scale (((n : ℚ) + 1) ^ 2) piI) (expI prec taylorN (scale 4 U)))

lemma mem_YI (n : ℕ) {u : ℝ} {U : IntervalRat} (hu : u ∈ U) : Y n u ∈ YI n U := by
  unfold YI Y
  refine mem_roundI _ ?_
  have h := mem_mul (mem_scale (((n : ℚ) + 1) ^ 2) mem_piI) (mem_expI (p := prec) (n := taylorN)
    (mem_scale 4 hu))
  convert h using 1
  push_cast; ring

/-- Enclosure of `term p n u` for `u ∈ U`, given an enclosure `E` of `e^u` and `Yn` of `Y n u`. -/
def termI (p : List ℤ) (E Yn : IntervalRat) : IntervalRat :=
  roundI prec (mul (mul E (pevI prec p Yn)) (expI prec taylorN (neg Yn)))

lemma mem_termI (p : List ℤ) (n : ℕ) {u : ℝ} {E Yn : IntervalRat} (hE : Real.exp u ∈ E)
    (hY : Y n u ∈ Yn) : term p n u ∈ termI p E Yn :=
  mem_roundI _ (mem_mul (mem_mul hE (mem_pevI prec p hY)) (mem_expI (mem_neg hY)))

/-- Sum of the first `N` terms. -/
def headI (p : List ℤ) (U : IntervalRat) : ℕ → IntervalRat
  | 0 => singleton 0
  | n + 1 => add (headI p U n) (termI p (expI prec taylorN U) (YI n U))

lemma mem_headI (p : List ℤ) {u : ℝ} {U : IntervalRat} (hu : u ∈ U) :
    ∀ N : ℕ, ∑ n ∈ Finset.range N, term p n u ∈ headI p U N
  | 0 => by simpa [headI] using IntervalRat.mem_singleton 0
  | N + 1 => by
    rw [Finset.sum_range_succ]
    exact mem_add (mem_headI p hu N) (mem_termI p N (mem_expI hu) (mem_YI N hu))

/-! ### The omitted terms -/

/-- `ρ̂ ≥ exp(−3(N+1)/2) ≥ exp(−π(N+1)/2)`, a rational upper bound. -/
def rhoHat (N : ℕ) : ℚ := (expPt prec taylorN (-(3 * ((N : ℚ) + 1) / 2))).hi

/-- `K p · ρ̂^{N+1} / (1 − ρ̂)`, bounding `∑_{n ≥ N} |term p n u|` for `u ≥ 0` (when `ρ̂ < 1`). -/
def tailT (p : List ℤ) (N : ℕ) : ℚ :=
  (pabs p * (2 ^ (p.length + 2) * (p.length + 1).factorial) : ℚ) * rhoHat N ^ (N + 1) /
    (1 - rhoHat N)

lemma K_eq_cast (p : List ℤ) :
    K p = (((pabs p * (2 ^ (p.length + 2) * (p.length + 1).factorial) : ℚ)) : ℝ) := by
  unfold K; push_cast; ring

lemma exp_neg_Y_le_rho {u : ℝ} (hu : 0 ≤ u) {N : ℕ} (m : ℕ) (hm : N ≤ m) :
    Real.exp (-Y m u / 2) ≤ Real.exp (-(π * ((N : ℝ) + 1)) / 2) ^ (m + 1) := by
  rw [← Real.exp_nat_mul, Real.exp_le_exp]
  have h1 : (1 : ℝ) ≤ Real.exp (4 * u) := Real.one_le_exp (by linarith)
  have hNm : ((N : ℝ) + 1) ≤ (m : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hm
  have hp := pi_pos
  unfold Y
  push_cast
  have hm0 : (0 : ℝ) ≤ (m : ℝ) + 1 := by positivity
  have : π * ((N : ℝ) + 1) * ((m : ℝ) + 1) ≤ π * ((m : ℝ) + 1) ^ 2 * Real.exp (4 * u) := by
    have a1 : π * ((N : ℝ) + 1) * ((m : ℝ) + 1) ≤ π * ((m : ℝ) + 1) ^ 2 := by
      rw [sq, ← mul_assoc]; gcongr
    have a2 : π * ((m : ℝ) + 1) ^ 2 ≤ π * ((m : ℝ) + 1) ^ 2 * Real.exp (4 * u) :=
      le_mul_of_one_le_right (by positivity) h1
    linarith
  nlinarith

lemma rho_le_rhoHat (N : ℕ) : Real.exp (-(π * ((N : ℝ) + 1)) / 2) ≤ (rhoHat N : ℝ) := by
  have h := (mem_expPt prec taylorN (-(3 * ((N : ℚ) + 1) / 2))).2
  refine le_trans (Real.exp_le_exp.mpr ?_) h
  have := pi_gt_three
  have hN : (0 : ℝ) ≤ N := N.cast_nonneg
  push_cast
  nlinarith

/-- **Tail bound:** for `u ≥ 0` and `ρ̂ < 1`, `|G p u − ∑_{n<N} term p n u| ≤ tailT p N`. -/
lemma abs_G_sub_head_le (p : List ℤ) (N : ℕ) {u : ℝ} (hu : 0 ≤ u) (hρ : rhoHat N < 1) :
    |G p u - ∑ n ∈ Finset.range N, term p n u| ≤ tailT p N := by
  have hρ1 : (rhoHat N : ℝ) < 1 := by exact_mod_cast hρ
  set ρ : ℝ := (rhoHat N : ℝ)
  have hρ0 : 0 ≤ ρ := le_trans (Real.exp_pos _).le (rho_le_rhoHat N)
  have hsplit := (summable_term p u).sum_add_tsum_nat_add N
  unfold G
  rw [← hsplit, add_sub_cancel_left]
  have hb : ∀ n, ‖term p (n + N) u‖ ≤ K p * ρ ^ (n + N + 1) := fun n => by
    rw [Real.norm_eq_abs]
    refine (abs_term_le p (n + N) u).trans ?_
    gcongr
    · exact K_nonneg p
    · exact (exp_neg_Y_le_rho hu (n + N) (Nat.le_add_left N n)).trans
        (pow_le_pow_left₀ (Real.exp_pos _).le (rho_le_rhoHat N) _)
  have hgs : Summable fun n : ℕ => K p * ρ ^ (n + N + 1) := by
    have := (summable_geometric_of_lt_one hρ0 hρ1).mul_left (K p * ρ ^ (N + 1))
    refine this.congr fun n => ?_
    ring
  have hsn : Summable fun n => ‖term p (n + N) u‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hb hgs
  have h1 := norm_tsum_le_tsum_norm hsn
  have h2 := Summable.tsum_le_tsum hb hsn hgs
  have h3 : ∑' n : ℕ, K p * ρ ^ (n + N + 1) = K p * ρ ^ (N + 1) / (1 - ρ) := by
    have : (fun n : ℕ => K p * ρ ^ (n + N + 1)) = fun n => (K p * ρ ^ (N + 1)) * ρ ^ n := by
      funext n; ring
    rw [this, tsum_mul_left, tsum_geometric_of_lt_one hρ0 hρ1]
    ring
  rw [← Real.norm_eq_abs]
  refine le_trans h1 (le_trans h2 (le_of_eq ?_))
  rw [h3, tailT, K_eq_cast]
  push_cast
  ring

/-- Number of explicit terms in the enclosures. -/
def NT : ℕ := 5

/-- `[−|T|, |T|]`. -/
def symI (T : ℚ) : IntervalRat := ⟨-|T|, |T|, by linarith [abs_nonneg T]⟩

lemma mem_symI {x : ℝ} {T : ℚ} (h : |x| ≤ T) : x ∈ symI T := by
  rw [mem_def]; simp only [symI]; push_cast
  have : (T : ℝ) ≤ |(T : ℝ)| := le_abs_self _
  constructor <;> [linarith [neg_abs_le x]; linarith [le_abs_self x]]

/-- Enclosure of `G p u` for `u ∈ U ⊆ [0, ∞)`. -/
def GI (p : List ℤ) (U : IntervalRat) : IntervalRat := add (headI p U NT) (symI (tailT p NT))

lemma mem_GI (p : List ℤ) {u : ℝ} {U : IntervalRat} (hu : u ∈ U) (hu0 : 0 ≤ u)
    (hρ : rhoHat NT < 1) : G p u ∈ GI p U := by
  have h := mem_add (mem_headI p hu NT) (mem_symI (abs_G_sub_head_le p NT hu0 hρ))
  rwa [add_sub_cancel] at h

end XiTuran
