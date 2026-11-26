import LeanCert.Core.IntervalRat.Taylor
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Rounded complex-rectangle arithmetic and `n^(u + v i)` enclosures

Built on LeanCert's checked rational intervals (`alerad/leancert` d3e7f686): `logPointComputable`, `expComputable`,
`cosComputable`, `sinComputable`, with our own range reduction by a 20-digit `2π` (LeanCert's reduced
trig uses `π ≤ 355/113` and returns `[-1, 1]` outside `[-4, 4]`). Every operation rounds outward to multiples of
`2^-prec`.
-/

open Complex
open LeanCert.Core LeanCert.Core.IntervalRat

namespace LeanClassics.DavenportHeilbronn.Eval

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
def prec : ℕ := 56

/-- A complex rectangle. -/
structure CI where
  re : IntervalRat
  im : IntervalRat

/-- `z ∈ B`: both parts in their intervals. -/
def CI.Mem (z : ℂ) (B : CI) : Prop := z.re ∈ B.re ∧ z.im ∈ B.im

def cpt (x y : ℚ) : CI := ⟨singleton x, singleton y⟩

def cadd (A B : CI) : CI := ⟨roundI prec (add A.re B.re), roundI prec (add A.im B.im)⟩

def csub (A B : CI) : CI := ⟨roundI prec (sub A.re B.re), roundI prec (sub A.im B.im)⟩

def cmul (A B : CI) : CI :=
  ⟨roundI prec (sub (mul A.re B.re) (mul A.im B.im)), roundI prec (add (mul A.re B.im) (mul A.im B.re))⟩

/-- The symmetric box `[−r, r]²`. -/
def cbox (r : ℚ) : CI := ⟨⟨-|r|, |r|, by linarith [abs_nonneg r]⟩, ⟨-|r|, |r|, by linarith [abs_nonneg r]⟩⟩

lemma mem_cpt (x y : ℚ) : CI.Mem ((x : ℂ) + (y : ℂ) * I) (cpt x y) := by
  refine ⟨?_, ?_⟩
  · have h := mem_singleton x
    have e : ((x : ℂ) + (y : ℂ) * I).re = (x : ℝ) := by simp
    rw [e]; exact h
  · have h := mem_singleton y
    have e : ((x : ℂ) + (y : ℂ) * I).im = (y : ℝ) := by simp
    rw [e]; exact h

lemma mem_cadd {z w : ℂ} {A B : CI} (hz : CI.Mem z A) (hw : CI.Mem w B) : CI.Mem (z + w) (cadd A B) :=
  ⟨by rw [Complex.add_re]; exact mem_roundI prec (mem_add hz.1 hw.1),
   by rw [Complex.add_im]; exact mem_roundI prec (mem_add hz.2 hw.2)⟩

lemma mem_csub {z w : ℂ} {A B : CI} (hz : CI.Mem z A) (hw : CI.Mem w B) : CI.Mem (z - w) (csub A B) :=
  ⟨by rw [Complex.sub_re]; exact mem_roundI prec (mem_sub hz.1 hw.1),
   by rw [Complex.sub_im]; exact mem_roundI prec (mem_sub hz.2 hw.2)⟩

lemma mem_cmul {z w : ℂ} {A B : CI} (hz : CI.Mem z A) (hw : CI.Mem w B) : CI.Mem (z * w) (cmul A B) :=
  ⟨by rw [Complex.mul_re]; exact mem_roundI prec (mem_sub (mem_mul hz.1 hw.1) (mem_mul hz.2 hw.2)),
   by rw [Complex.mul_im]; exact mem_roundI prec (mem_add (mem_mul hz.1 hw.2) (mem_mul hz.2 hw.1))⟩

lemma mem_cbox {z : ℂ} {r : ℚ} (h : ‖z‖ ≤ r) : CI.Mem z (cbox r) := by
  have hre := Complex.abs_re_le_norm z
  have him := Complex.abs_im_le_norm z
  have hr : ‖z‖ ≤ |(r : ℝ)| := h.trans (le_abs_self _)
  refine ⟨?_, ?_⟩ <;> rw [mem_def] <;> simp only [cbox, Rat.cast_neg, Rat.cast_abs] <;>
    constructor <;> linarith [abs_le.1 (hre.trans hr), abs_le.1 (him.trans hr)]

/-! ## `n^(u + v i)` for a natural `n ≥ 1` and rationals `u, v` -/

/-- Taylor orders (accuracy only; soundness does not depend on them). -/
def nLog : ℕ := 30
def nExp : ℕ := 24
def nTrig : ℕ := 24

/-- Enclosure of `log n`. -/
def logN (n : ℕ) : IntervalRat := roundI prec (logPointComputable (n : ℚ) nLog)

lemma mem_logN {n : ℕ} (hn : 1 ≤ n) : Real.log n ∈ logN n := by
  have hq : (0 : ℚ) < n := by exact_mod_cast hn
  have h := mem_logPointComputable hq nLog
  push_cast at h
  exact mem_roundI prec h

/-! ## Range reduction with a 20-digit `2π`, and `x^(u + v i)` from an enclosure of `log x` -/

/-- `2π` to 20 digits (Mathlib's `Real.pi_gt_d20`, `Real.pi_lt_d20`). -/
def twoPiI : IntervalRat :=
  ⟨628318530717958647692 / 100000000000000000000, 628318530717958647694 / 100000000000000000000, by norm_num⟩

lemma mem_twoPiI : 2 * Real.pi ∈ twoPiI := by
  rw [mem_def]
  have h1 := Real.pi_gt_d20
  have h2 := Real.pi_lt_d20
  constructor <;> simp only [twoPiI] <;> push_cast <;> norm_num at h1 h2 ⊢ <;> linarith

/-- The multiple of `2π` to subtract (any integer is sound; this one centres the interval). -/
def redShift (Θ : IntervalRat) : ℤ :=
  ⌊(Θ.lo + Θ.hi) / 2 / (628318530717958647693 / 100000000000000000000) + 1 / 2⌋

def redI (Θ : IntervalRat) : IntervalRat := roundI prec (sub Θ (scale (redShift Θ : ℚ) twoPiI))

lemma mem_redI {x : ℝ} {Θ : IntervalRat} (hx : x ∈ Θ) :
    x - ((redShift Θ : ℤ) : ℝ) * (2 * Real.pi) ∈ redI Θ := by
  have h := mem_roundI prec (mem_sub hx (mem_scale ((redShift Θ : ℤ) : ℚ) mem_twoPiI))
  have e : (((redShift Θ : ℤ) : ℚ) : ℝ) = ((redShift Θ : ℤ) : ℝ) := by push_cast; rfl
  rw [e] at h
  exact h

def cosI (Θ : IntervalRat) : IntervalRat := roundI prec (cosComputable (redI Θ) nTrig)

def sinI (Θ : IntervalRat) : IntervalRat := roundI prec (sinComputable (redI Θ) nTrig)

lemma mem_cosI {x : ℝ} {Θ : IntervalRat} (hx : x ∈ Θ) : Real.cos x ∈ cosI Θ := by
  have h := mem_roundI prec (mem_cosComputable (mem_redI hx) nTrig)
  rwa [Real.cos_sub_int_mul_two_pi] at h

lemma mem_sinI {x : ℝ} {Θ : IntervalRat} (hx : x ∈ Θ) : Real.sin x ∈ sinI Θ := by
  have h := mem_roundI prec (mem_sinComputable (mem_redI hx) nTrig)
  rwa [Real.sin_sub_int_mul_two_pi] at h

/-- `exp(u · L)` for an enclosure `L` of `log x`. -/
def expL (L : IntervalRat) (u : ℚ) : IntervalRat := roundI prec (expComputable (roundI prec (scale u L)) nExp)

lemma mem_expL {y : ℝ} {L : IntervalRat} (hL : y ∈ L) (u : ℚ) : Real.exp (u * y) ∈ expL L u :=
  mem_roundI prec (mem_expComputable (mem_roundI prec (mem_scale u hL)) nExp)

/-- Enclosure of `x^(u + v i) = exp(u log x) (cos(v log x) + i sin(v log x))` from an enclosure `L ∋ log x`. -/
def cpowL (L : IntervalRat) (u v : ℚ) : CI :=
  let E := expL L u
  let Θ := roundI prec (scale v L)
  ⟨roundI prec (mul E (cosI Θ)), roundI prec (mul E (sinI Θ))⟩

lemma mem_cpowL {x : ℝ} (hx : 0 < x) {L : IntervalRat} (hL : Real.log x ∈ L) (u v : ℚ) :
    CI.Mem ((x : ℂ) ^ ((u : ℂ) + (v : ℂ) * I)) (cpowL L u v) := by
  have hE := mem_expL hL u
  have hΘ := mem_roundI prec (mem_scale v hL)
  have hcpow : (x : ℂ) ^ ((u : ℂ) + (v : ℂ) * I)
      = cexp (((u : ℝ) * Real.log x : ℝ) + ((v : ℝ) * Real.log x : ℝ) * I) := by
    rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hx.ne'), ← Complex.ofReal_log hx.le]
    congr 1; push_cast; ring
  rw [hcpow]
  refine ⟨?_, ?_⟩
  · rw [Complex.exp_re]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.ofReal_im,
      Complex.I_im, mul_zero, sub_zero, Complex.add_im, Complex.mul_im, mul_one, zero_add, add_zero]
    exact mem_roundI prec (mem_mul hE (mem_cosI hΘ))
  · rw [Complex.exp_im]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.ofReal_im,
      Complex.I_im, mul_zero, sub_zero, Complex.add_im, Complex.mul_im, mul_one, zero_add, add_zero]
    exact mem_roundI prec (mem_mul hE (mem_sinI hΘ))

end LeanClassics.DavenportHeilbronn.Eval
